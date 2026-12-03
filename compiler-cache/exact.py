"""Read an addressed compiler publication for an ordinary module at its producing checkout."""
from contextlib import contextmanager, nullcontext
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import time

REPOSITORY = 'repos/the-omega-institute/trureturing/'
MAX_METADATA = 128 * 1024**2


class Unsupported(Exception):
    """The request needs another supported compiler layout or reader."""


class DeadlineExceeded(TimeoutError):
    def __init__(self):
        super().__init__('Release operation deadline exhausted')


def deadline_exhausted(*_):
    raise DeadlineExceeded()


class OperationBudget:
    """One monotonic deadline for an addressed CLI operation."""
    def __init__(self, seconds):
        self.deadline = time.monotonic() + seconds

    def remaining(self):
        seconds = self.deadline - time.monotonic()
        if seconds <= 0:
            raise DeadlineExceeded()
        return seconds

    @contextmanager
    def limit(self):
        previous = signal.signal(signal.SIGALRM, deadline_exhausted)
        try:
            signal.setitimer(signal.ITIMER_REAL, self.remaining())
            yield
        finally:
            try:
                signal.setitimer(signal.ITIMER_REAL, 0)
            finally:
                signal.signal(signal.SIGALRM, previous)
        self.remaining()


def limit(budget):
    return budget.limit() if budget is not None else nullcontext()


@contextmanager
def defer_interrupts():
    pending = None

    def remember(signum, _frame):
        nonlocal pending
        if pending is None:
            pending = signum

    previous = {kind: signal.signal(kind, remember) for kind in (signal.SIGINT, signal.SIGTERM)}
    try:
        yield
    finally:
        for kind, handler in previous.items():
            signal.signal(kind, handler)
        if pending is not None:
            signal.raise_signal(pending)


@contextmanager
def child(args, *, owned, **options):
    if not owned:
        with subprocess.Popen(args, **options) as process:
            yield process
        return
    process = None
    try:
        with defer_interrupts():
            process = subprocess.Popen(args, start_new_session=True, **options)
        yield process
    finally:
        if process is not None:
            with defer_interrupts(), process:
                if process.returncode is None:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()


def run(args, *, input=None, check=False, capture_output=False, budget=None, final_install=False, **options):
    if budget is None:
        if input is not None:
            options['input'] = input
        if capture_output:
            options['capture_output'] = True
        return subprocess.run(args, check=check, **options)
    if input is not None:
        options['stdin'] = subprocess.PIPE
    if capture_output:
        options.update(stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if final_install:
        # Defer cancellation until Chrono finishes the live install or rollback.
        with defer_interrupts():
            budget.remaining()
            with child(args, owned=True, **options) as process:
                stdout, stderr = process.communicate(input)
    else:
        budget.remaining()
        with child(args, owned=True, **options) as process, limit(budget):
            stdout, stderr = process.communicate(input)
    result = subprocess.CompletedProcess(args, process.returncode, stdout, stderr)
    if check:
        result.check_returncode()
    return result


def policy(executable, command, record, *paths, budget=None):
    with limit(budget):
        data = json.dumps(record)
    result = run([executable, command, *paths], input=data, text=True, capture_output=True, budget=budget)
    if result.returncode == 2:
        raise Unsupported(result.stderr.strip())
    if result.returncode:
        raise ValueError(result.stderr.strip() or f'compiler publication exited {result.returncode}')
    with limit(budget):
        return json.loads(result.stdout)


def api(route, *, budget=None):
    result = run(['gh', 'api', REPOSITORY + route], stdout=subprocess.PIPE, check=True, budget=budget)
    with limit(budget):
        return json.loads(result.stdout)


def publication(executable, version, source, *, budget=None):
    return policy(executable, 'release', {
        'version': version,
        'source': source,
        'kind': 'compiler',
        'release': api('releases/tags/' + version, budget=budget),
        'reference': api('git/ref/tags/' + version, budget=budget),
    }, budget=budget)


def download_asset(asset_id, target, *, budget=None):
    # The module reader charges the asset stream to its operation budget.
    # The pause used by legacy snapshot archive transfers does not apply here.
    with target.open('xb') as stream:
        run(['gh', 'api', '-H', 'Accept: application/octet-stream',
             REPOSITORY + 'releases/assets/' + str(asset_id)], stdout=stream, check=True, budget=budget)


def download(asset, target, *, expected=None, max_size=MAX_METADATA, budget=None):
    size = asset['size']
    digest_field = asset['digest']
    if (asset['state'] != 'uploaded' or type(size) is not int or not 0 < size <= max_size
            or not re.fullmatch(r'sha256:[0-9a-f]{64}', digest_field) or type(asset['id']) is not int
            or (expected and (digest_field, size) != expected)):
        raise ValueError('invalid or mismatched release asset metadata')
    download_asset(asset['id'], target, budget=budget)
    with target.open('rb') as stream, limit(budget):
        if os.fstat(stream.fileno()).st_size != size:
            raise ValueError('release asset length or digest changed')
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024**2), b''):
            digest.update(chunk)
    if digest.hexdigest() != digest_field[7:]:
        raise ValueError('release asset length or digest changed')


def host_platform():
    return {'system': platform.system(), 'machine': platform.machine()}


def restore(root, name, version, destination, chrono, admission, *, with_report=False, budget=None):
    from restore import admit_staged, restore_workspace

    admission = Path(admission).resolve()
    publication_tool = admission.with_name('trureturing-compiler-publication')
    checkout = policy(publication_tool, 'checkout', host_platform(), root, version, name, admission, budget=budget)
    env = checkout['environment']
    path = checkout['input']['source']
    current = checkout['input']['compiler_input']
    assets = publication(publication_tool, version, checkout['source'], budget=budget)
    with restore_workspace(destination) as temp:
        work = Path(temp).resolve()
        index_path = work / 'index.json'
        plan_path = work / 'plan.json'
        download(assets['index.json'], index_path, budget=budget)
        download(assets['compiler-plan-v2.json'], plan_path, budget=budget)
        selected = policy(publication_tool, 'compiler', {
            'module': name, 'version': version, 'checkout': checkout, 'assets': assets,
        }, index_path, plan_path, budget=budget)
        with limit(budget):
            index = json.loads(index_path.read_bytes())
        plan = selected['plan']
        archive = work / 'shard.tar.gz'
        download(selected['asset'], archive, expected=('sha256:' + selected['sha256'], selected['bytes']),
                 max_size=selected['bytes'], budget=budget)
        staged_install = with_report or budget is not None
        if staged_install:
            from report import chrono as transfer, paired_report

        if with_report:
            report_stage, report_paths = paired_report(
                root, name, index, current, path, work, chrono,
                admission=admission.with_name('trureturing-report-admission'), budget=budget,
            )
        if staged_install:
            compiler_stage = work / 'compiler'
            compiler_stage.mkdir()
            admit_staged(root, name, Path(path), {'key': current}, index, plan, archive, chrono, admission,
                         destination=compiler_stage, environment=env, budget=budget)
        if with_report:
            group = {'groups': [{'id': name, 'paths': report_paths}]}
            result = transfer(chrono, ['install-groups', '--stage', report_stage, '--host-root', compiler_stage],
                              group, budget=budget)
            if result['restored'] != [name]:
                raise ValueError('failed to stage paired reports')
        if staged_install:
            with limit(budget):
                paths = [p.relative_to(compiler_stage).as_posix() for p in compiler_stage.rglob('*') if p.is_file()]
        policy(publication_tool, 'recheck', {'original': checkout, 'platform': host_platform()}, root, name, admission,
               budget=budget)
        if staged_install:
            group = {'groups': [{'id': name, 'paths': paths}]}
            install = ['install-groups', '--stage', compiler_stage, '--host-root', destination]
            if budget is not None:
                # Chrono acquires the destination lock inside the transaction.
                install.append('--try-lock')
            # Finish the live install and its rollback even if the budget or a
            # cancellation arrives after the handoff.
            result = transfer(chrono, install, group, budget=budget, final_install=True)
            if result['restored'] != [name]:
                publication_kind = 'paired publication' if with_report else 'publication'
                raise ValueError(f'local products conflict with the {publication_kind}')
        else:
            admit_staged(root, name, Path(path), {'key': current}, index, plan, archive, chrono, admission,
                         destination=destination, environment=env)
    return name
