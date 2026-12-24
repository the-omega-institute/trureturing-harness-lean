# Harness-Lean modified the Tools c3c1b87c adapter to restore the ZIP error cause.
def _worker_publication(root):
    package = Path(__file__).resolve().parents[3]
    reader = os.environ.get('TRURETURING_SHARD_READER_DLL')
    producer = os.environ.get('STRATALINT_LEAN_PRODUCER_DLL')
    if reader is not None or producer is not None:
        if (reader != str(package / 'managed/StrataLint.Lean.dll')
                or reader != producer):
            return None
        program = package / 'trureturing-compiler-publication'
    elif _direct_report(root, package):
        program = Path(os.environ['TRURETURING_REPORT_TARGETS'])
    else:
        return None
    return program if program.is_file() else None


def _direct_report(root, package):
    env = os.environ
    script = {
        'backfill': 'report_cache_backfill.py',
        'reuse': 'report_progress_reuse.py',
    }.get(env.get('INPUT_OPERATION'))
    if script is None:
        return False
    if env.get('TRURETURING_SHARD_READER_DLL') is not None:
        return False
    if env.get('STRATALINT_LEAN_PRODUCER_DLL') is not None:
        return False
    if env.get('PYTHONPATH') != str(package / 'tools/scripts/worktree'):
        return False
    if env.get('GITHUB_WORKSPACE') != str(root):
        return False
    bridge = env.get('LEAN_REPORT_CACHE_BRIDGE')
    if not bridge or not bridge.endswith('/.github/actions/lean-report-cache/run.mjs'):
        return False
    controller = Path(bridge).resolve().parents[3]
    if controller.name != 'report-workflow':
        return False
    if Path(sys.argv[0]).resolve() != (controller / '.github/scripts' / script).resolve():
        return False
    if env.get('GITHUB_REPOSITORY') != 'the-omega-institute/trureturing':
        return False
    if env.get('GITHUB_REF') != 'refs/heads/dev' or env.get('GITHUB_REF_PROTECTED') != 'true':
        return False
    if env.get('GITHUB_WORKFLOW_REF') != (
            'the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev'):
        return False
    if env.get('GITHUB_EVENT_NAME') not in ('workflow_run', 'schedule', 'workflow_dispatch'):
        return False
    if env.get('STRATALINT_CACHE_WRITES') != 'true':
        return False
    program = env.get('TRURETURING_REPORT_TARGETS')
    return bool(program) and Path(program).is_file() and os.access(program, os.X_OK)


def _pack_report(program, root, selected, output, fingerprint, facts):
    modules = {name: dict(source=module.source.as_posix(), build=module.build.as_posix(),
                          report=module.report, report_utility=module.report_utility)
               for name, module in selected.items()}
    request = dict(root=str(root), modules=modules, members=list(selected), output=str(output),
                   fingerprint=fingerprint, report_facts=sorted(facts), worker_os_errors=True,
                   worker_trace_errors=True, worker_zip_errors=True)
    result = subprocess.run([program, 'pack-report-shard'], input=json.dumps(request).encode(),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        if result.returncode == 1 and result.stdout:
            if 'bad_zip_file' in (failure := json.loads(result.stdout)):
                raise ValueError(result.stderr.decode().removesuffix('\n')) from zipfile.BadZipFile(failure['bad_zip_file'])
            if 'trace_bytes' in failure:
                json.loads(bytes(failure['trace_bytes']), object_pairs_hook=report_selection.unique_object)
            else:
                number = failure['errno']
                raise OSError(number, os.strerror(number), failure['filename'], None, failure['filename2'])
        raise ValueError(result.stderr.decode().removesuffix('\n'))
    return json.loads(result.stdout)
