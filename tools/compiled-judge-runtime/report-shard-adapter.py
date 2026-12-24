# Harness-Lean modified the Tools c3c1b87c adapter to restore the ZIP error cause.
def _worker_publication():
    package = Path(__file__).resolve().parents[3]
    reader = os.environ.get('TRURETURING_SHARD_READER_DLL')
    if (reader != str(package / 'managed/StrataLint.Lean.dll')
            or reader != os.environ.get('STRATALINT_LEAN_PRODUCER_DLL')):
        return None
    program = package / 'trureturing-compiler-publication'
    return program if program.is_file() else None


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
            failure = json.loads(result.stdout)
            if 'bad_zip_file' in failure:
                raise ValueError(result.stderr.decode().removesuffix('\n')) from zipfile.BadZipFile(failure['bad_zip_file'])
            if 'trace_bytes' in failure:
                # Recover the decoder's document and position from the original failed read.
                json.loads(bytes(failure['trace_bytes']), object_pairs_hook=report_selection.unique_object)
            else:
                number = failure['errno']
                raise OSError(number, os.strerror(number), failure['filename'], None, failure['filename2'])
        raise ValueError(result.stderr.decode().removesuffix('\n'))
    return json.loads(result.stdout)
