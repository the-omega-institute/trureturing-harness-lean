# The pinned reader also serves historical and standalone callers. Only the
# prebuilt requests from this worker use its own companion publisher.
def _worker_members(root, names, inputs, prebuilt):
    if (prebuilt is not True or type(names) is not list or not names or type(inputs) is not set
            or not isinstance(root, Path) or not os.environ.get('TRURETURING_REPORT_WORKER_STAGE')
            or os.environ.get('TRURETURING_SHARD_READER_HOST') != str(root)
            or not os.environ.get('STRATALINT_LEAN_PRODUCER_DLL')
            or os.path.lexists(root / 'Meta/tools-release.json')):
        return None
    shards = sys.modules.get('lean_module_shards')
    select = getattr(shards, '_worker_publication', None)
    if (select is None or not getattr(shards, '__file__', None)
            or Path(shards.__file__).resolve() != Path(__file__).resolve().with_name('lean_module_shards.py')):
        return None
    if any(type(name) is not str for group in (names, inputs) for name in group):
        return None
    try:
        payload = json.dumps([names, list(inputs)], ensure_ascii=False).encode()
    except UnicodeEncodeError:
        return None
    program = select(root)
    if program is None:
        return None
    result = subprocess.run([program, 'report-facet-members'], input=payload, stdout=subprocess.PIPE, check=True)
    return result.stdout.decode('ascii')


def materialize(root, names, inputs, *, prebuilt=False):
    """Build the canonical report facets for these members and their compiler prerequisites."""
    document = _worker_members(root, names, inputs, prebuilt)
    if document is None:
        names = sorted(set(names))
        if not names:
            return
    with tempfile.TemporaryDirectory(prefix='module-reports-') as directory:
        request = Path(directory) / 'members.json'
        if document is None:
            document = json.dumps(dict(reports=names, inputs=sorted(set(inputs).union(names)), prebuilt=prebuilt))
        request.write_text(document)
