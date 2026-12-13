//! Case-sensitive FileMap patterns for both report selection and admission.
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches_glob(pattern: &str, source: &str) -> Result<bool> {
    if pattern.is_empty()
        || pattern != pattern.trim()
        || pattern
            .bytes()
            .any(|b| !matches!(b, b' '..=b'~') || matches!(b, b'\\' | b'?'))
        || pattern
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(format!("unsafe report_modules pattern {pattern:?}").into());
    }
    // Each row records the source prefixes consumed by the glob so far.
    let source = source.as_bytes();
    let mut ends = vec![false; source.len() + 1];
    let mut next = ends.clone();
    ends[0] = true;
    let mut pattern = pattern.as_bytes();
    while let Some((&literal, rest)) = pattern.split_first() {
        match pattern {
            [b'*', b'*', b'/', rest @ ..] => {
                let mut prefix = false;
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    prefix |= ends[i];
                    next[i + 1] = ends[i + 1] || (prefix && b == b'/');
                }
                pattern = rest;
            }
            [b'*', rest @ ..] => {
                let across_dirs = rest.first() == Some(&b'*');
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i + 1] || (next[i] && (across_dirs || b != b'/'));
                }
                pattern = if across_dirs { &rest[1..] } else { rest };
            }
            _ => {
                next[0] = false;
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i] && literal == b;
                }
                pattern = rest;
            }
        }
        std::mem::swap(&mut ends, &mut next);
    }
    Ok(ends[source.len()])
}
