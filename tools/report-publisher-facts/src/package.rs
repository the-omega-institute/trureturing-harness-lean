//! Issue exactly the protected publisher, Lake reader and Apache license.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (regular && (mode & 0o111u32) != 0 && size > 0 && lake && license),
))]
pub(crate) fn complete(regular: bool, mode: u32, size: u64, lake: bool, license: bool) -> bool {
    regular && mode & 0o111 != 0 && size > 0 && lake && license
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    use flate2::{write::GzEncoder, Compression};
    use sha2::{Digest, Sha256};
    use std::env;
    use std::fs::OpenOptions;
    use std::io::Read;
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    use std::path::Path;
    use tar::{Builder, Header};

    const NAME: &str = "trureturing-compiled-judge-runtime";
    const READER: &[u8] = include_bytes!("../../../compiler-cache/ModuleArtifactHashes.lean");
    const LICENSE: &[u8] = include_bytes!("../../../tests/fixtures/LICENSE");

    let args: Vec<_> = env::args_os().skip(1).collect();
    let [output] = args.as_slice() else {
        return Err("usage: package-report-publisher OUTPUT.tar.gz".into());
    };
    let output = Path::new(output);
    let dir = output.parent().ok_or("missing output directory")?;
    let mut executable = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(env::current_exe()?.with_file_name(NAME))?;
    let meta = executable.metadata()?;
    if !complete(
        meta.is_file(),
        meta.permissions().mode(),
        meta.len(),
        format!("{:x}", Sha256::digest(READER))
            == "cc27340e06fe130395a71da940c676e748b41a08ee809212d33ff48944dafccf",
        format!("{:x}", Sha256::digest(LICENSE))
            == "45404ee75576b053a86e89e545fd6987a607107cf4d846fa78dcb6a233d53447",
    ) {
        return Err("invalid Report publisher inputs".into());
    }

    let mut binary = Vec::new();
    executable.read_to_end(&mut binary)?;
    if binary.len() as u64 != meta.len() {
        return Err("publisher length changed while reading".into());
    }
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    let mut archive = Builder::new(GzEncoder::new(temp.as_file_mut(), Compression::default()));
    let mut append = |name: &str, mode, data: &[u8]| {
        let mut header = Header::new_ustar();
        header.set_mode(mode);
        header.set_size(data.len() as u64);
        archive.append_data(&mut header, name, data)
    };
    append("LICENSE", 0o644, LICENSE)?;
    append(
        "tools/scripts/worktree/ModuleArtifactHashes.lean",
        0o644,
        READER,
    )?;
    append(NAME, 0o755, &binary)?;
    archive.into_inner()?.finish()?;
    temp.persist_noclobber(output)?;
    Ok(())
}
