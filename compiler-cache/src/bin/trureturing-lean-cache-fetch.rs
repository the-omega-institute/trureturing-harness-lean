use std::ffi::OsStr;
use std::io;
use std::os::unix::process::CommandExt;
use std::process::Command;

fn main() -> io::Result<()> {
    let executable = std::env::current_exe()?;
    let component = executable
        .parent()
        .ok_or_else(|| io::Error::other("missing installation directory"))?;
    let mut reader = Command::new("/bin/bash");
    reader
        .arg("tools/scripts/worktree/lean-cache-publish.sh")
        .arg("fetch")
        .args(std::env::args_os().skip(1));
    if std::env::var_os("LEAN_COMPILER_CACHE").as_deref() == Some(OsStr::new("bundle")) {
        reader.env_remove("TRURETURING_COMPILER_CACHE_COMPONENT");
    } else {
        reader.env("TRURETURING_COMPILER_CACHE_COMPONENT", component);
    }
    Err(reader.exec())
}
