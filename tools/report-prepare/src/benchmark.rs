#![cfg(not(verus_keep_ghost))]

use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;

const METRICS: &str = "report-prepare.json";
const CONFIG: &str = "prepared-lake-config";
const WORK: &str = ".report-prepare-work";

fn metadata(path: &Path) -> io::Result<Option<fs::Metadata>> {
    match fs::symlink_metadata(path) {
        Ok(meta) => Ok(Some(meta)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn directory(path: &Path) -> io::Result<()> {
    if fs::symlink_metadata(path)?.is_dir() {
        Ok(())
    } else {
        Err(io::Error::other(format!(
            "expected directory at {}",
            path.display()
        )))
    }
}

fn regular(path: &Path) -> io::Result<()> {
    if fs::symlink_metadata(path)?.is_file() {
        Ok(())
    } else {
        Err(io::Error::other(format!(
            "expected regular file at {}",
            path.display()
        )))
    }
}

// The ready marker is written only after both outputs are present. A new caller
// can finish an interrupted pair of renames before using the area again.
fn publish(work: &Path, area: &Path) -> io::Result<()> {
    if metadata(&work.join(CONFIG))?.is_some() {
        if metadata(&area.join(CONFIG))?.is_some() {
            return Err(io::Error::other(
                "prepared Lake configuration is already occupied",
            ));
        }
        fs::rename(work.join(CONFIG), area.join(CONFIG))?;
    }
    directory(&area.join(CONFIG))?;
    if metadata(&work.join(METRICS))?.is_some() {
        fs::rename(work.join(METRICS), area.join(METRICS))?;
    }
    regular(&area.join(METRICS))?;
    retire(work)
}

fn retire(work: &Path) -> io::Result<()> {
    let retired = tempfile::tempdir_in(work.parent().unwrap())?;
    fs::rename(work, retired.path().join("finished"))
}

pub fn run(root: &Path, area: &Path, workspace: &Path, controller: &Path) -> io::Result<i32> {
    let area = area.canonicalize()?;
    let workspace = workspace.canonicalize()?;
    let controller = controller.canonicalize()?;
    if area == root
        || [&area, &workspace, &controller].iter().any(|path| {
            path.starts_with(root.join("tools"))
                || path.starts_with(root.join("Meta/report-prepare"))
        })
    {
        return Err(io::Error::other(
            "benchmark inputs overlap the staged checkout",
        ));
    }
    let area_lock = fs::File::open(&area)?;
    area_lock.lock()?;
    rustix::io::fcntl_setfd(&area_lock, rustix::io::FdFlags::empty())?;
    let targets = area.join("targets");
    regular(&targets)?;
    let roots = fs::read_to_string(&targets)?;
    let selected = roots.trim_end_matches('\n');
    if selected.is_empty() {
        return Err(io::Error::other("empty benchmark targets"));
    }
    let config = controller.join(".config/mise/conf.d");
    for name in ["reg-interface.toml", "reg-workspace.toml"] {
        regular(&config.join(name))?;
    }
    let profile = controller.join("Meta/report-prepare/mise.toml");
    let work = area.join(WORK);
    crate::checkout::with_clean_tools(root, "report-prepare", &profile, || {
        if metadata(&work)?.is_some() {
            directory(&work)?;
            regular(&work.join("targets"))?;
            if metadata(&work.join("ready"))?.is_some() {
                let same_targets = fs::read(&targets)? == fs::read(work.join("targets"))?;
                publish(&work, &area)?;
                return if same_targets {
                    Ok(0)
                } else {
                    Err(io::Error::other(
                        "recovered preparation for earlier targets",
                    ))
                };
            }
            retire(&work)?;
        }
        if metadata(&area.join(CONFIG))?.is_some() {
            return Err(io::Error::other(
                "prepared Lake configuration is already occupied",
            ));
        }
        if metadata(&area.join(METRICS))?.is_some() {
            regular(&area.join(METRICS))?;
        }
        let fresh = tempfile::tempdir_in(&area)?;
        fs::write(fresh.path().join("targets"), &roots)?;
        fs::rename(fresh.path(), &work)?;
        let result = (|| {
            let status = Command::new(&workspace)
                .current_dir(root)
                .arg("--host-root")
                .arg(root)
                .arg("prepare")
                .arg(selected)
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .env("TRURETURING_REG_CONFIG_DIR", &config)
                .env("TRURETURING_REPORT_PREPARE_MEASURE_AREA", &work)
                .status()?;
            if !status.success() {
                return Ok(crate::prepare::code(status));
            }
            let metrics = work.join(METRICS);
            regular(&metrics)?;
            if fs::metadata(&metrics)?.len() == 0 {
                return Err(io::Error::other("empty report preparation metrics"));
            }
            let mut generated = root.to_owned();
            for part in ["tools", "lean-inspector-reg", ".lake", "config"] {
                generated.push(part);
                directory(&generated)?;
            }
            // The benchmark area may be on a different filesystem than the checkout.
            let status = Command::new("cp")
                .args(["-R", "-P", "-p"])
                .arg(generated)
                .arg(work.join(CONFIG))
                .status()?;
            if !status.success() {
                return Err(io::Error::other(
                    "could not export prepared Lake configuration",
                ));
            }
            fs::File::create_new(work.join("ready"))?;
            Ok(0)
        })();
        if matches!(result, Ok(0)) {
            publish(&work, &area)?;
        } else {
            retire(&work)?;
        }
        result
    })
}
