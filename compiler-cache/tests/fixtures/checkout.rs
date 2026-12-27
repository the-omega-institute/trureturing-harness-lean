#![cfg(not(verus_keep_ghost))]
use serde_json::json;
use std::{fs, path::PathBuf};

pub struct Fixture(pub PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

impl Fixture {
    pub fn new(case: &str) -> Self {
        let root = std::env::temp_dir().join(format!("lean-staged-{}-{case}", std::process::id()));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    pub fn file(&self, name: &str, data: impl AsRef<[u8]>) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).unwrap();
        path
    }
}

pub fn workspace(d: &Fixture) {
    for (dir, name) in [
        ("Reg", "reg"),
        ("tools/lean-inspector-interface", "leanInspectorInterface"),
        ("tools/lean-inspector-reg", "regInspector"),
    ] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
        d.file(
            &format!("{dir}/lakefile.toml"),
            format!(
                "name='{name}'\nbuildDir='{}{}.lake/build/{name}'",
                "../",
                if dir == "Reg" { "" } else { "../" }
            ),
        );
    }
    for folder in ["D5", "src", "Meta"] {
        fs::create_dir(d.0.join(folder)).unwrap();
    }
    d.file("lakefile.toml", "name='trureturing'");
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
}

pub fn sources(d: &Fixture) {
    workspace(d);
    let mathlib = json!({"name":"mathlib","rev":"a".repeat(40)});
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib]}).to_string(),
    );
    d.file("D5/Root.lean", "import Leaf");
    d.file("D5/Other.lean", "");
    d.file("src/Leaf.lean", "");
}
