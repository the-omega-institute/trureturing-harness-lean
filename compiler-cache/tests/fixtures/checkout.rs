#![cfg(not(verus_keep_ghost))]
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
