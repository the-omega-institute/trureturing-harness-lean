//! GitHub Actions inputs and the JSON command boundary used by the audit transport.
use crate::Result;
use serde_json::Value;
use std::{
    env::{self, VarError},
    ffi::OsString,
    io::Write,
    process::{Command, Output, Stdio},
};

pub(super) trait AuditIo {
    fn var_os(&self, key: &str) -> Option<OsString>;

    fn var(&self, key: &str) -> std::result::Result<String, VarError> {
        self.var_os(key)
            .ok_or(VarError::NotPresent)?
            .into_string()
            .map_err(VarError::NotUnicode)
    }

    fn invoke(&mut self, command: &mut Command, request: &Value) -> Result<Output>;
    fn forward_error(&mut self, bytes: &[u8]) -> std::io::Result<()>;
    fn report(&mut self, message: std::fmt::Arguments<'_>);
}

pub(super) struct Actions;

impl AuditIo for Actions {
    fn var_os(&self, key: &str) -> Option<OsString> {
        env::var_os(key)
    }

    fn invoke(&mut self, command: &mut Command, request: &Value) -> Result<Output> {
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let sent = serde_json::to_writer(
            child.stdin.take().ok_or("missing component input")?,
            request,
        );
        let output = child.wait_with_output()?;
        if output.status.success() {
            sent?;
        }
        Ok(output)
    }

    fn forward_error(&mut self, bytes: &[u8]) -> std::io::Result<()> {
        std::io::stderr().write_all(bytes)
    }

    fn report(&mut self, message: std::fmt::Arguments<'_>) {
        println!("{message}");
    }
}
