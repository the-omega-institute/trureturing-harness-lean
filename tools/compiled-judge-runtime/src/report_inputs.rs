//! Workspace selection shared by the Report worker and its issuer.
use super::byte_match;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// Each registered input belongs to one installation stage. Recovery
// sources bypass this choice and never enter the host target inventory.
enum Stage {
    BeforeReg,
    Reader,
    Interface,
    Producer,
    Omit,
}

// The Reg owner needs the Inspector projects first. Reader helpers and
// interface sources are copied only after that owner has returned.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == ((inspector && (lean || manifest)) || reg || interface_lake)
))]
fn before_reg(
    inspector: bool,
    lean: bool,
    manifest: bool,
    reg: bool,
    interface_lake: bool,
) -> bool {
    inspector && (lean || manifest) || reg || interface_lake
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (interface && lean)))]
fn after_reg(interface: bool, lean: bool) -> bool {
    interface && lean
}

#[cfg_attr(verus_keep_ghost, verus_spec(stage => ensures
    (stage is BeforeReg) == early,
    (stage is Reader) == (!early && reader),
    (stage is Interface) == (!early && !reader && interface),
    (stage is Producer) == (!early && !reader && !interface && producer),
    (stage is Omit) == !(early || reader || interface || producer),
))]
fn stage_for(early: bool, reader: bool, interface: bool, producer: bool) -> Stage {
    if early {
        Stage::BeforeReg
    } else if reader {
        Stage::Reader
    } else if interface {
        Stage::Interface
    } else if producer {
        Stage::Producer
    } else {
        Stage::Omit
    }
}

// Reader helpers and producers require exact registered paths.
// Neither a shared prefix nor a file extension selects a runtime helper.
#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures
    found == (exists|i: int| 0 <= i < names.len()
        && #[trigger] names@[i].spec_bytes() == path@),
))]
fn registered_input(path: &[u8], names: &[&str]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] names@[j].spec_bytes() != path@,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if byte_match::same_bytes(path, names[i].as_bytes()) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use selection::*;

#[cfg(not(verus_keep_ghost))]
mod selection {
    use super::Stage;
    pub(crate) const CACHE_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const GIT_ADAPTER: &str = "tools/scripts/worktree/lean-git/git";
    pub(crate) const NATIVE: &str = "tools/lean-inspector/native.py";
    pub(crate) const MATERIALS: &str = "tools/lean-inspector/materials.py";
    pub(crate) const RECOVERY: &str = include_str!("../recovery-sources.txt");
    pub(crate) const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");

    // The Report fingerprint also covers these runtime files. The Inspector
    // projects, cache launcher, Git adapter and cached_roots.py are staged
    // separately in their existing order.
    const PRODUCER_INPUTS: &[&str] = &[
        "tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs",
        "tools/lean-inspector/build_inputs.py",
        "tools/lean-inspector/build_work.py",
        "tools/lean-inspector/compiled_scope.py",
        "tools/lean-inspector/direct_report.py",
        "tools/lean-inspector/independent.py",
        MATERIALS,
        NATIVE,
        "tools/lean-inspector/program_inputs.py",
        "tools/lean-inspector/projection_cache.py",
        "tools/lean-inspector/publication.py",
        "tools/lean-inspector/report_trace.py",
        "tools/lean-inspector/report_workspace.py",
        "tools/lean-inspector/scoped.py",
        "tools/scripts/lib/resource-observation-lib.sh",
        "tools/scripts/report/lean-report-input.sh",
        "tools/scripts/report/lean-report-selection.py",
        "tools/scripts/report/report-supervisor.sh",
        "tools/scripts/worktree/cache_material.py",
        "tools/scripts/worktree/lean-cache-input.sh",
        "tools/scripts/worktree/lean_cache.py",
    ];

    pub(crate) const READER_INPUTS: [&str; 3] = [
        CACHE_LAUNCHER,
        GIT_ADAPTER,
        "tools/lean-inspector/cached_roots.py",
    ];

    #[derive(Default)]
    pub(crate) struct ReportInputs {
        pub(crate) manifest: String,
        pub(crate) projects: Vec<&'static str>,
        pub(crate) interfaces: Vec<&'static str>,
        pub(crate) producers: Vec<&'static str>,
    }

    // The target reader consumes names in registration order. The installer
    // consumes the same selection in stage order, including the three reader
    // helpers in their original order immediately after Reg.
    pub(crate) fn report_inputs(files: &'static str) -> ReportInputs {
        let mut inputs = ReportInputs::default();
        for name in files.lines() {
            let lean = name.ends_with(".lean");
            let early = super::before_reg(
                name.starts_with("tools/lean-inspector/"),
                lean,
                name.ends_with("lake-manifest.json"),
                name.starts_with("tools/lean-inspector-reg/"),
                name.starts_with("tools/lean-inspector-interface/lake"),
            );
            match super::stage_for(
                early,
                super::registered_input(name.as_bytes(), &READER_INPUTS),
                super::after_reg(name.starts_with("tools/lean-inspector-interface/"), lean),
                super::registered_input(name.as_bytes(), PRODUCER_INPUTS),
            ) {
                Stage::BeforeReg => inputs.projects.push(name),
                Stage::Reader => (),
                Stage::Interface => inputs.interfaces.push(name),
                Stage::Producer => inputs.producers.push(name),
                Stage::Omit => continue,
            }
            inputs.manifest.push_str(name);
            inputs.manifest.push('\n');
        }
        inputs
    }
}
