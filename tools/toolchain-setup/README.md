# Lean toolchain setup

Run `trureturing-lean-toolchain TOOLCHAIN_FILE [--attempts N] [--github-path FILE]`. The executable uses the official elan installer from PATH when the elan binary is absent. The component's mise configuration pins the upstream launcher and archive checksum for each supported platform. The configured elan home is selected through ELAN_HOME or the standard user location. Bootstrap leaves the user's shell profile intact.

With a GitHub path file, setup reads and validates the toolchain file before bootstrapping and appends the bin directory before installing the requested toolchain. Without that option, setup reads the toolchain file after bootstrapping. Elan owns cache detection, installation and selection of the default. The final command prints the active Lake version. Failed bootstrap and toolchain installation are retried up to the supplied positive attempt count, which defaults to three. A failed installation ends before default selection. A failing default or Lake command propagates its exit status.

The Verus contract covers the transition after each completed installation attempt. Success terminates. Failure advances the attempt number by one within the bound or exhausts the budget. Native conformance exercises the actual elan release, isolated cold and warm homes, failed installation, recovery and child exit propagation.
