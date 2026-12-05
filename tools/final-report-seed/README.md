# Final report lane seed

The compiler report job runs this command from the producer checkout. It takes a module plan and lane and loads the protected Release reader helpers from the workflow checkout.

The command admits a lane against the producer's Git identity, then binds each selected report key and the Mathlib revision and version to that checkout. Pass the workflow profile's installed Lean archive reader directory with `--reader-root`. The protected Release reader handles archive selection, verification and installation. Lake rechecks installed facets against the final compiler artifacts.

The Rust integration fixtures exercise the command's lane projection and checkout binding. The Verus root is the production `src/main.rs`.
