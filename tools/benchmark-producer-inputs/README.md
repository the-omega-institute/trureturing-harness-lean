# Benchmark producer inputs

The ordinary scoped-report benchmark runs this command on its selected candidate and historical checkout.

```sh
trureturing-benchmark-producer-inputs "$candidate" "$candidate_sha" "$historical" "$historical_sha" > "$area/producer-paths"
```

The command reads the candidate commit's registered Lean, Inspector and Scribe path sets. It stages the selected host files absent from the historical commit. The original Git blob, file mode, and sorted output paths bind the subsequent paired-tree comparison to that issuer. Existing historical files, benchmark content and the three retained overlay files have their own comparison owners. Empty selections produce an empty path file. Repeating the call verifies existing staged files, and a conflicting file or index entry fails the operation.

The report issuer independently validates the tool-owned inputs named by the same declaration when it builds and admits a full report.

The `paired-filemap` operation takes the same two checkouts and commit IDs and writes the effective root FILEMAP to standard output. It carries forward the original literal declaration for a retained historical infrastructure file when the candidate removed both that file and its registration. Candidate declarations and historical content keep their existing registrations. The historical CLI reads the effective FILEMAP before comparing the same content delta under the same overlay.

The ordinary comparison captures its original changed paths before applying any candidate files. In the historical checkout, run the published Scribe to select the affected Lean targets and write the benchmark manifests.

```sh
trureturing-benchmark-producer-inputs plan "$scope" "$changed" "$scribe" "$plan_directory"
```

The command requires the original commit for the selected benchmark scope. It passes that commit’s parent to Scribe, retains the complete Scribe selection in `plan.json`, and writes `changed`, `roots`, `documents` and `targets` together.

Before switching benchmark worktrees, run `retain-inputs CANDIDATE SHA REQUESTED_SHA AREA DEFAULT_PROTOCOL`. Use an empty requested SHA for the invoking branch. The command checks the selected Git blobs, writes the candidate manifests and `overlay.sha256` together under a new `AREA`, and prints the workflow outputs. A reviewed candidate requires its aggregate lock. An ordinary candidate that has retired the lock uses the host's default historical protocol.

For an explicitly selected historical release, use `reviewed-plan` with the same four arguments. It checks the installed archive marker against the SHA-256 in the selected tools pin before invoking Scribe. A rejected historical input exits with status 1.

After the scope has been planned, bind its candidate overlay and historical
comparison base. The controller provides the selected checkout, its commit,
the historical checkout and commit, the benchmark area, the installed
chrono-ci executable, the controller commit and selection mode.

```sh
trureturing-benchmark-producer-inputs bind-comparison \
  "$candidate" "$candidate_sha" "$historical" "$historical_sha" \
  "$area" "$chrono_ci" "$controller_sha" ordinary
```

Use `reviewed` for an explicitly selected candidate, which requires the
original aggregate pin and does not import supplemental producer paths.
Ordinary mode supports a committed absence of the candidate lock. Its historical
working lock must already have been removed, and a candidate with a committed
lock must have that lock restored after the ordinary planner returns.

The comparison verifies the retained source blobs, the effective paired
FILEMAP, the selected producer paths and modes, the historical content delta,
and the original changed-path manifest. It records the paired tree and base,
candidate selection, present candidate file digests, lock disposition and all
four manifest digests in `comparison.json`. It changes only the plan's base
and writes `paired-paths`. The real Git index is preserved. The historical arm
restores the original overlay files and supplemental paths before running its
published tools.

After the untouched historical report and request finish, `pair-reference-inputs CANDIDATE SHA HISTORICAL HEAD AREA` installs the report configuration additions authenticated by the candidate comparison. It records both original registrations, their published tools locks and the added profiles in `AREA/reference-input-pair.json`. The receipt includes the historical publisher’s selected source digests and both canonical Lean report registration projections. The verifier reconstructs each historical issuer from those bytes and checks the executable and source digests in every module origin.

Run its report generation again in a separate directory, then invoke `verify-reference-inputs CANDIDATE_AREA HISTORICAL_AREA PAIRED_AREA`. It validates all five members of the three actual reports, the original and effective source-input maps, each issuer, and the common report and input attestation. The result is `PAIRED_AREA/reference-input-verdict.json`.

For an explicitly reviewed commit, the independent input planner accepts the
controller checkout and SHA, the reviewed checkout and SHA, and a checkout of
the Inspector source at the reviewed lock's `source_sha`. Run it from the
historical scope checkout with the changed-path manifest already captured.

```sh
trureturing-benchmark-producer-inputs reviewed-inputs-plan \
  "$scope" "$changed" "$scribe" "$output" "$controller" "$controller_sha" \
  "$reviewed" "$reviewed_sha" "$inspector_source"
```

The planner reads the required Inspector files and their modes from Git blobs.
The benchmark profile records its paired Scribe release’s compiled project source
digest in `vars.scribe_compiled_project_sources_sha256`. The temporary checkout
uses this digest alongside the registered parser and project resources. The planner
supplies the recorded Inspector bytes to the v2 Scribe reader and runs the existing
plan command in a temporary clone under the output's parent directory. The
historical candidate's plan and the changed, roots, documents and targets
manifests use the same output format as the archived invocation. When the
caller has an installed tools directory, its marker must match the reviewed
Git lock. The temporary planning checkout uses component inputs.
