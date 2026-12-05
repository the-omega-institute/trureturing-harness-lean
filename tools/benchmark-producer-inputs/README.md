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
