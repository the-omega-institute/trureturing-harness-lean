# Benchmark producer inputs

The ordinary scoped-report benchmark runs this command on its selected candidate and historical checkout.

```sh
trureturing-benchmark-producer-inputs "$candidate" "$candidate_sha" "$historical" "$historical_sha" > "$area/producer-paths"
```

The command reads the candidate commit's registered Lean, Inspector and Scribe path sets. It stages the selected host files absent from the historical commit. The original Git blob, file mode, and sorted output paths bind the subsequent paired-tree comparison to that issuer. Existing historical files, benchmark content and the three retained overlay files have their own comparison owners. Empty selections produce an empty path file. Repeating the call verifies existing staged files, and a conflicting file or index entry fails the operation.

The report issuer independently validates the tool-owned inputs named by the same declaration when it builds and admits a full report.
