# Extending a verified clause database at its cutoff

Milestone #264 asks whether a new interval can reuse the earlier kernel proof when the clause database grows. `TrieRup.extendRows` uses a cutoff to send every earlier index to the existing database and every later index to the new tree. `extendRows_below` proves equality for all earlier indices directly from the definition. `checked_extension` then combines any proof of the old prefix with a checked interval over the extended database. The added interval must still verify all its unit and conflict references against the extended database. The cutoff proof does not require an enumeration of the old rows.

The generator added 1,024 derived clauses, with source IDs from 22,911 to 24,503. There were 1,760 references to input rows and 288 references to 52 distinct earlier derived clauses. No hint in this interval referred to another clause in the same interval. The reused prefix comprised 2,048 derived clauses and 9,533 hints. The generated extension contains no copies of the previous clause tree or its proof blocks. `CoupledRootedTrie3072.first_rows_from_source` proves the enlarged prefix from the original coupled checker, with only `propext`, `Classical.choice`, and `Quot.sound` as axioms.

The new Lean files occupy 177,735 bytes. Extraction and the backward walk took 12.52 s. Compilation of the new database took 16.31 s, each of the eight replay parts took between 16.62 s and 17.49 s when run with four workers, and the final assembly took 13.09 s. The generator still walks the entire trace dependency set and compares the earlier source-ID list before resuming. Every lookup that goes through the extension adds a cutoff comparison. Stacking extensions would add one such comparison for each enclosing cutoff that an old row crosses. No scaling bound for overall kernel compilation follows from this sample.

With the #263 artifacts present, replay from the workspace root:

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualTrieRupExtension.lean
python -B work/monotone-four-certificate/check_rooted_trie_rup.py outputs/CoupledRootedTrie3072 --length 3072 --part-size 128 --chunk-size 16 --jobs 4 --resume outputs/CoupledRootedTrie/ResidualCoupledRootedTrieData.lean
```

This is still a partial proof for one finite synthesis instance. The root closure has 231,654 additions after this prefix, including the empty clause. The general deterministic polynomial worst-case bit-time decision algorithm for arbitrary 3-SAT remains open.
