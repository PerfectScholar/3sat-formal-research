# Milestone 291 — Joint clause selection along a verified path order

Use the shared binary consequence table from #290. After fixing any query pins, an option for a source row is a literal that can be made true together with the pins. The table also decides whether two options can both be true in the binary core. `ordered_iff` checks the source order by requiring that any two options from rows at distance at least two are compatible. The input order is checked directly.

Scan the source rows from right to left. At each row, keep a live literal precisely when it has a compatible continuation among the previous accumulator's viable literals. `viable_iff` proves that this list represents exactly the viable starts of the suffix. `selected_pairs` shows why the order check suffices: adjacent choices are checked by the scan and distant choices are compatible by the order certificate. `possible_exact` then uses majority closure of binary CNF to extend the selected literals and the query pins to one assignment satisfying the entire binary core and every source row.

`ordered_poly`, `scan_poly`, and `refute_poly` give uniform polynomial bit-time bounds, including the order test, every rejected option, the binary table and the #290 fallback. The scan stores only a filtered copy of one source row and a Boolean flag. `attempt_exact` and `refute_exact` verify both satisfiable and unsatisfiable answers.

The comparison uses three distinct ternary rows with nine binary restrictions. Any two source rows are jointly satisfiable with the same binary core, and the direct one-source pass of #290 cannot certify the empty clause. The three rows together are unsatisfiable, and the path scan decides this. Removing one binary restriction leaves the same ordered source rows and changes the answer to satisfiable. The comparison concerns the stated one-source certificate, with no claim about other stages of #290 on the instance.

The procedure decides the formula whenever all nonadjacent source pairs in the supplied order pass the compatibility test. The unrestricted interaction of several ternary rows still requires a more general construction to obtain a complete polynomial solver.

Replay with `pwsh -NoProfile -File work/check-research-lean.ps1 -Source` for `outputs/ResidualPhaseChoicePath.lean`, `outputs/ResidualPhaseChoicePathExact.lean`, `outputs/ResidualPhaseChoicePathNative.lean`, and `outputs/ResidualPhaseChoicePathFixture.lean` in order.
