# The five-auxiliary lower bound with arbitrary exterior signs

Take two disjoint disjunctions, each with at least six variables. Every variable may have its own target sign, and the representing width-three CNF may use arbitrary signed literals. For a fixed auxiliary assignment, record which simultaneous singleton choices extend to a model. This table records accepted pairs directly, so it can represent correlations between its two coordinates.

The majority-closure lemma bounds each coordinate pool by two. If a phase accepts at least three pairs, then on either side two of those pairs share the same choice on the other side. Erase the two differing choices, keeping the shared choice and the auxiliary phase fixed. Exactness forces some clause to fail on this erased assignment. Each of the two accepted assignments restores just one exterior variable, so the failing clause contains both restored literals. It must contain an auxiliary literal as well: any width-three row with only exterior literals can be bypassed on the target by picking a fresh variable in each block. The resulting clause restricts an entire halfcube to those two choices on the chosen side.

If the two sides have bounded halfcubes on distinct coordinates, their complementary choice pools must cover at least 16 pairs inside a quartercube of at most four phases. Every phase must reach the four-pair maximum. Choosing a phase that avoids every other possible bounded halfcube on the free coordinates contradicts this saturation. The two sides' bounded halfcubes therefore have to agree on coordinate and value. Their common halfcube contributes at most four distinct pairs in total. The other halfcube contributes at most two pairs at each of at most eight phases, because a third would force another bounded halfcube. The resulting ceiling of 20 distinct pairs contradicts the required coverage of at least 36.

The earlier sign restriction is absent from `five_aux_of_exact`. The case exclusion follows from the theorem before table synthesis. Given three accepted singleton pairs on one phase, the local certificate uses a comparison of the three pair coordinates and scans the input rows for one falsified by the erased assignment. This uses a linear number of literal inspections with direct access to assignment bits. The theorem takes exact representation as a premise and does not supply a general test for it, a construction with five auxiliaries, or a worst-case solver bound for 3-SAT.

```powershell
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualJointPairCapacity.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualJointAcceptedPairs.lean
pwsh -NoProfile -File work/check-research-lean.ps1 -Source outputs/ResidualJointMixedFourAnalytic.lean
```
