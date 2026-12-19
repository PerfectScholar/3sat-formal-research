# Research handoff

## Scope

The core ledger contains research arguments, check notes, theorem names, source references and unresolved conditions. The source manifest distinguishes registered results from supplemental files. An additional coverage-line directory preserves the separate line's existing mathematical files. For claims that depend on the order of events, use the legacy crosswalk and the ledger rather than file modification times.

The original goal includes five separate requirements: an algorithm for every valid input, totality, exact SAT/UNSAT correctness, a uniform fixed polynomial bound on the complete binary bit cost, and a final connection to the formal complexity-theoretic statement without extra unproved mathematical premises. The latest ledger records remaining completeness requirements. A sound partial solver may return none without deciding its input.

## Selected existing results

| Milestone | Recorded contribution | Review boundary |
|---|---|---|
| [#97–99](../outputs/ResidualNAESeparatorParity.lean) | Minimal non-2-colorable systems, boundary decompositions and private veto phases | Computing general boundary relations can retain the original decision difficulty. |
| [#593](../outputs/ResidualChoiceFrontierRowFactors.lean) | Exact support and Cartesian factorization of explicit relation tables | Constructing the explicit table from a compact formula can be costly. |
| [#1365](../outputs/ResidualSameScopeBinaryLeafControls.lean) | Leaf elimination with satisfiable and unsatisfiable cyclic controls | Fixed points do not establish a universal canonical core. |
| [#1463](../outputs/ResidualCNFParityEliminationFundamentalBlocks.lean) | Fundamental-cycle blocks invariant under the spanning forest; exact fixed-coordinate affine decompositions | Other representations and additional conditioning may expose further structure. |
| [#1463 bridge](../outputs/ResidualCNFParityEliminationFundamentalBlocksNative.lean) | NP-hardness of the single-block class and the conditional theorem P_eq_NP_if_one_block_solver | The required solver on the class remains a premise. |
| [#1907](../outputs/ResidualColourNeighbourhoodBoundaryNAEAffineGuideReducedComponents.lean) | Finest reduced-affine components relative to the visible relation and retained scopes | The result is relative to the stated representation and feasibility condition. |
| [#2457](../outputs/ResidualNAEQuadraticSignedBalanceDirectCNF.lean) | Direct CNF reduction and P_eq_NP_of_positive_coverage | Positive coverage of all satisfiable 3-SAT instances remains unproved. |
| [#2494](../outputs/ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullMoveControls.lean) | Fano example with empty full pair-affine consequences but global infeasibility | Pair-affine information alone does not characterize feasibility. |
| #2495 | Centered signed quadratic energy with a restricted exactness condition | General domains can leave slack. |
| [#2506](../outputs/ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadic.lean) | Exact parity projection of integer congruence systems modulo powers of two | Integer congruence feasibility does not imply Boolean feasibility. |
| #2513 | Representative closure and nonredundant witnesses in an explicit relative affine chart | Uniform chart construction and a global polynomial bound on the necessary denials remain open in the recorded assessment. |

The table is a navigational selection from registered results, not a mathematical novelty assessment. Review exact statement types and axiom dependencies in the source. For #2495 and #2513 consult the milestone index for every module and recorded check.

## Current recorded frontier

At #2513 the ledger says the relative coverage solver assumes an explicit affine chart. It identifies uniform chart construction and a bound on the required denials as unresolved, with general arbitrary 3-SAT still open. Earlier bridges retain their individual conditions. Refer to the full ledger for their exact wording and source paths.

The backward and forward depth observations reflect the audited graphs, not elapsed mathematical distance. In particular, the prior #2465/#2467 measurements are historical snapshots, not fresh results at #2513. The previous audit's C, XD, YD and ZD tables preserve their respective definitions and missing values.

## Review priorities

1. Validate an individual theorem statement, intended semantics and all relevant premises against the archived source.
2. Reproduce its import closure with pinned upstream dependencies and record elapsed time and failures.
3. Compare selected results with published mathematics and cite earlier related work.
4. File a specific issue when a bridge still has a premise, a solver returns none, or a purported complexity bound omits work.
5. Record future changes separately from this frozen milestone snapshot.

The project includes a long human–AI interaction history, but this repository captures mathematical artifacts and selected audit summaries. Historical private messages and the workstation environment were not copied verbatim.
