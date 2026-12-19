# Checked affine consequences under signed changes and restrictions

Milestone 90 used the polarity of a shortened wire row to identify
its source. A flip of one occurrence copy changed a proposed clause.
The new proposer uses only variable incidence. After removing the
pin names, a two-name row proposes each name as a partner of the
other. A slot is recovered when at least one incident row proposes a
partner and all those proposals agree. The two shortened wires in a
normalized clause agree regardless of their signs. The normal-form
theorem also accounts for unused slots in unary and binary rows.

The resulting lists of names propose supports. The checker tries
each right-hand side of the proposed parity equation, including
supports read directly from the input. To certify an equation it
checks each clause excluding a falsifying value pattern. It adds
units negating that clause and searches for a refutation with at
most two decisions on any path, allowing unrestricted unit
propagation. Every extracted equation is a logical consequence of
the input. Gaussian elimination can reject if the equations have
no common solution.

## Verified scope and cost

- The native checker includes all support discovery, unsuccessful
  candidate checks, and the affine solve. A formula with m rows
  proposes at most 2m+1 supports counting duplicates, since the
  inverse returns at most one proposal per row. It tries at most
  two charges and checks at most four clauses per proposal and
  charge. All operations use the binary encoding of labels.
- If a source of width at most three contains the full clausal
  encoding of any inconsistent system of distinct-name equations
  of arity at most three, the checker rejects its native
  normalization. This holds after every injective change of names,
  independent polarity flip at any name, and permutation of the
  clause list. The theorem handles any other source clauses of
  width at most three. A polarity flip adds the parity of the
  flipped coordinates to the right-hand side of each equation.
- Substitution commutes with the clausal expansion of an affine
  equation, including repeated variable names. If a parent equation
  has been checked, the substituted equation still has clause
  certificates of depth at most two in the restricted formula.
  The native cost to carry an entire selected system through one
  restriction is polynomial. This permits retaining a parent
  equation even when a fresh run does not propose its new support.
  The integrated checker does not yet carry or combine these
  equation systems along its general search branches.

## Discovery boundary

The six-clause formula `hidden` makes its two terminals equal.
When one terminal is true and the other false, two binary clauses
force both intermediate variables false, falsifying a ternary
clause. Both directions are certified by unit propagation alone.
Neither of the observed ternary supports nor any observed binary
support contains the pair of terminals. The unsigned partner
scan proposes duplicate occurrences of only one terminal per
ternary clause. Lean verifies the full extracted system is
`0 = 0`, `y + y = 0`, `x + x = 0`.

The boundary isolates proposal coverage from proof depth. The
formula is satisfiable, so this result concerns the strength of
the inferred equations. An exhaustive pair sweep would reach this
particular relation with a polynomial number of candidates. The
record leaves open which additional candidates, and which
combinations of verified equations from different restricted
inputs, can give a uniform bound on the remaining search.

## Replay

Use the pinned Lean 4.36.0-rc2 environment and the prerequisites
listed in `work/residual-affine-certificate-analysis.md`. Run
`./work/check-research-lean.ps1 -Source outputs/<module>.lean`
with the modules in this order.

1. `SupportBlindRecovery`
2. `ResidualAffineScopes`
3. `ResidualAffineScopeTransport`
4. `ResidualAffineScopeNative`
5. `ResidualAffineScopeNormalized`
6. `ResidualAffineScopeRestriction`
7. `ResidualAffineScopeBoundary`
8. `ResidualAffineScopeFixtures`

Run `py -3.12 -B outputs/residual_affine_scope_experiment.py`.
The independent replay performs the complete depth-two extractor
on the 35-clause normalization of a mixed unary/binary contradiction,
in two presentations. It checks recovery and all four local
decision phases for the expected affine rows on the 181-, 237-,
and 349-clause ladder normalizations, with four presentations
each. The presentations use random flips, sparse 61-bit labels
and shuffled rows. They also shuffle literals within rows, which
is checked only by the finite replay here. The replay verifies
the full six-clause boundary and checks its 10 models explicitly.

The integrated fallback is correct for arbitrary binary-encoded
3-SAT. A single fixed polynomial bound on its general worst-case
running time remains open.
