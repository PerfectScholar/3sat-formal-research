# Bounded refutations through normalization and recovery

A refutation ends at an empty clause. A unit step fixes the only
literal of a clause. A decision fixes the same variable to both
values and requires refutations of both restrictions. The depth
counts decisions on each path. Unit steps have zero decision cost.

## Conservation of depth

Fixing an arbitrary variable cannot increase the depth of a given
refutation. If the variable was a decision, continue down the
selected branch. If it was a unit, either continue under its forced
value or obtain an empty clause immediately. Restrictions on
different names commute. This gives a transfer for a sequence of
restrictions. An injective renaming and coordinate sign flips
transport the same proof, with the children interchanged at flipped
decisions.

Erasing the clauses touched by a certified autarky is exactly the
restriction along its prescribed assignment. Satisfied clauses
drop and each retained clause avoids the assigned names. This
identity applies to each validated plan inside each orientation
trial and preserves depth when the removals are combined. A refutation
of a subformula also refutes any superformula at the same depth.

## Complete scan at fixed depth

Each node runs the library unit propagator. If no empty clause is
obtained and depth is available, scan the occurring variables and
try both restrictions. The scan returns true exactly when a bounded
refutation exists. For every fixed depth Lean proves a deterministic
multitape polynomial bound on the binary encoding, including
unsuccessful scans, unit detection, and the induced restrictions.
With `v` occurring names the number of recursive calls at depth
at most `d` is at most `(2v+1)^d`, by charging at most `2v`
children per call. This count is a separate analytic estimate.
Lean also proves that setting the depth to the number of occurring
variables recognizes every unsatisfiable formula. The fixed-depth
multitape theorem gives no fixed exponent for that variable budget.

The depth used by the partial decision is four, after the two-layer
recovery. A refutation immediately returns false. The other cases
use the previous decision path.

## The earlier boundary family

The normalized eight-clause contradictory core is refuted by fixing
two gadget variables and two copies in the first core row.
Each of the sixteen resulting branches is refuted by unit propagation.
Adding arbitrary earlier width-three rows only shifts occurrence
labels and preserves the copy of the normalized core. The protection
rows, the decorative blocks, all coordinate flips, and both certified
erasures preserve the four-decision bound.

The explicit source list has the same canonical key as the earlier
boundary family. Its old minimum-name worklist had at least (2^n)
expansions on the unnormalized source. The proof of that lower
bound uses the old minimum-name policy and the source labels.
The observed old worklist counts on normalized sources are finite
measurements.

## Replay

Unit propagation uses the pinned library module
`CslibFrontier.Logics.Propositional.CNF.UnitPropagation`. With the
earlier dependencies already built, compile that module using the
pinned Lean and library path, then compile these output modules in
order with `./work/check-research-lean.ps1 -Source outputs/<module>.lean`.

1. `SupportBlindNative`
2. `CanonicalResidualBoundary`
3. `ResidualProbeTrace`
4. `ResidualProbeAutarky`
5. `ResidualProbeTransport`
6. `ResidualProbeNative`
7. `ResidualProbeBoundary`
8. `ResidualProbeLimit`

Run `py -3.12 -B outputs/residual_probe_experiment.py`. At `n=0`
and `n=7`, the older worklist visited 107 and 3,973 keys after
normalization and frequency preparation. Each of the eight sizes
has a four-decision certificate with sixteen refuted leaves.
The detector may examine other candidate decisions before finding
that certificate. The `n=0` protected normalized source exceeds
depth three in the replay.

Two explicit decorated analogues with shuffled literals, sparse
64-bit labels and arbitrary coordinate flips shrink from 19,583 and
21,833 clauses to 71 and 113. Each still refutes all sixteen choices
of the translated four variables. Lean proves that the 32-clause,
twelve-variable odd parity formula is unsatisfiable. Evaluation of
the Lean implementation and the independent replay both return
false from the four-decision scan on this example.

To build the unit-propagation prerequisite from the workspace root
when its artifact is missing, use the pinned paths below.

```powershell
$workspace = (Get-Location).Path
$library = Join-Path $workspace 'work/complexitylib'
$build = Join-Path $library '.lake/build/lib/lean'
$lean = Join-Path $workspace 'work/lean-4.36.0-rc2-windows/bin/lean.exe'
$dependencies = Get-ChildItem (Join-Path $library '.lake/packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@($build, (Join-Path $workspace 'work/lean436-artifacts')) + @($dependencies)) -join ';'
$module = 'CslibFrontier/Logics/Propositional/CNF/UnitPropagation'
& $lean "--root=$library" -o (Join-Path $build "$module.olean") (Join-Path $library "$module.lean")
```
