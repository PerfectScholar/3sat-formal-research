# Charged boundary splits

For an input formula `f` and a candidate boundary `D`, the new rule charges
`price f + ∑ g ∈ childMenu f D, weight g` against `weight f`. The menu contains
the distinct connected subformulas shared across legal assignments to `D`.
Lean verifies that the solver preserves satisfiability. Under the leaf price
bound, induction on fuel bounds the total declared charge by the root weight.
A positive local price gives strict weight descent for every charged child.

The previous balanced boundaries of size at most `k` fit this rule at unit
price with weight `max 1 (n^(k+1))`. The fixture also has a nonbalanced cut
on four variables whose two assignments share one three-variable child.
It is admitted with linear weight and incurs two declared unit charges for
one split followed by a leaf.

## Limitation of variable-count budgets

The paired ternary clauses and two switch clauses define a family with
`n+3` active variables for every `n > 0`. Splitting on the switch yields two
different connected children, each with `n+2` active variables and no unit
clauses. Flipping all literal signs also fails to identify the two keys.
The unit-price rule rejects weight `max 1 (m^d)` once `n+2 > 2d`.

Any variable-count weight `W` admitting the specified split for every member
of the family must obey `1 + 2 W(n+2) ≤ W(n+3)`. Lean derives `2^j ≤ W(j+4)`.
This lower bound applies to that admission requirement. The existing
resolution operator eliminates the switch and returns exactly the common
ternary clauses for each member. The unique candidate resolvent is tautological,
so projection can bypass both child evaluations on this family.

The total-charge theorem counts the chosen prices, including an assigned leaf
price for fallback. A native runtime theorem still needs to justify those
prices for candidate search, subformula construction and exact fallback.
The examples exhibit one shared child and two bypassed child evaluations.
They give no measurement of a nonlinear end-to-end saving.

Replay `ResidualChargedSplits.lean`, `ResidualChargedSplitBarrier.lean` and
`ResidualChargedSplitFixtures.lean` in order using `work/check-research-lean.ps1
-Source outputs/<name>.lean`. The fixture contains twelve executable guards.
