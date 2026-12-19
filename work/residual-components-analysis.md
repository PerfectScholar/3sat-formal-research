# Component-local coverage and balanced vertex assignments

Milestone 69 left a failure in the global tail scan. A variable
in a disjoint component is counted as uncovered by every pair
in another component, even though its value cannot affect any
of those pairs. This milestone separates that source of cost
from the search that remains inside one connected component.

## Scope, witness reconstruction, and work

The implementation reuses the checked closure of the primal
incidence graph with an empty boundary and deduplicates the
sets reached from each active name. Lean proves two intersecting
components are equal. Their union is the active variable set,
each component part has exactly those variables, and their
cardinalities sum to the original number of active names.
It also proves the satisfiability criterion. The original key
has a model exactly when it has no empty row and each part has
a model. The global assignment uses the witness from the unique
component of each variable.

Coverage and the logarithmic cap are computed separately in
each part. If its size is v_i, the checked schedule uses at most
v_i^2(v_i+1) complete formula tests there. The sum is bounded by
v*w*(w+1), where w bounds every component size and v is the
total number of active names. The integrated component solver is
correct for all encoded 3-SAT. These counts concern scheduled
tests and exclude the complete decision fallback's work.

## A connected input with the same coverage failure

Suppose variables form two disjoint sides and any row crossing
them uses names only in a small set of h bridge variables.
For a pair anchored in one side, every active name in the
opposite side outside the bridge set and the pair is uncovered.
Lean proves the deficit bound and the resulting failure of the
logarithmic coverage scan and the complete one-sign scan.

The native reduction makes even- and odd-labeled copies of the
same split-sign formula, adding (0 ∨ 1 ∨ 3). The known model
lift makes name 0 true in the even copy. Satisfiability of
either copy implies satisfiability of the original instance.
The clause connects both sides. The NP-hardness result applies
to connected formulas on which both scans are inert after the
ordinary logarithmically capped repair preprocessing.

## Conditioning on a balanced variable

For each active variable in order, the implementation tests
the component sizes after assigning each of its two values.
It is eligible if every resulting component has at most half
as many active names as the parent. The decision joins the
independent components by conjunction for each value, then uses
disjunction between the two values. A successful step removes
at least the selected variable. If none passes, the existing
decision fallback runs on that piece. Lean checks the full
recursive decision for arbitrary encoded 3-SAT.

If the parent has n active names, the sum of component sizes
after each value is at most n-1. Each size is at most floor(n/2),
so the two branches have a combined sum of squared sizes at
most n(n-1). The saved n units pay the parent visit. Lean checks
at most v^2 structural visits across all starting components,
including one visit for each invocation of the fallback.
The naive incidence implementation makes at most 2v^3 closure
rounds per pivot search before the cost of row scans, and the
result counts only structure and invokes the fallback at the
leaves. No bound on the latter solves a general residual here.

On the one-bridge family, conditioning on name 0 removes the
crossing for either value. When the value is false, the
remaining binary row stays wholly on the odd side. Lean proves
this candidate meets the balance test. The replay uses two
disjoint copies of the 909-variable fixture and rediscovers
six signed pairs per component. One bridge hides all twelve
pairs in the combined 1,818-variable component. Fixing the
bridge variable yields parts of size 908 and 909 for either value.
On paths with 4, 8, 16, 32 and 64 active names, the enumerated
structural visit counts were 6, 21, 77, 293 and 1,141.

## A fixed point of all three new structure tests

Adding a second bridge (4 ∨ 5 ∨ 7) preserves satisfiability.
The known lift also sets the even endpoint 4 to true. The
bridge scopes are disjoint, so one whole bridge survives any
single-variable assignment. Each copy also retains a whole
one-sign broadcast after the assignment. Lean proves the
restricted key still has every unassigned name active and all
of them are connected. No variable can satisfy the balance
test. Both coverage scans still fail, since at most six
bridge names can participate in crossing rows.

Both bridges introduce no new variable names. A safe partial
assignment on the enlarged key would give a safe one on the
earlier subformula using the same names. This proves the entry
repair remains inert. Lean verifies the native deterministic
polynomial reduction from 3-SAT to the simultaneous promise
of one component, no eligible coverage query, no complete
signed pair, and no balanced pivot. The replay finds the
connectivity obstruction in 1,080 signed pivot tests.

The checked visit bound isolates the part of the recursion
that follows visible balanced single-name assignments.
The two-bridge construction retains arbitrary 3-SAT once
this rule cannot divide a component. The complete solver's
fixed polynomial native worst-case time bound remains open.
