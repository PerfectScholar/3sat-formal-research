import ResidualGuardedParityDelayedSyndromeCNFFrontierCapped

/-! A polynomial encoded-table budget covers every input with polynomially many frontier states. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardedCoreProjection (interface)
open TernaryTable (Table)

def sampleSpace (f : CNF Nat) : Nat := 2 * (encNames f.vars).length + 1

private theorem advance_bits_le (left : CNF Nat) (row : Clause Nat) (right : CNF Nat) (states : Table)
    (w : Nat) (fits : (interface (left ++ [row]) right).length ≤ w) :
    (encTable (advance left row right states)).length ≤ 2^w * sampleSpace (left ++ row :: right) := by
  let prefixRows := left ++ [row]
  let current := advance left row right states
  have source : prefixRows ++ right = left ++ row :: right := by simp [prefixRows,List.append_assoc]
  have scope : (interface prefixRows right).Sublist (CNF.vars prefixRows) :=
    List.filter_sublist.trans (List.dedup_sublist _)
  have whole : (CNF.vars prefixRows).Sublist (CNF.vars (left ++ row :: right)) := by
    rw [← source]
    simp only [CNF.vars,List.flatten_append,List.map_append]
    exact List.sublist_append_left _ _
  have each (s : List Nat) (hs : s ∈ current) :
      (encNames s).length ≤ (encNames (CNF.vars (left ++ row :: right))).length :=
    length_encList_sublist encNat ((advance_projected hs).trans (scope.trans whole))
  have n : current.length ≤ 2^w :=
    (advance_length left row right states).trans (Nat.pow_le_pow_right (by decide) fits)
  exact (length_encList_le encNames _ each).trans (Nat.mul_le_mul_right _ n)

theorem runCapped_of_width {cap w : Nat} {left right : CNF Nat} {states : Table}
    (ternary : ∀ c ∈ right, c.length ≤ 3) (bound : width left right ≤ w)
    (budget : 2^w * sampleSpace (left ++ right) ≤ cap) :
    runCapped cap left states right = some (run left states right) := by
  induction right generalizing left states with
  | nil => rfl
  | cons row rest ih =>
    have shape := ternary row List.mem_cons_self
    have next : width (left ++ [row]) rest ≤ w := (le_max_right ..).trans bound
    have current : (interface (left ++ [row]) rest).length ≤ w := (interface_le_width ..).trans next
    have fits := (advance_bits_le left row rest states w current).trans budget
    have full := advanceWith_eq 3 left row rest states ((fresh_length_le ..).trans shape)
    have accepted : limitAdvance cap (left,row,rest,states) = some (advance left row rest states) := by
      simp only [limitAdvance,ite_eq_left shape,full,ite_eq_left fits]
    simp only [runCapped,run,accepted,Option.bind_some]
    exact ih (fun c hc => ternary c (List.mem_cons_of_mem _ hc)) next
      (by simpa only [List.append_assoc,List.singleton_append] using budget)

def polyBudget (d : Nat) (f : CNF Nat) : Nat :=
  ((encCNF f).length+1)^d * sampleSpace f

theorem polyBudget_poly (d : Nat) : ComputableInPolyTime (polyBudget d) encCNF encUnary := by
  have size := unary_add' (encoding_length encCNF) (const 1)
  have pow : ComputableInPolyTime (fun f : CNF Nat => ((encCNF f).length+1)^d) encCNF encUnary := by
    induction d with
    | zero => exact const 1
    | succ n ih => simpa only [pow_succ] using unary_mul' ih size
  have names := (encoding_length encNames).comp (CNF.computableInPolyTime_vars encNat)
  exact unary_mul' pow (unary_add' (unary_mul' (const 2) names) (const 1))

def decideWithPolyBudget (d : Nat) (f : CNF Nat) : Option Bool := decideCapped (polyBudget d f,f)

theorem decideWithPolyBudget_poly (d : Nat) :
    ComputableInPolyTime (decideWithPolyBudget d) encCNF (encOption encBool) :=
  decideCapped_poly.comp ((polyBudget_poly d).prod id')

theorem decideWithPolyBudget_exact {d : Nat} {f : CNF Nat} {b : Bool}
    (ok : decideWithPolyBudget d f = some b) : b = true ↔ f.Satisfiable :=
  decideCapped_exact (q := (polyBudget d f,f)) ok

theorem decideWithPolyBudget_of_width {d : Nat} {f : CNF Nat}
    (ternary : ∀ c ∈ f, c.length ≤ 3) (fits : 2^(width [] f) ≤ ((encCNF f).length+1)^d) :
    decideWithPolyBudget d f = some (decideCNF f) := by
  have budget : 2^(width [] f) * sampleSpace ([] ++ f) ≤ polyBudget d f :=
    Nat.mul_le_mul_right _ fits
  have accepted := runCapped_of_width (left := []) (states := [[]]) ternary le_rfl budget
  simp only [decideWithPolyBudget,decideCapped,accepted,Option.map_some,decideCNF]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.decideWithPolyBudget_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.decideWithPolyBudget_of_width
