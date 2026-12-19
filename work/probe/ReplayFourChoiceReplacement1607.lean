import ResidualFourChoiceReplacementSolve

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.Tests

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

private def digit (n : Nat) : Choice := fromIndex ⟨n%4,Nat.mod_lt n (by decide)⟩

def threeBlockers (fourth : Bool) : Edges 5 := fun i j a b =>
  if i = 4 ∧ j = 4 then fourth || (a != (true,true) && b != (true,true))
  else if i = 0 ∧ 0 < j.val ∧ j.val < 4 then !(a == digit j.val && b == (false,false))
  else if j = 4 ∧ 0 < i.val ∧ i.val < 4 then !(a == (false,false) && b == digit (i.val-1))
  else true

def target : Tag 5 := (0,(false,false))

def alternatives : List Choice := [(false,true),(true,false),(true,true)]

theorem options_are_three : options (initial (threeBlockers false)) target = alternatives := by decide +kernel

theorem pairwise_blockers_alone_allow_obstruction :
    obstructs (threeBlockers false) (initial (threeBlockers false)) target alternatives false = true := by
  decide +kernel

theorem common_block_support_removes_obstruction :
    obstructs (threeBlockers false) (initial (threeBlockers false)) target alternatives true = false := by
  decide +kernel

theorem two_substitutes_are_insufficient : ∀ a b : Choice,
    a ∈ alternatives → b ∈ alternatives →
      obstructs (threeBlockers false) (initial (threeBlockers false)) target [a,b] true = true := by
  decide +kernel

theorem fourth_choice_restores_obstruction :
    obstructs (threeBlockers true) (initial (threeBlockers true)) target alternatives true = true := by
  decide +kernel

theorem blocked_target_is_present : target ∈ initial (threeBlockers false) := by decide +kernel

theorem certified_first_drop : select (threeBlockers false) (initial (threeBlockers false)) = some target := by
  decide +kernel

private def chosenRow (a : Choice) : Fin 5 := ⟨(choiceIndex a).val,(choiceIndex a).isLt.trans (by decide)⟩

private def freeFourth (a b : Choice) : Choice :=
  ([(false,false),(false,true),(true,false)].find? (fun v =>
    (digit ((choiceIndex v).val+1) != a) && (digit ((choiceIndex v).val+1) != b))).getD (false,false)

private def pairContext (a b : Choice) (i : Fin 5) : Choice :=
  if i = 4 then freeFourth a b else
  if i = 0 ∨ i = chosenRow a ∨ i = chosenRow b then (false,false) else (false,true)

private theorem pair_context_data : ∀ a b : Choice, a ∈ alternatives → b ∈ alternatives →
    (∀ i j, threeBlockers false i j (pairContext a b i) (pairContext a b j) = true) ∧
    chosenRow a ≠ 0 ∧ chosenRow b ≠ 0 ∧
    threeBlockers false 0 (chosenRow a) a (pairContext a b (chosenRow a)) = false ∧
    threeBlockers false 0 (chosenRow b) b (pairContext a b (chosenRow b)) = false := by
  decide +kernel

theorem each_pair_fails_on_a_model (a b : Choice) (ha : a ∈ alternatives) (hb : b ∈ alternatives) :
    ∃ w, original (threeBlockers false) w ∧ w 0 = (false,false) ∧
      ∀ u, original (threeBlockers false) u →
        (∀ i ≠ 0, u i = w i) → u 0 ≠ a ∧ u 0 ≠ b := by
  obtain ⟨model,neA,neB,blocksA,blocksB⟩ := pair_context_data a b ha hb
  refine ⟨pairContext a b,model,rfl,fun u ok same => ⟨?_,?_⟩⟩
  · intro eq
    have yes := ok 0 (chosenRow a)
    rw [eq,same _ neA,blocksA] at yes
    exact Bool.false_ne_true yes
  · intro eq
    have yes := ok 0 (chosenRow b)
    rw [eq,same _ neB,blocksB] at yes
    exact Bool.false_ne_true yes

def heldFourth (i : Fin 5) : Choice := if i = 4 then (true,true) else (false,false)

theorem fourth_witness : original (threeBlockers true) heldFourth := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fourth_witness_needs_old (w : Fin 5 → Choice)
    (valid : original (threeBlockers true) w) (same : ∀ i ≠ 0, w i = heldFourth i) :
    w 0 = (false,false) := by
  have one : w 0 ≠ digit 1 := by
    have h := valid 0 1
    change (!(w 0 == digit 1 && w 1 == (false,false))) = true at h
    simpa [same 1 (by decide),heldFourth] using h
  have two : w 0 ≠ digit 2 := by
    have h := valid 0 2
    change (!(w 0 == digit 2 && w 2 == (false,false))) = true at h
    simpa [same 2 (by decide),heldFourth] using h
  have three : w 0 ≠ digit 3 := by
    have h := valid 0 3
    change (!(w 0 == digit 3 && w 3 == (false,false))) = true at h
    simpa [same 3 (by decide),heldFourth] using h
  have finish : ∀ a : Choice, a ≠ digit 1 → a ≠ digit 2 → a ≠ digit 3 → a = (false,false) := by
    decide +kernel
  exact finish _ one two three

def threeColourClique : Edges 4 := fun i j a b =>
  if i = j then a != (true,true) && b != (true,true) else a != b

theorem clique_has_no_model : ¬ ∃ w, original threeColourClique w := by
  rintro ⟨w,model⟩
  have available (i : Fin 4) : w i ≠ (true,true) := by
    simpa [threeColourClique] using model i i
  have low (i : Fin 4) : (choiceIndex (w i)).val < 3 := by
    have lt := (choiceIndex (w i)).isLt
    by_contra! gt
    have eq : choiceIndex (w i) = (3 : Fin 4) := Fin.ext (by omega)
    have h : fromIndex (choiceIndex (w i)) = fromIndex 3 := congrArg fromIndex eq
    have last : fromIndex (3 : Fin 4) = (true,true) := by decide +kernel
    exact available i (by simpa only [fromIndex_inverse,last] using h)
  let colors (i : Fin 4) : Fin 3 := ⟨(choiceIndex (w i)).val,low i⟩
  have injective : Function.Injective colors := by
    intro i j rel
    by_contra ne
    have vals : (choiceIndex (w i)).val = (choiceIndex (w j)).val :=
      congrArg (fun h : Fin 3 => h.val) rel
    have colorEq : choiceIndex (w i) = choiceIndex (w j) := Fin.ext vals
    have eq : w i = w j := by simpa only [fromIndex_inverse] using congrArg fromIndex colorEq
    simpa [threeColourClique,ne,eq] using model i j
  have impossible := Fintype.card_le_of_injective colors injective
  simp at impossible

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.Tests

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

#print axioms agrees_self
#print axioms agrees_symm
#print axioms coherent_cons
#print axioms blockers_exact
#print axioms support_exact
#print axioms support_subset
#print axioms no_obstruction_exact
#print axioms options_exact
#print axioms eraseChoice_mem
#print axioms eraseChoice_lifts
#print axioms eraseChoice_exact
#print axioms allTags_mem
#print axioms allTags_count
#print axioms initial_viable
#print axioms initial_exact
#print axioms select_exact
#print axioms eraseChoice_lt
#print axioms shrinkFuel_exact
#print axioms shrinkFuel_stops
#print axioms shrink_exact
#print axioms shrink_stops
#print axioms shrink_round_bound
#print axioms options_count
#print axioms obstruction_node_bound
#print axioms materialize_exact
#print axioms solvePruned_exact
#print axioms solveWithReplacement_exact
#print axioms solveWithReplacement_split_exact
#print axioms Tests.options_are_three
#print axioms Tests.pairwise_blockers_alone_allow_obstruction
#print axioms Tests.common_block_support_removes_obstruction
#print axioms Tests.two_substitutes_are_insufficient
#print axioms Tests.fourth_choice_restores_obstruction
#print axioms Tests.blocked_target_is_present
#print axioms Tests.certified_first_drop
#print axioms Tests.each_pair_fails_on_a_model
#print axioms Tests.fourth_witness
#print axioms Tests.fourth_witness_needs_old
#print axioms Tests.clique_has_no_model

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

