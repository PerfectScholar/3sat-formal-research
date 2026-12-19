import ResidualSignedChoiceAlternatingExample

/-! A maximum matching's row set can exclude every compatible model. -/
namespace CanonicalResidual.SignedChoice.FixedRows

open Cslib.Logic.PL
open CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral (table)

def occurrenceRows (f : CNF Nat) (positions : List Nat) (l : Literal Nat) : List Nat :=
  positions.filter (fun i => (f.getD i []).contains l)

theorem mem_occurrenceRows {f : CNF Nat} {positions : List Nat} {l : Literal Nat} {i : Nat} :
    i ∈ occurrenceRows f positions l ↔ i ∈ positions ∧ l ∈ f.getD i [] := by
  simp [occurrenceRows]

def trappedPositions : List Nat := [1,2,3,5,6,7,8,9,10]

def unsignedWitness : Reservation :=
  [(3,(0,true)),(7,(1,false)),(5,(2,false)),(1,(3,true)),(6,(4,false)),(9,(5,false)),
    (2,(6,false)),(8,(7,false)),(10,(8,false))]

theorem trapped_unsigned : Reserve table unsignedWitness ∧
    (unsignedWitness.map Prod.fst).toFinset = trappedPositions.toFinset := by
  have rows : (unsignedWitness.map Prod.fst).Nodup := by decide +kernel
  have vars : (unsignedWitness.map (fun e => e.2.1)).Nodup := by decide +kernel
  have scope : (unsignedWitness.map (fun e => e.2.1)).toFinset = table.distinctVars.toFinset := by decide +kernel
  have checks : unsignedWitness.all
      (fun e => decide (e.1 < table.length) && (table.getD e.1 []).contains e.2) = true := by decide +kernel
  refine ⟨⟨rows,vars,scope,fun e used => ?_⟩,by decide +kernel⟩
  obtain ⟨bound,occurs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks e used)
  exact ⟨of_decide_eq_true bound,List.contains_iff_mem.mp occurs⟩

theorem positive_names_absent :
    occurrenceRows table trappedPositions (1,true) = [] ∧
    occurrenceRows table trappedPositions (2,true) = [] ∧
    occurrenceRows table trappedPositions (4,true) = [] := by decide +kernel

theorem only_shared_position : occurrenceRows table trappedPositions (0,false) = [9] ∧
    occurrenceRows table trappedPositions (7,true) = [9] := by decide +kernel

theorem forced_collision (a : Nat → Bool) (solved : table.eval a = true)
    (owner : Fin 9 → Nat) (offered : ∀ v, owner v ∈ occurrenceRows table trappedPositions (v.val,a v.val)) :
    owner 0 = 9 ∧ owner 7 = 9 := by
  obtain ⟨one,two,four⟩ := positive_names_absent
  have zeroSign {v : Fin 9} (absent : occurrenceRows table trappedPositions (v.val,true) = []) :
      a v.val = false := by
    cases h : a v.val
    · rfl
    · have used := offered v
      rw [h,absent] at used
      exact (List.not_mem_nil used).elim
  have h1 : a 1 = false := zeroSign (v := 1) one
  have h2 : a 2 = false := zeroSign (v := 2) two
  have h4 : a 4 = false := zeroSign (v := 4) four
  have row0 : [(0,false),(1,true),(2,true)] ∈ table := by decide +kernel
  have row4 : [(1,true),(4,true),(7,true)] ∈ table := by decide +kernel
  have h0 : a 0 = false := by
    have yes := (CNF.eval_eq_true_iff ..).mp solved _ row0
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,h1,h2] using yes
  have h7 : a 7 = true := by
    have yes := (CNF.eval_eq_true_iff ..).mp solved _ row4
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,h1,h4] using yes
  have w0 : owner 0 ∈ occurrenceRows table trappedPositions (0,a 0) := offered 0
  have w7 : owner 7 ∈ occurrenceRows table trappedPositions (7,a 7) := offered 7
  rw [h0,only_shared_position.1] at w0
  rw [h7,only_shared_position.2] at w7
  exact ⟨List.mem_singleton.mp w0,List.mem_singleton.mp w7⟩

theorem trapped_no_signed_matching : ¬ ∃ a : Nat → Bool, table.eval a = true ∧
    ∃ owner : Fin 9 → Nat, Function.Injective owner ∧
      ∀ v, owner v ∈ occurrenceRows table trappedPositions (v.val,a v.val) := by
  rintro ⟨a,solved,owner,injective,offered⟩
  obtain ⟨first,last⟩ := forced_collision a solved owner offered
  exact (by decide : (0 : Fin 9) ≠ 7) (injective (first.trans last.symm))

theorem trapped_no_reservation : ¬ ∃ p : Reservation, Reserve table p ∧
    (p.map Prod.fst).toFinset = trappedPositions.toFinset ∧
    ∃ a : Nat → Bool, Respects p a ∧ table.eval a = true := by
  classical
  rintro ⟨p,⟨rows,_,scope,valid⟩,positions,a,agrees,solved⟩
  have live : ((List.range 9).all (fun v => table.distinctVars.contains v)) = true := by decide +kernel
  have finds (v : Fin 9) : ∃ e ∈ p,e.2.1 = v.val := by
    have inFormula := List.contains_iff_mem.mp
      (List.all_eq_true.mp live v.val (List.mem_range.mpr v.isLt))
    have used : v.val ∈ (p.map (fun e => e.2.1)).toFinset := scope.symm ▸ List.mem_toFinset.mpr inFormula
    exact List.mem_map.mp (List.mem_toFinset.mp used)
  choose edge used label using finds
  let owner (v : Fin 9) : Nat := (edge v).1
  have offered (v : Fin 9) : owner v ∈ occurrenceRows table trappedPositions (v.val,a v.val) := by
    have inPosition : owner v ∈ trappedPositions.toFinset := positions ▸
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨edge v,used v,rfl⟩)
    have sign := agrees (edge v) (used v)
    rw [label v] at sign
    apply mem_occurrenceRows.mpr
    refine ⟨List.mem_toFinset.mp inPosition,?_⟩
    rw [sign,← label v]
    exact (valid (edge v) (used v)).2
  have injective : Function.Injective owner := by
    intro v w same
    have eq : edge v = edge w := List.inj_on_of_nodup_map rows (used v) (used w) same
    exact Fin.ext ((label v).symm.trans ((congrArg (fun e => e.2.1) eq).trans (label w)))
  exact trapped_no_signed_matching ⟨a,solved,owner,injective,offered⟩

theorem same_formula_other_rows : ∃ a : Nat → Bool, Respects sameRowGood a ∧ table.eval a = true :=
  reservation_good_model

end CanonicalResidual.SignedChoice.FixedRows
