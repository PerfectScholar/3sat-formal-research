import ResidualAffineObservationRankPrivateGroupExteriorEliminateSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupMass (locked locked_exact)

set_option maxHeartbeats 10500000
set_option maxRecDepth 23500

private def removed : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]
private def retained (b : Bool) : CNF Nat := [[(1,false)],[(2,false)],[(3,false)],[(4,b)]]
private def source (b : Bool) : Query := ([],removed ++ retained b)
private def compiled (b : Bool) : Query := (reduce 1 (source b) removed).getD (source b)
private def ports : List Nat := [1,2,3,4]

theorem outputs_record_four_literal_restriction :
    (reduce 1 (source true) removed).isSome = true ∧
    (reduce 1 (source false) removed).isSome = true ∧
    (compiled true).2.any (fun c => c.length == 4) = true ∧
    (compiled false).2.any (fun c => c.length == 4) = true ∧
    observationRank (source true) = 5 ∧ observationRank (compiled true) = 4 := by
  decide +kernel

theorem previous_guard_declines :
    PrivateRank.Components.decideBlock 1 (([],ports),removed) = some true := by
  decide +kernel

private def exteriorOr (a : Assignment) : Bool := a 1 || a 2 || a 3 || a 4

private theorem group_formula (a : Assignment) :
    removed.eval a = ((a 0 || a 1 || a 2) && (!a 0 || a 3 || a 4)) := by
  simp [removed,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_assoc]

theorem exact_four_literal_projection (a : Assignment) :
    Satisfiable (locked [] ports a,removed) ↔ exteriorOr a = true := by
  constructor
  · rintro ⟨b,hb,yes⟩
    have reads := (locked_exact ..).mp hb |>.2
    have one := reads 1 (by decide)
    have two := reads 2 (by decide)
    have three := reads 3 (by decide)
    have four := reads 4 (by decide)
    rw [group_formula,one,two,three,four] at yes
    cases bit : b 0 <;> simp_all [exteriorOr,Bool.or_assoc] <;> tauto
  · intro yes
    let b : Assignment := fun v => if v = 0 then !(a 1 || a 2) else a v
    have same : ∀ v ∈ ports, b v = a v := by
      intro v hv
      have outside : v ≠ 0 := by
        intro z
        subst v
        simp [ports] at hv
      simp [b,outside]
    have clean : AffineSystem.Holds ([] : AffineRows.Equations) b := fun _ h => (List.not_mem_nil h).elim
    refine ⟨b,(locked_exact ..).mpr ⟨clean,same⟩,?_⟩
    rw [group_formula]
    simp [b,exteriorOr,Bool.or_assoc] at yes ⊢
    cases b1 : a 1 <;> cases b2 : a 2 <;> cases b3 : a 3 <;> cases b4 : a 4 <;> simp_all

/-- A representation of this projection as an ordinary CNF on the same
assignments requires a clause with at least four literal occurrences. -/
theorem exact_CNF_width_lower {f : CNF Nat}
    (exactness : ∀ a : Assignment, f.eval a = true ↔ Satisfiable (locked [] ports a,removed)) :
    ∃ c ∈ f, 4 ≤ c.length := by
  have zero : f.eval (fun _ => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bad := (exact_four_literal_projection _).mp ((exactness _).mp yes)
    simp [exteriorOr] at bad
  have fails : ∃ c ∈ f, c.eval (fun _ => false) = false := by
    by_contra no
    have yes : f.eval (fun _ => false) = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      Bool.eq_true_of_not_eq_false fun falseHere => no ⟨c,hc,falseHere⟩
    rw [yes] at zero
    contradiction
  obtain ⟨c,hc,cFalse⟩ := fails
  refine ⟨c,hc,?_⟩
  have contains : ports ⊆ c.map Prod.fst := by
    intro i hi
    let a : Assignment := fun v => v == i
    have yes : exteriorOr a = true := by
      simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    have model := (exactness a).mpr ((exact_four_literal_projection a).mpr yes)
    obtain ⟨l,hl,read⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
    have sign : l.2 = true := by
      apply Bool.eq_true_of_not_eq_false
      intro off
      have yes : c.eval (fun _ : Nat => false) = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,off.symm⟩
      rw [yes] at cFalse
      contradiction
    have ij : l.1 = i := beq_iff_eq.mp (read.trans sign)
    exact ij ▸ List.mem_map_of_mem hl
  have unique : ports.Nodup := by decide
  simpa only [ports,List.length_cons,List.length_nil,List.length_map] using unique.length_le_of_subset contains

private theorem compiled_exact (b : Bool) : Satisfiable (compiled b) ↔ Satisfiable (source b) := by
  cases answer : reduce 1 (source b) removed with
  | none => simp [compiled,answer]
  | some x => simpa [compiled,answer] using reduce_exact answer

theorem reduced_SAT_and_UNSAT :
    Satisfiable (compiled true) ∧ ¬ Satisfiable (compiled false) := by
  rw [compiled_exact true,compiled_exact false]
  constructor
  · let a : Assignment := fun v => ([0,4] : List Nat).contains v
    have model : (source true).2.eval a = true := by decide +kernel
    exact ⟨a,fun _ h => (List.not_mem_nil h).elim,model⟩
  · rintro ⟨a,_,yes⟩
    have all := (CNF.eval_eq_true_iff ..).mp yes
    have left : removed.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      all c (List.mem_append_left _ hc)
    have right : (retained false).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      all c (List.mem_append_right _ hc)
    have off (v : Nat) (hv : v ∈ ports) : a v = false := by
      have row : [(v,false)] ∈ retained false := by
        simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp right _ row
    rw [group_formula,off 1 (by decide),off 2 (by decide),off 3 (by decide),off 4 (by decide)] at left
    cases a 0 <;> simp_all

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.Replay

