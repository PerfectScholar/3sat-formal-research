import ResidualIncidencePhaseIdentificationDirectedHardness

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 2500000

def Within (k : Nat) (rows : Rows) : Prop := ∀ r ∈ rows,∀ l ∈ r,l.1 ≤ k

def HasOutsideLiteral (k : Nat) (rows : Rows) : Prop := ∀ r ∈ rows,∃ l ∈ r,k < l.1

/-- A separately inspected clause whose literal is outside the query may always be met by updating that bit. -/
theorem single_row_test_ignores_exterior {k : Nat} {base out : Rows} {pins : Clause'}
    (width : ∀ r ∈ base,r.length ≤ 2)
    (finiteBase : Within k base) (finitePins : ∀ l ∈ pins,l.1 ≤ k) (free : HasOutsideLiteral k out) :
    Contextual.blocked (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base) out pins =
      Contextual.blocked (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base) [] pins := by
  apply Bool.eq_iff_iff.mpr
  rw [Contextual.blocked_exact width,Contextual.blocked_exact width]
  constructor
  · rintro (denied | ⟨row,used,denied⟩)
    · exact .inl denied
    · apply Or.inl
      rintro ⟨a,baseYes,pinYes⟩
      obtain ⟨l,hl,wide⟩ := free row used
      let changed := Function.update a l.1 l.2
      have unchanged (v : Nat) (small : v ≤ k) : changed v = a v :=
        Function.update_of_ne (show v ≠ l.1 by omega) l.2 a
      have baseSame : base.eval changed = base.eval a := by
        apply CNF.eval_congr
        intro v hv
        obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
        exact unchanged v (finiteBase r hr (v,s) hs)
      exact denied ⟨changed,baseSame.trans baseYes,fun p hp => (unchanged p.1 (finitePins p hp)).trans (pinYes p hp),
        (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [changed]⟩⟩
  · rintro (denied | ⟨_,empty,_⟩)
    · exact .inl denied
    · exact (List.not_mem_nil empty).elim

theorem covers_ignores_exterior {k : Nat} {base out keep₀ keep₁ : Rows}
    (width : ∀ r ∈ base,r.length ≤ 2) (finiteBase : Within k base)
    (finite₀ : Within k keep₀) (finite₁ : Within k keep₁) (free : HasOutsideLiteral k out) :
    Contextual.covers base out keep₀ keep₁ = Contextual.covers base [] keep₀ keep₁ := by
  let o := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base
  have same (r : Clause') (hr : r ∈ keep₀) (s : Clause') (hs : s ∈ keep₁) :
      Contextual.blocked o out (Contextual.denialPins r s) = Contextual.blocked o [] (Contextual.denialPins r s) := by
    apply single_row_test_ignores_exterior width finiteBase _ free
    intro l used
    obtain ⟨old,part,rfl⟩ := List.mem_map.mp used
    change old.1 ≤ k
    exact (List.mem_append.mp part).elim (finite₀ r hr old) (finite₁ s hs old)
  apply Bool.eq_iff_iff.mpr
  simp only [Contextual.covers,List.all_eq_true]
  exact ⟨fun h r hr s hs => (same r hr s hs).symm.trans (h r hr s hs),
    fun h r hr s hs => (same r hr s hs).trans (h r hr s hs)⟩

private theorem frame_bits {f : Rows} {r : Clause'} (used : r ∈ frame f) :
     r.length = 3 ∧ ∃ l ∈ r,3 < l.1 := by
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
  obtain ⟨q,_,one⟩ := List.mem_flatMap.mp ho
  simp only [PairEraseSemantic.pack,List.mem_cons,List.not_mem_nil,or_false] at one
  have h : 3 < (PairEraseSemantic.wire q.2).succ := by unfold PairEraseSemantic.wire; omega
  rcases one with rfl | rfl
  · exact ⟨rfl,⟨((PairEraseSemantic.wire q.2).succ,true),by simp [Clause.relabel],h⟩⟩
  · exact ⟨rfl,⟨((PairEraseSemantic.wire q.2).succ,false),by simp [Clause.relabel],h⟩⟩

def order (reverse : Bool) : Nat × Nat := if reverse then (1,0) else (0,1)

private def bankData (reverse : Bool) : Banks := banks incident (order reverse).1 (order reverse).2

private theorem fixed_context (f : Rows) (reverse : Bool) :
    Contextual.context (wrap f) (order reverse).1 (order reverse).2 = (frame f,([],bankData reverse)) := by
  have apart : binaryRows (frame f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have size := (frame_bits hr).1
    simp [size]
  have reorder : Partition.mentionsEither 1 0 = Partition.mentionsEither 0 1 := by
    funext r
    simp [Partition.mentionsEither,Bool.or_comm]
  have outside : Partition.sharedRows (wrap f) (order reverse).1 (order reverse).2 = frame f := by
    cases reverse
    · exact fixed_exterior f
    · simpa only [order,ite_true,Partition.sharedRows,reorder] using fixed_exterior f
  have inside : Partition.localRows (wrap f) (order reverse).1 (order reverse).2 = incident := by
    cases reverse
    · exact fixed_incidence f
    · simpa only [order,ite_true,Partition.localRows,reorder] using fixed_incidence f
  unfold Contextual.context bankData
  rw [outside,inside]
  dsimp only []
  rw [apart]

private theorem bank_properties (reverse p q : Bool) : (∀ r ∈ phase p q (bankData reverse),r.length ≤ 2) ∧
    Within 3 (phase p q (bankData reverse)) := by
  have check : (phase p q (bankData reverse)).all (fun r =>
    decide (r.length ≤ 2) && r.all (fun l => decide (l.1 ≤ 3))) = true := by
    cases reverse <;> cases p <;> cases q <;> decide +kernel
  refine ⟨fun r hr => of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r hr)).1,?_⟩
  intro r hr l hl
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r hr)).2 l hl)

private theorem bank_ignores (f : Rows) (reverse p q u v : Bool) {g : Rows} (fits : Within 3 g) :
    Contextual.covers (phase p q (bankData reverse)) (frame f) (phase u v (bankData reverse)) g =
      Contextual.covers (phase p q (bankData reverse)) [] (phase u v (bankData reverse)) g :=
  covers_ignores_exterior (bank_properties reverse p q).1 (bank_properties reverse p q).2
    (bank_properties reverse u v).2 fits (fun _ used => (frame_bits used).2)

theorem existing_checks_refuse (f : Rows) (reverse flip : Bool) :
    certifies (wrap f) ((order reverse).1,(order reverse).2,flip) = false ∧
      Contextual.certifies (wrap f) (order reverse).1 (order reverse).2 flip = false := by
  have emptyFits : Within 3 [[]] := by simp [Within]
  constructor
  · unfold certifies
    dsimp only []
    rw [fixed_context]
    simp only [allows,List.nil_append]
    rw [bank_ignores f reverse false (!flip) false flip emptyFits,
      bank_ignores f reverse true flip true (!flip) emptyFits]
    cases reverse <;> cases flip <;> decide +kernel
  · unfold Contextual.certifies
    rw [fixed_context]
    simp only [Contextual.accepts,List.nil_append]
    rw [bank_ignores f reverse false (!flip) false flip (bank_properties reverse true (!flip)).2,
      bank_ignores f reverse true flip false flip (bank_properties reverse true (!flip)).2]
    cases reverse <;> cases flip <;> decide +kernel

#print axioms single_row_test_ignores_exterior
#print axioms covers_ignores_exterior
#print axioms existing_checks_refuse

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness
