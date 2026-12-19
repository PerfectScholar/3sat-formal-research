import ResidualHornPairEvidence
import ResidualPairEntailmentShape

/-! The contrary phases from the previous hard family have no units to start a refutation. -/
namespace CanonicalResidual.HornPair

open Cslib.Logic.PL DistinctSupports

private theorem filter_away {r : Clause Nat} {v : Nat} (absent : v ∉ support r) (b : Bool) :
    r.filter (· ≠ (v,b)) = r := by
  apply List.filter_eq_self.mpr
  intro l hl
  apply decide_eq_true
  intro same
  have name : l.1 = v := congrArg Prod.fst same
  exact absent (support_mem.mpr ⟨l,hl,name⟩)

private theorem filter_two {r : Clause Nat} (wide : (support r).card = 3) (v : Nat) (b : Bool) :
    2 ≤ (r.filter (· ≠ (v,b))).length := by
  have includes : (support r).erase v ⊆ support (r.filter (· ≠ (v,b))) := by
    intro w hw
    obtain ⟨ne,used⟩ := Finset.mem_erase.mp hw
    obtain ⟨l,hl,name⟩ := support_mem.mp used
    refine support_mem.mpr ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,name⟩
    apply decide_eq_true
    intro same
    exact ne (name.symm.trans (congrArg Prod.fst same))
  have le := (Finset.card_le_card includes).trans
    (List.toFinset_card_le ((r.filter (· ≠ (v,b))).map Prod.fst))
  simp only [List.length_map] at le
  have card := Finset.pred_card_le_card_erase (s := support r) (a := v)
  omega

theorem hard_phase_has_no_units {f : CNF Nat} (shape : DistinctThree f) (n : Nat) (bit : Bool) :
    ∀ r ∈ badPhase (PairEntailment.image n f) (0,1,false) bit, 2 ≤ r.length := by
  intro r hr
  have raw : r ∈ ((PairEntailment.image n f).restrict 0 bit).restrict 1 (!bit) := by
    simpa [badPhase,SignedPropagationSubstitution.signedValue] using hr
  obtain ⟨q,hq,one,rfl⟩ := CNF.mem_restrict.mp raw
  obtain ⟨p,hp,zero,rfl⟩ := CNF.mem_restrict.mp hq
  have scope := ((PairEntailment.image_distinct n shape).1 p hp).2
  have notTogether : ¬ (0 ∈ support p ∧ 1 ∈ support p) := by
    rintro ⟨has0,has1⟩
    obtain ⟨i,hi,rfl⟩ := PairEntailment.only_visible hp has0 has1
    cases bit
    · apply one
      exact List.mem_filter.mpr ⟨by simp [PairEntailment.visible],by decide⟩
    · exact zero (by simp [PairEntailment.visible])
  by_cases has0 : 0 ∈ support p
  · have no1 : 1 ∉ support p := fun has1 => notTogether ⟨has0,has1⟩
    have noLater : 1 ∉ support (p.filter (· ≠ (0,!bit))) :=
      fun h => no1 (support_mono (fun _ x => (List.mem_filter.mp x).1) h)
    rw [filter_away noLater]
    exact filter_two scope _ _
  · rw [filter_away has0]
    exact filter_two scope _ _

private theorem scan_zero_without_short {f : CNF Nat} (wide : ∀ r ∈ f, 2 ≤ r.length) :
    Probe.scan 0 f = false := by
  have none : f.findUnit? = none := by
    apply CNF.findUnit?_eq_none_iff.mpr
    intro r hr length
    have size := wide r hr
    omega
  have aux (k : Nat) : CNF.unitPropagateWithTrailAux k f = ([],f) := by
    cases k with
    | zero => rfl
    | succ k => simp [CNF.unitPropagateWithTrailAux,none]
  have fixed : f.unitPropagate = f := by
    simp [CNF.unitPropagate,CNF.unitPropagateWithTrail,aux]
  have absent : [] ∉ f := fun used => by have absurd := wide [] used; simp at absurd
  change Probe.emptyRow f.unitPropagate = false
  rw [fixed]
  cases seen : Probe.emptyRow f
  · rfl
  · exact (absent ((Probe.emptyRow_iff ..).mp seen)).elim

theorem hard_pair_missed {f : CNF Nat} (shape : DistinctThree f) (n : Nat) :
    detects (PairEntailment.image n f) (0,1,false) = false := by
  have missed (b : Bool) : Probe.scan 0 (badPhase (PairEntailment.image n f) (0,1,false) b) = false :=
    scan_zero_without_short (hard_phase_has_no_units shape n b)
  simp [detects,missed]

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.hard_pair_missed
