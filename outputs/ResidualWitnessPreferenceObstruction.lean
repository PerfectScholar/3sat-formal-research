import ResidualImplicationWitnessRepair

/-! Untested source neighborhoods preserve the old completion's free-variable choices. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (assume assume_width pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open DistinctSupports (support support_mem)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 880000
set_option maxRecDepth 4500
attribute [local irreducible] TwoSAT.solve TwoSAT.assignment build ProjectedPins.Shared.check

theorem lost_clause_requires_extra_change {p : CNF Nat} (thin : Thin p) {l : Literal Nat}
    {a b : Nat → Bool} (fits : Pinned p l b) {r : Clause Nat}
    (lost : r.eval (revise (build p) l a) = false) (saved : r.eval b = true) :
    ∃ t ∈ r, revise (build p) l a t.1 = a t.1 ∧ b t.1 ≠ a t.1 := by
  obtain ⟨t,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp saved
  have differs : revise (build p) l a t.1 ≠ b t.1 := by
    intro agrees
    have recovered := (Clause.eval_eq_true_iff ..).mpr ⟨t,used,agrees.trans bit⟩
    exact Bool.false_ne_true (lost.symm.trans recovered)
  have unchanged : revise (build p) l a t.1 = a t.1 := by
    by_contra changed
    exact differs (needs_change thin a changed fits)
  exact ⟨t,used,unchanged,fun same => differs (unchanged.trans same.symm)⟩

private theorem pin_names {c : Clause Nat} {v : Nat} (used : v ∈ (AffineCertificate.assumptions c).vars) :
    v ∈ support c := by
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  exact support_mem.mpr ⟨l,hl,(congrArg Prod.fst (List.mem_singleton.mp hit)).symm⟩

private theorem trim_disjoint {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool, g.eval a = true)
    {c s : Clause Nat} (used : s ∈ f) (quiet : Disjoint (support s) (support c))
    {a : Nat → Bool} (model : (assume g c).eval a = true) :
    trim (build (assume g c)) s = s := by
  have unique : (s.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    change (support s).card = (s.map Prod.fst).length
    rw [List.length_map,(linear.1 s used).1]
    exact (linear.1 s used).2
  unfold trim
  rw [List.filter_eq_self.mpr ?_,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst unique)]
  intro l onS
  let b := Function.update a l.1 l.2
  have pinSame : (AffineCertificate.assumptions c).eval b = (AffineCertificate.assumptions c).eval a :=
    CNF.eval_congr fun v hit => by
      have off : v ≠ l.1 := by
        intro eq
        exact Finset.disjoint_left.mp quiet (support_mem.mpr ⟨l,onS,eq.symm⟩) (pin_names hit)
      exact Function.update_of_ne off ..
  have bStill : (assume g c).eval b = true := by
    rw [assume,CNF.eval_append,pinSame,taut b]
    simpa only [assume,CNF.eval_append,taut a,Bool.and_true] using model
  exact (pins_exact (assume_width thin c) [l]).mpr ⟨b,bStill,by simp [b]⟩

theorem clean_avoids_neighborhood {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool,g.eval a = true)
    {c r : Clause Nat} (used : r ∈ f) (away : SingleScan.OffScan f c r)
    {a : Nat → Bool} (model : (prepared f g c).eval a = true) :
    ∀ v ∈ support r, v ∉ (Witness.clean (prepared f g c)).vars := by
  intro v inR mentioned
  obtain ⟨d,hd,b,hit⟩ := CNF.mem_vars.mp mentioned
  obtain ⟨raw,notTaut⟩ := List.mem_filter.mp hd
  rcases List.mem_append.mp raw with original | retainedRow
  · rcases List.mem_append.mp original with pins | old
    · have inC : v ∈ support c := pin_names (CNF.mem_vars.mpr ⟨d,pins,b,hit⟩)
      obtain ⟨l,hl,rfl⟩ := support_mem.mp inR
      exact Finset.disjoint_left.mp (away r used l hl inR) inR inC
    · have all := (SilentPivot.tautology_iff_eval d).mpr
        (fun w => (CNF.eval_eq_true_iff ..).mp (taut w) d old)
      simp [all] at notTaut
  · obtain ⟨fromMap,short⟩ := List.mem_filter.mp retainedRow
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fromMap
    have sourceHit := (trim_member.mp hit).1
    have quiet := away s hs (v,b) sourceHit inR
    have base : (assume g c).eval a = true := (Bool.and_eq_true_iff.mp
      (by simpa only [prepared,CNF.eval_append] using model :
        ((assume g c).eval a && (retained (build (assume g c)) f).eval a) = true)).1
    have width := of_decide_eq_true short
    rw [trim_disjoint linear thin taut hs quiet base,(linear.1 s hs).1] at width
    omega

theorem old_probe_declines {f g : CNF Nat} (linear : HornPair.LinearThree f)
    (thin : Thin g) (taut : ∀ a : Nat → Bool,g.eval a = true)
    {c r : Clause Nat} (used : r ∈ f) (away : SingleScan.OffScan f c r)
    (missed : r.eval (prefer f) = false) : Witness.probe f g c = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  let p := prepared f g c
  let q := Witness.clean p
  have pass : TwoSAT.solve q && f.eval (completion f q) = true := yes
  obtain ⟨solved,on⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff q).mp solved).2
  have original := (clean_eval p a).symm.trans model
  have agrees : r.eval (completion f q) = r.eval (prefer f) := Clause.eval_congr fun l hl => by
    have absent := clean_avoids_neighborhood linear thin taut used away original l.1
      (support_mem.mpr ⟨l,hl,rfl⟩)
    have notRead : q.distinctVars.contains l.1 = false :=
      Bool.eq_false_of_not_eq_true fun read => absent (CNF.mem_distinctVars.mp (List.contains_iff_mem.mp read))
    simp only [completion,notRead,Bool.false_eq_true,ite_false]
  have found := (CNF.eval_eq_true_iff ..).mp on r used
  rw [agrees,missed] at found
  contradiction

theorem old_run_declines {f : CNF Nat} (linear : HornPair.LinearThree f)
    (escape : ∀ c ∈ pool f, ∃ r ∈ f, SingleScan.OffScan f c r ∧ r.eval (prefer f) = false) :
    Witness.run f = none := by
  have cheap : Witness.probe f [] [] = false := by
    have ready : [] ∈ pool f := (BinaryCoreSummary.catalog_spec _ _).mpr (by simp)
    obtain ⟨r,used,away,missed⟩ := escape [] ready
    exact old_probe_declines linear (by simp [Thin]) (fun _ => rfl) used away missed
  have taut (a : Nat → Bool) : (close f).eval a = true := by
    rw [SingleScan.close_eq linear,SingleScan.tautFrame_eval]
  have works : TwoSAT.solve (close f) = true := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨rounds_width f _,⟨fun _ => false,taut _⟩⟩
  have no : (pool f).any (Witness.probe f (close f)) = false := by
    apply List.any_eq_false.mpr
    intro c ready
    obtain ⟨r,used,away,missed⟩ := escape c ready
    exact Bool.eq_false_iff.mp (old_probe_declines linear (rounds_width f _) taut used away missed)
  simp only [Witness.run,cheap,Bool.false_eq_true,ite_false,Witness.finish,works,Bool.not_true,no]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair
