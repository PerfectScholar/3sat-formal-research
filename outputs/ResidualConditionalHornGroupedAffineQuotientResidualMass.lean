import ResidualConditionalHornGroupedAffineQuotientRecursionFactored

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass

open Cslib.Logic.PL Cslib.Complexity
open ParityReach (Edge)

set_option maxRecDepth 19500
set_option maxHeartbeats 4700000

def FreeAt (es : XORSAT.System) (v : Nat) : Prop :=
  ∀ w, w ≠ v → ∃ a b : Nat → Bool, es.Holds a ∧ es.Holds b ∧ a w = b w ∧ a v ≠ b v

theorem row_avoids_pins {f : Rows} {r ps : Row} (present : r ∈ f)
    (outside : ∀ l ∈ r,∀ p ∈ ps,p.1 ≠ l.1) : r ∈ f.restrictList ps := by
  induction ps generalizing f with
  | nil => exact present
  | cons p tail ih =>
    rw [CNF.restrictList_cons]
    apply ih ?_ (fun l hl q hq => outside l hl q (List.mem_cons_of_mem _ hq))
    have no : (p.1,p.2) ∉ r :=
      fun h => (outside (p.1,p.2) h p List.mem_cons_self) rfl
    have keeps : (r.filter fun l => decide (l ≠ (p.1,!p.2))) = r :=
      List.filter_eq_self.mpr (fun l used => decide_eq_true
        (fun eq => (outside l used p List.mem_cons_self) (congrArg Prod.fst eq).symm))
    exact CNF.mem_restrict.mpr ⟨r,present,no,keeps⟩

private theorem no_pin {es : XORSAT.System} {f : Rows} {v : Nat}
    (free : FreeAt es v) {p : Lit} (pinned : p ∈ ComponentCutAffineQuotient.pins (evidence es f).2) :
    p.1 ≠ v := by
  intro same
  obtain ⟨a,b,ha,hb,_,apart⟩ := free (v+1) (by omega)
  have av := derived_pins (f := f) ha p pinned
  have bv := derived_pins (f := f) hb p pinned
  rw [same] at av bv
  exact apart (av.trans bv.symm)

private theorem representative_fixed {es : XORSAT.System} {f restricted : Rows} {v : Nat}
    (free : FreeAt es v) (present : v ∈ restricted.vars) :
    HornPair.assignmentAt restricted (ComponentCutAffineQuotient.links (evidence es f).2) v = (v,false) := by
  let sub := HornPair.assignmentAt restricted (ComponentCutAffineQuotient.links (evidence es f).2)
  have stable (a : Nat → Bool) (model : es.Holds a) :
      SignedPropagationSubstitution.restore sub a v = a v :=
    HornPair.assignmentAt_forced present (derived_links (f := f) model)
  have name : (sub v).1 = v := by
    by_contra different
    obtain ⟨a,b,ha,hb,agree,apart⟩ := free (sub v).1 different
    have same : SignedPropagationSubstitution.restore sub a v =
        SignedPropagationSubstitution.restore sub b v := by
      unfold SignedPropagationSubstitution.restore
      rw [agree]
    exact apart ((stable a ha).symm.trans (same.trans (stable b hb)))
  obtain ⟨a,_,model,_,_,_⟩ := free (v+1) (by omega)
  have sign : (sub v).2 = false := by
    have eq := stable a model
    unfold SignedPropagationSubstitution.restore at eq
    rw [name] at eq
    cases bit : (sub v).2
    · rfl
    · cases av : a v <;> simp [SignedPropagationSubstitution.signedValue,bit,av] at eq
  exact Prod.ext name sign

attribute [local irreducible] evidence ComponentCutAffineQuotient.pins ComponentCutAffineQuotient.links in
theorem free_row_retained {es : XORSAT.System} {f : Rows} {r : Row}
    (present : r ∈ f) (distinct : r.Nodup) (nonTaut : SignedPropagationSubstitution.tautology r = false)
    (free : ∀ l ∈ r, FreeAt es l.1) : r ∈ rewrite f (evidence es f).2 := by
  let tags := (evidence es f).2
  let restricted := f.restrictList (ComponentCutAffineQuotient.pins tags)
  let links := ComponentCutAffineQuotient.links tags
  let sub := HornPair.assignmentAt restricted links
  have afterPins : r ∈ restricted := row_avoids_pins present
    (fun l used p hp => no_pin (free l used) hp)
  have unchanged : r.map (SignedPropagationSubstitution.rename sub) = r := by
    calc
      r.map (SignedPropagationSubstitution.rename sub) = r.map id := by
        apply List.map_congr_left
        intro l used
        have live : l.1 ∈ restricted.vars := CNF.mem_vars.mpr ⟨r,afterPins,l.2,used⟩
        have fixed : sub l.1 = (l.1,false) := representative_fixed (f := f) (free l used) live
        unfold SignedPropagationSubstitution.rename
        rw [fixed]
        cases l
        rfl
      _ = r := List.map_id _
  have inQuotient : r ∈ HornPair.quotientWith restricted links := by
    unfold HornPair.quotientWith SignedPropagationSubstitution.rewrite
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,afterPins,unchanged⟩,by simp [nonTaut]⟩
  change r ∈ (HornPair.clean (HornPair.quotientWith restricted links)).dedup
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r,inQuotient,List.dedup_eq_self.mpr distinct⟩)

attribute [local irreducible] work evidence rewrite in
theorem requests_of_wide_model {f : Rows} {h r : Row} {a : Nat → Bool}
    (chosen : h ∈ selected f) (noBase : TwoSAT.solve (frame f) = false)
    (model : f.eval a = true) (off : h.eval a = false)
    (survives : r ∈ rewritten f h) (wide : 2 < r.length) :
    rewritten f h ∈ requests f := by
  let input := branchRows f h
  let es := AffineCertificate.extract f
  let p := summary es input
  have localModel : input.eval a = true := (seeded_exact (f := f) (h := h)).mpr ⟨model,off⟩
  have affine : (work es input).Holds a := work_holds (f := input) (AffineCertificate.extract_holds model) localModel
  have live : p.1 = true := by
    dsimp only [p,summary]
    exact (evidence_live (work es input) input).mpr ⟨a,affine⟩
  have after : p.2.eval a = true := by
    dsimp only [p,summary]
    exact rewrite_sound (f := input) localModel affine
  have shortModel : (binary p.2).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun q hq => (CNF.eval_eq_true_iff ..).mp after q (List.mem_filter.mp hq).1)
  have short : TwoSAT.solve (binary p.2) = true := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨fun _ hq => of_decide_eq_true (List.mem_filter.mp hq).2,⟨a,shortModel⟩⟩
  have no : ¬ p.2.all (fun q => decide (q.length ≤ 2)) = true := by
    intro all
    exact (Nat.not_le_of_lt wide) (of_decide_eq_true (List.all_eq_true.mp all r survives))
  have undecided : inspectBoard p = none := by simp [inspectBoard,live,short,no]
  unfold requests
  change (rewritten f h) ∈ (if TwoSAT.solve (frame f) then [] else keys (classify (agenda f (selected f))))
  rw [noBase]
  apply key_iff.mpr
  refine ⟨(h,inspectBoard p,p.2),?_,undecided,rfl⟩
  exact List.mem_map.mpr ⟨(h,full f (layouts f) h),List.mem_map_of_mem chosen,rfl⟩

#print axioms free_row_retained
#print axioms requests_of_wide_model

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass
