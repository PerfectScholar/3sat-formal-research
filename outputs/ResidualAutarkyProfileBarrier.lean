import ResidualAutarkyProfileNative
import ResidualAutarkyPolarityLower
import ResidualUniformAutarkyTwist
import ResidualPureSweepPadding

/-! Repeated clauses can bias the votes without changing any signed clause. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib.Logic.PL AutarkyWidth

def negativeRow (r : Clause Nat) : Bool := r.all fun l => !l.2

def repeated (f : CNF Nat) : CNF Nat :=
  f ++ (List.replicate (f.length+1) (f.filter negativeRow)).flatten

theorem mem_repeated {f : CNF Nat} {r : Clause Nat} : r ∈ repeated f ↔ r ∈ f := by
  constructor
  · intro present
    rcases List.mem_append.mp present with old | added
    · exact old
    · obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp added
      have same := (List.mem_replicate.mp hg).2
      rw [same] at hr
      exact (List.mem_filter.mp hr).1
  · exact List.mem_append_left _

theorem repeated_eval (f : CNF Nat) (a : Nat → Bool) : (repeated f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,mem_repeated]

theorem repeated_sat (f : CNF Nat) : (repeated f).Satisfiable ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,repeated_eval]

private theorem vars_repeated (f : CNF Nat) : (repeated f).vars.toFinset = f.vars.toFinset := by
  ext v
  simp only [List.mem_toFinset,CNF.mem_vars,mem_repeated]

private theorem occurrence_append (f g : CNF Nat) (l : Literal Nat) :
    occurrences (f ++ g) l = occurrences f l + occurrences g l := by
  simp only [occurrences,List.filter_append,List.length_append]

private theorem count_replicate (n : Nat) (f : CNF Nat) (l : Literal Nat) :
    occurrences (List.replicate n f).flatten l = n * occurrences f l := by
  induction n with
  | zero => simp [occurrences]
  | succ n ih => simp only [List.replicate_succ,List.flatten_cons,occurrence_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem all_negative_vote {f : CNF Nat} (cover : UniformAutarky.MonochromaticOccurrences f)
    (v : Nat) (used : v ∈ f.vars) : prefers (repeated f) v = false := by
  let neg := f.filter negativeRow
  have trueBound : occurrences f (v,true) ≤ f.length := List.length_filter_le _ _
  have none : (neg.filter fun r => r.contains (v,true)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr hit
    have all := (List.mem_filter.mp hr).2
    have impossible := List.all_eq_true.mp all (v,true) (List.contains_iff_mem.mp hit)
    contradiction
  have zero : occurrences neg (v,true) = 0 := by simp only [occurrences,none,List.length_nil]
  obtain ⟨r,hr,marked,all⟩ := cover v used false
  have negative : negativeRow r = true := List.all_eq_true.mpr (fun l hl => by simp [all l hl])
  have atLeast : 1 ≤ occurrences neg (v,false) :=
    List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hr,negative⟩,List.contains_iff_mem.mpr marked⟩)
  have large : f.length+1 ≤ (f.length+1)*occurrences neg (v,false) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (f.length+1) atLeast
  unfold prefers repeated
  rw [occurrence_append,occurrence_append,count_replicate,count_replicate]
  change decide (occurrences f (v,false) + (f.length+1)*occurrences neg (v,false) <
    occurrences f (v,true) + (f.length+1)*occurrences neg (v,true)) = false
  rw [zero,Nat.mul_zero,Nat.add_zero]
  exact decide_eq_false (by omega)

theorem parity_monochromatic (n : Nat) (positive : 0 < n) (f : CNF Nat) :
    UniformAutarky.MonochromaticOccurrences (parityImage n f) := by
  intro v used b
  obtain ⟨p,q,rows,_⟩ := parity_tests n f v used b
  let i : Fin n := ⟨0,positive⟩
  refine ⟨_,rows i,List.mem_cons_self,?_⟩
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

def biasedImage (n : Nat) (f : CNF Nat) : CNF Nat := repeated (parityImage n f)

theorem biased_sat (n : Nat) (f : CNF Nat) : (biasedImage n f).Satisfiable ↔ f.Satisfiable :=
  (repeated_sat _).trans (parity_image_sat n f)

theorem biased_fixed (n : Nat) (large : 2 ≤ n) (f : CNF Nat) :
    prepare (biasedImage n f) = biasedImage n f := by
  let g := parityImage n f
  let h := repeated g
  have cover := parity_monochromatic n (by omega) f
  have each (o : Option Nat) : greatest h o = [] := by
    by_contra nonempty
    let a := (greatest h o).toFinset
    have inside : a ⊆ g.vars.toFinset := by
      rw [← vars_repeated g]
      exact greatest_within h o
    have valid : a.Nonempty := by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨v,List.mem_toFinset.mpr hv⟩
    have safe : Autarky g a (profile h o) := fun r hr => greatest_sound h o r (mem_repeated.mpr hr)
    have need := parity_sign_lower n (by omega) f inside valid safe true
    have one : (a.filter fun v => profile h o v = true).card ≤ 1 := by
      have sub : (a.filter fun v => profile h o v = true) ⊆ o.toList.toFinset := by
        intro v hv
        obtain ⟨hv,bit⟩ := Finset.mem_filter.mp hv
        have base := all_negative_vote cover v (List.mem_toFinset.mp (inside hv))
        change (if o == some v then !prefers h v else prefers h v) = true at bit
        rw [show prefers h v = false from base] at bit
        cases o <;> simp_all
      exact (Finset.card_le_card sub).trans (by cases o <;> simp)
    omega
  have empty : domains h = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    obtain ⟨o,_,hv⟩ := List.mem_flatMap.mp used
    simp [each o] at hv
  have unchanged : step h = h := by
    unfold step
    rw [empty]
    apply List.filter_eq_self.mpr
    intro r _
    simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
      List.toFinset_nil,Finset.notMem_empty,and_false,exists_false,not_false_eq_true]
  have cover' : UniformAutarky.MonochromaticOccurrences h := by
    intro v hv b
    have name : v ∈ g.vars := by
      have found := List.mem_toFinset.mpr hv
      rw [show h.vars.toFinset = g.vars.toFinset from vars_repeated g] at found
      exact List.mem_toFinset.mp found
    obtain ⟨r,hr,used,all⟩ := cover v name b
    exact ⟨r,mem_repeated.mpr hr,used,all⟩
  have stays : round h = h := by
    unfold round
    rw [unchanged]
    exact UniformAutarky.prepare_of_fixed
      (UniformAutarky.fixed_of_monochromatic cover' true) (UniformAutarky.fixed_of_monochromatic cover' false)
  have fixed (steps : Nat) : round^[steps] h = h := by
    induction steps with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply',ih,stays]
  exact fixed _

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopePadding DistinctSupports

theorem repeated_poly : ComputableInPolyTime repeated encCNF encCNF := by
  let encRow := BatchBinary.encRow
  let encLit := BatchBinary.encLit
  have sign : ComputableInPolyTime negativeRow encRow encBool :=
    allWithInput (list := fun r : Clause Nat => r) (test := fun _ (l : Literal Nat) => !l.2)
      id' (bool_not.comp (snd encRow encLit).snd')
  have neg : ComputableInPolyTime (fun f : CNF Nat => f.filter negativeRow) encCNF encCNF :=
    filterWithInput (test := fun _ r => negativeRow r) id' (sign.comp (snd encCNF encRow))
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length+1) encCNF encUnary := by fun_prop
  exact listAppend' id' ((flatten encRow).comp (replicate count neg))

private def budget (f : CNF Nat) : Nat := (BinaryLookahead.reduce f).length + 2

def image (f : CNF Nat) : CNF Nat := biasedImage (budget f) (BinaryLookahead.reduce f)

theorem image_poly : ComputableInPolyTime image encCNF encCNF := by
  have len : ComputableInPolyTime (fun f : CNF Nat => f.length+2) encCNF encUnary := by fun_prop
  exact repeated_poly.comp (parity_image_poly.comp
    ((len.comp BinaryLookahead.reduce_poly).prod BinaryLookahead.reduce_poly))

theorem image_sat (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT :=
  (biased_sat ..).trans (BinaryLookahead.reduce_sat f)

theorem image_fixed (f : CNF Nat) : prepare (image f) = image f :=
  biased_fixed _ (by unfold budget; omega) _

private theorem image_shape (f : CNF Nat) : DistinctThree (image f) := by
  have h := PolarityChange.shape_formula
    (autarkyPad_shape (2*budget f) (BinaryLookahead.reduce f) (BinaryLookahead.reduceShape f)) parityMask
  simpa only [image,biasedImage,DistinctThree,mem_repeated,parityImage] using h

private theorem phase_bad (f : CNF Nat) (v : Nat) (b : Bool)
    (live : (BinaryLookahead.pin (image f) v b).Satisfiable) :
    ¬BoundaryStates.MajorityClosed (fun x => (BinaryLookahead.pin (image f) v b).eval x = true) := by
  let g := parityImage (budget f) (BinaryLookahead.reduce f)
  have same (a : Nat → Bool) :
      (BinaryLookahead.pin (image f) v b).eval a = true ↔
        (BinaryLookahead.pin g v b).eval a = true := by
    rw [BinaryLookahead.pin_eval,BinaryLookahead.pin_eval,show (image f).eval a = g.eval a from repeated_eval g a]
  obtain ⟨a,yes⟩ := live
  have source := (PolarityChange.pin_eval ..).mp ((same a).mp yes)
  intro closed
  have gClosed : BoundaryStates.MajorityClosed (fun a => (BinaryLookahead.pin g v b).eval a = true) :=
    fun a b c ha hb hc => (same _).mp (closed a b c ((same _).mpr ha) ((same _).mpr hb) ((same _).mpr hc))
  exact PureSweep.padded_phase_nonclosed (2*budget f) ⟨_,source⟩
    (PolarityChange.pin_closed_to_original gClosed)

private theorem protected_rows (f : CNF Nat) (j : Nat) (part : j = 0 ∨ j = 3) :
    let cap := autarkyCap (2*budget f)
    let c : Clause Nat := [(renamed cap j,true),(renamed cap (j+1),true),(renamed cap (j+2),true)]
    PolarityChange.row parityMask c ∈ image f := by
  dsimp only
  let k := 2*budget f
  let src := BinaryLookahead.reduce f
  let cap := autarkyCap k
  let c : Clause Nat := [(renamed cap j,true),(renamed cap (j+1),true),(renamed cap (j+2),true)]
  have source : c ∈ src.relabel (renamed cap) := by
    rcases part with rfl | rfl
    · exact List.mem_map_of_mem (List.mem_cons_self : _ ∈ BinaryLookahead.protect _)
    · exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self : _ ∈ _ :: _))
  have kept : c ∈ (autarkyPad k src).filter
      (fun r => r.all fun l => decide (fenceSize cap ≤ l.1)) := by
    rwa [autarkyPad_filter_source]
  exact mem_repeated.mpr (List.mem_map_of_mem (List.mem_filter.mp kept).1)

private theorem no_common (f : CNF Nat) : CommonPivot.tryCommon (image f) = none := by
  have no : CommonPivot.find (image f) = none := by
    cases found : CommonPivot.find (image f) with
    | none => rfl
    | some l =>
      have hit := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound found)
      obtain ⟨a,ha,eqA⟩ := hit _ (protected_rows f 0 (Or.inl rfl))
      obtain ⟨b,hb,eqB⟩ := hit _ (protected_rows f 3 (Or.inr rfl))
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      simp only [PolarityChange.lit] at eqA eqB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [renamed] at eqA eqB <;> omega
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  rw [BinaryPairScan.start_ternary (image f) (fun r hr => ((image_shape f).1 r hr).1)]
  simp [no]

def RemainingSAT : Set (CNF Nat) := {f |
  prepare f = f ∧ CommonPivot.tryCommon f = none ∧ BinaryLookahead.tryLook f = none ∧
    BinaryPairScan.tryGroups f = none ∧ f ∈ ThreeSAT}

theorem image_mem_remaining (f : CNF Nat) : f ∈ ThreeSAT ↔ image f ∈ RemainingSAT := by
  let g := image f
  have width : ∀ r ∈ g, r.length ≤ 3 := fun r hr => ((image_shape f).1 r hr).1.le
  have ok : BinaryLookahead.widthTest g = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have size : 3 ≤ g.length := by
    have positive : 0 < (SupportBlindReduction.reduceThreeSAT f).length := by
      unfold SupportBlindReduction.reduceThreeSAT SupportBlindReduction.native
      split <;> simp [CNF.relabel,DistinctSupportPins.pins_length]
    have sourceSize : 3 ≤ (BinaryLookahead.reduce f).length := by
      simp only [BinaryLookahead.reduce,BinaryLookahead.protect,List.length_cons,CNF.relabel,List.length_map]
      omega
    let k := 2*budget f
    have bound := List.length_filter_le
      (fun r : Clause Nat => r.all fun l => decide (fenceSize (autarkyCap k) ≤ l.1))
      (autarkyPad k (BinaryLookahead.reduce f))
    rw [autarkyPad_filter_source] at bound
    simp only [k,CNF.relabel,List.length_map] at bound
    simp only [g,image,biasedImage,repeated,List.length_append,parityImage,PolarityChange.formula,List.length_map]
    omega
  constructor
  · intro yes
    have model : g.Satisfiable := (image_sat f).mpr yes
    have skip := BinaryLookahead.scan_of_nonclosed_phases model (phase_bad f)
    exact ⟨image_fixed f,no_common f,by
      change BinaryLookahead.tryLook g = none
      simp [BinaryLookahead.tryLook,ok,skip],
      BinaryPairScan.distinct_falls_through g (image_shape f) size,
      ⟨width,model⟩⟩
  · rintro ⟨_,_,_,_,_,model⟩
    exact (image_sat f).mp model

theorem remaining_npHard : NPHard encCNF RemainingSAT :=
  ThreeSAT_npHard.trans ⟨image,image_poly,image_mem_remaining⟩

def FallbackSAT : Set (CNF Nat) := {f | tryProfiles f = none ∧ f ∈ ThreeSAT}

theorem fallback_npHard : NPHard encCNF FallbackSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨image,image_poly,fun f => ?_⟩
  constructor
  · intro yes
    obtain ⟨fixed,common,look,groups,model⟩ := (image_mem_remaining f).mp yes
    have width : BinaryLookahead.widthTest (image f) = true :=
      List.all_eq_true.mpr fun r hr => decide_eq_true (model.1 r hr)
    exact ⟨tryProfiles_declines width fixed common look groups,model⟩
  · rintro ⟨_,_,sat⟩
    exact (image_sat f).mp sat

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.biased_sat
#print axioms CanonicalResidual.AutarkyProfile.biased_fixed
#print axioms CanonicalResidual.AutarkyProfile.remaining_npHard
#print axioms CanonicalResidual.AutarkyProfile.fallback_npHard
