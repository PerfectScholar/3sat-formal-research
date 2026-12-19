import ResidualScopeMomentCofactorProfile
import ResidualScopeMomentCofactorHull
import ResidualScopeMomentConnectedRecovery

/-! A maximal monomial survives arbitrary values outside its variables. -/
namespace CanonicalResidual.PinSummary.MomentCofactor

open scoped BigOperators
open Cslib.Logic.PL

variable {I : Type}

def specialize [DecidableEq I] (p : Polynomial I) (outside : Finset I) : Polynomial I :=
  fun t => ∑ u ∈ outside.powerset, p (t ∪ u)

theorem eval_specialize [DecidableEq I] (p : Polynomial I) {outside t : Finset I}
    (apart : Disjoint t outside) : eval (specialize p outside) t = eval p (t ∪ outside) := by
  unfold eval specialize
  rw [← Finset.sum_product' t.powerset outside.powerset (fun l r => p (l ∪ r))]
  refine Finset.sum_bij' (fun z _ => z.1 ∪ z.2) (fun u _ => (u ∩ t,u ∩ outside)) ?_ ?_ ?_ ?_ ?_
  · intro z used
    obtain ⟨l,r⟩ := Finset.mem_product.mp used
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp l) (Finset.mem_powerset.mp r))
  · intro u _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨l,r⟩ used
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp used
    have lt := Finset.mem_powerset.mp hl
    have ro := Finset.mem_powerset.mp hr
    apply Prod.ext
    · ext i
      have no : i ∈ r → i ∉ t :=
        fun inR inT => Finset.disjoint_left.mp apart inT (ro inR)
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun ⟨h,ht⟩ => h.elim id (fun rr => (no rr ht).elim),fun h => ⟨Or.inl h,lt h⟩⟩
    · ext i
      have no : i ∈ l → i ∉ outside :=
        fun inL inO => Finset.disjoint_left.mp apart (lt inL) inO
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun ⟨h,ho⟩ => h.elim (fun ll => (no ll ho).elim) id,fun h => ⟨Or.inr h,ro h⟩⟩
  · intro u used
    have sub := Finset.mem_powerset.mp used
    ext i
    simp only [Finset.mem_union,Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left,fun hi =>
      (Finset.mem_union.mp (sub hi)).elim (fun ht => Or.inl ⟨hi,ht⟩) (fun ho => Or.inr ⟨hi,ho⟩)⟩
  · intros
    rfl

private theorem local_coefficient_zero [DecidableEq I] (q : Polynomial I) (s : Finset I)
    (zeros : ∀ t ⊆ s, eval q t = 0) : q s = 0 := by
  let restricted : Polynomial I := fun t => if t ⊆ s then q t else 0
  have same (t : Finset I) : (t ∩ s).powerset = t.powerset.filter (fun u => u ⊆ s) := by
    ext i
    simp [Finset.mem_powerset,Finset.subset_inter_iff]
  have all (t : Finset I) : eval restricted t = 0 := by
    calc
      _ = eval q (t ∩ s) := by unfold eval restricted; rw [same,Finset.sum_filter]
      _ = 0 := zeros _ Finset.inter_subset_right
  have zero : restricted = 0 := eval_injective (funext fun t => by
    change eval restricted t = eval (0 : Polynomial I) t
    rw [all]
    simp [eval])
  have atS := congrFun zero s
  simpa [restricted] using atS

theorem leading_fibre [DecidableEq I] (p : Polynomial I) {s outside : Finset I}
    (nonzero : p s ≠ 0) (leading : ∀ u, s ⊂ u → p u = 0) (apart : Disjoint s outside) :
    ∃ t ⊆ s, eval p (t ∪ outside) ≠ 0 := by
  have same : specialize p outside s = p s := by
    unfold specialize
    rw [show p s = p (s ∪ ∅) by simp]
    apply Finset.sum_eq_single ∅
    · intro u used nonempty
      apply leading
      obtain ⟨i,member⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
      refine Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr
        ⟨i,Finset.mem_union_right _ member,?_⟩
      exact fun inS => Finset.disjoint_left.mp apart inS (Finset.mem_powerset.mp used member)
    · intro missing
      exact (missing (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
  by_contra! zeros
  apply nonzero
  rw [← same]
  apply local_coefficient_zero
  intro t inside
  rw [eval_specialize p (apart.mono_left inside)]
  exact zeros t inside

theorem certificate_has_supported_fibres [DecidableEq I] [Fintype I]
    {d : Nat} {bad : Set (Finset I)} (cert : HasCertificate d bad) :
    ∃ s : Finset I, s.card ≤ d ∧ ∀ r ⊆ sᶜ, ∃ t ⊆ s, t ∪ r ∉ bad := by
  classical
  obtain ⟨p,degree,vanishes,row,hit⟩ := cert
  let active := (Finset.univ : Finset (Finset I)).filter (fun u => p u ≠ 0)
  have someTerm : active.Nonempty := by
    by_contra empty
    apply hit
    unfold eval
    apply Finset.sum_eq_zero
    intro u _
    by_contra h
    exact empty ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨s,used,maximal⟩ := Finset.exists_max_image active Finset.card someTerm
  have nonzero := (Finset.mem_filter.mp used).2
  have leading (u : Finset I) (large : s ⊂ u) : p u = 0 := by
    by_contra h
    exact Nat.not_le_of_lt (Finset.card_lt_card large) (maximal u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨s,Nat.le_of_not_gt (fun hi => nonzero (degree s hi)),fun r restricted => ?_⟩
  have apart : Disjoint s r :=
    Finset.disjoint_left.mpr (fun _ hS hR => (Finset.mem_compl.mp (restricted hR)) hS)
  obtain ⟨t,within,one⟩ := leading_fibre p nonzero leading apart
  exact ⟨t,within,fun badHere => one (vanishes _ badHere)⟩

theorem fibre_count [DecidableEq I] (s r : Finset I) (apart : Disjoint s r) :
    (s.powerset.image (fun t => t ∪ r)).card = 2^s.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_image_of_injOn
  have project (t : Finset I) (within : t ⊆ s) : (t ∪ r) ∩ s = t := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨h,hs⟩ => h.elim id (fun hr => (Finset.disjoint_left.mp apart hs hr).elim),
      fun h => ⟨Or.inl h,within h⟩⟩
  intro t ht u hu eq
  have viewed := congrArg (fun a : Finset I => a ∩ s) eq
  rwa [project t (Finset.mem_powerset.mp ht),project u (Finset.mem_powerset.mp hu)] at viewed

noncomputable def modelSupports [DecidableEq I] [Fintype I] (bad : Set (Finset I)) : Finset (Finset I) :=
  open Classical in Finset.univ.filter (· ∉ bad)

theorem certificate_model_count [DecidableEq I] [Fintype I]
    {d : Nat} {bad : Set (Finset I)} (cert : HasCertificate d bad) :
    2 ^ (Fintype.card I - d) ≤ (modelSupports bad).card := by
  classical
  obtain ⟨s,small,fibre⟩ := certificate_has_supported_fibres cert
  let R := (sᶜ).powerset
  have offered (r : R) := fibre r.val (Finset.mem_powerset.mp r.property)
  choose t within yes using offered
  let model (r : R) : ↑(modelSupports bad) := ⟨t r ∪ r.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes r⟩⟩
  have outside (r : R) : (t r ∪ r.val) \ s = r.val := by
    ext i
    have notInside (h : i ∈ r.val) : i ∉ s :=
      Finset.mem_compl.mp (Finset.mem_powerset.mp r.property h)
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun ⟨h,miss⟩ => h.elim (fun ht => (miss (within r ht)).elim) id,
      fun h => ⟨Or.inr h,notInside h⟩⟩
  have injective : Function.Injective model := by
    intro a b eq
    apply Subtype.ext
    have view := congrArg (fun r : ↑(modelSupports bad) => r.val \ s) eq
    change (t a ∪ a.val) \ s = (t b ∪ b.val) \ s at view
    rwa [outside,outside] at view
  have count := Fintype.card_le_of_injective model injective
  rw [Fintype.card_coe,Fintype.card_coe] at count
  change (sᶜ).powerset.card ≤ (modelSupports bad).card at count
  rw [Finset.card_powerset,Finset.card_compl] at count
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left small _)).trans count

open MomentBall (frame readName rank decode readName_rank readName_injective readName_mem decode_rank
  finiteFalsifiers degreeHull)
open Partial (supportRow)

theorem proper_hull_supported_fibres (f : CNF Nat) (d : Nat) (proper : degreeHull d f ≠ ⊤) :
    ∃ s : Finset (Fin (frame f).length), s.card ≤ d ∧ ∀ center : Row (frame f).length,
      ∃ result : Row (frame f).length, f.eval (decode f result) = true ∧
        ∀ i ∉ s, result i = center i := by
  have cert := (certificate_iff_proper_hull (finiteFalsifiers f)).mpr proper
  obtain ⟨s,small,strong⟩ := certificate_has_supported_fibres cert
  refine ⟨s,small,fun center => ?_⟩
  let r := trueSupport center \ s
  have outside : r ⊆ sᶜ := fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2
  obtain ⟨t,within,yes⟩ := strong r outside
  refine ⟨supportRow (t ∪ r),Bool.eq_true_of_not_eq_false yes,fun i off => ?_⟩
  have missing : i ∉ t := fun h => off (within h)
  cases h : center i <;> simp [supportRow,r,trueSupport,off,missing,h]

theorem modelSupports_count (f : CNF Nat) : f.modelCount =
    (modelSupports (supportRow ⁻¹' finiteFalsifiers f)).card := by
  classical
  let project (a : Nat → Bool) := trueSupport (fun i => a (readName f i))
  change f.modelCount = (Finset.univ.filter (fun s : Finset (Fin (frame f).length) =>
    s ∉ supportRow ⁻¹' finiteFalsifiers f)).card
  apply CNF.modelCount_eq_card_filter project
  · intro a b _ _
    constructor
    · intro eq v used
      have marked := CNF.mem_distinctVars.mpr used
      have match_ := congrFun (congrArg supportRow eq) (rank f marked)
      change supportRow (trueSupport _) _ = supportRow (trueSupport _) _ at match_
      simpa only [supportRow_trueSupport,readName_rank] using match_
    · intro eq
      apply congrArg trueSupport
      funext i
      exact eq _ (CNF.mem_distinctVars.mp (readName_mem f i))
  · intro s
    have evaluates (a : Nat → Bool) : f.eval (decode f (fun i => a (readName f i))) = f.eval a := by
      apply CNF.eval_congr
      intro v used
      have marked := CNF.mem_distinctVars.mpr used
      rw [decode_rank f _ marked]
      exact congrArg a (readName_rank f marked)
    constructor
    · intro survives
      refine ⟨decode f (supportRow s),Bool.eq_true_of_not_eq_false survives,?_⟩
      have same : (fun i => decode f (supportRow s) (readName f i)) = supportRow s := by
        funext i
        rw [decode_rank f _ (readName_mem f i)]
        have key := readName_injective f (readName_rank f (readName_mem f i))
        rw [key]
      exact (congrArg trueSupport same).trans (trueSupport_supportRow s)
    · rintro ⟨a,yes,rfl⟩
      change ¬ f.eval (decode f (supportRow (trueSupport _))) = false
      rw [supportRow_trueSupport,evaluates,yes]
      decide

theorem proper_hull_model_count (f : CNF Nat) (d : Nat) (proper : degreeHull d f ≠ ⊤) :
    2 ^ (f.numVars - d) ≤ f.modelCount := by
  have cert := (certificate_iff_proper_hull (finiteFalsifiers f)).mpr proper
  have enough := certificate_model_count cert
  have size : 2 ^ ((frame f).length - d) = 2 ^ (f.numVars - d) :=
    congrArg (fun n => 2 ^ (n-d)) (CNF.length_distinctVars f)
  rw [Fintype.card_fin,size,← modelSupports_count] at enough
  exact enough

theorem full_hull_of_few_models (f : CNF Nat) (d : Nat)
    (few : f.modelCount < 2 ^ (f.numVars - d)) : degreeHull d f = ⊤ := by
  by_contra proper
  exact (Nat.not_le_of_gt few) (proper_hull_model_count f d proper)

theorem unique_model_full_degree (f : CNF Nat) (unique : f.modelCount = 1) :
    (∀ d < f.numVars, degreeHull d f = ⊤) ∧ degreeHull f.numVars f ≠ ⊤ := by
  constructor
  · intro d low
    apply full_hull_of_few_models
    rw [unique]
    exact Nat.one_lt_pow (by omega) (by decide)
  · exact MomentBall.Connected.proper_at_full_degree f
      (CNF.modelCount_pos_iff.mp (unique.symm ▸ Nat.zero_lt_one))

end CanonicalResidual.PinSummary.MomentCofactor
