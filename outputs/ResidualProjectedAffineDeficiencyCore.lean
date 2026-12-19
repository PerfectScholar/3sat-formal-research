import ResidualProjectedAffineDeficiency
import ResidualProjectedAffineHallConsequence

namespace CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency

open Cslib.Logic.PL Finset

set_option maxHeartbeats 3900000

def locked (f : CNF Nat) (v : Nat) : Bool := !test ((f,some v),leastPadding (f,none))

def keep (f : CNF Nat) (c : Clause Nat) : Bool := (names c).all (locked f)

def core (f : CNF Nat) : CNF Nat := f.filter (keep f)

def indices (f : CNF Nat) : Finset (Index f) := Finset.univ.filter (fun i => keep f f[i.val] = true)

theorem locked_iff_saturates (f : CNF Nat) (v : Nat) :
    locked f v = true ↔ ∃ s, Saturates f s ∧ v ∈ neighbors f s := by
  have available := (test_hall f none (deficiency f none)).mp
    ((test_iff_deficiency f none _).mpr (Nat.le_refl _))
  have base (s : Finset (Index f)) : s.card ≤ (neighbors f s).card + deficiency f none := by
    simpa only [allowed_plain] using available s
  have eq : locked f v = true ↔ ¬ test ((f,some v),deficiency f none) = true := by
    simp [locked,leastPadding_eq]
  rw [eq,test_hall]
  push Not
  refine exists_congr (fun s => ?_)
  rw [allowed_omit]
  have enough := base s
  by_cases live : v ∈ neighbors f s
  · have count := card_erase_add_one live
    simp only [Saturates,live,and_true]
    omega
  · simp [Saturates,live,not_lt.mpr enough]

theorem subset_indices_of_saturates {f : CNF Nat} {s : Finset (Index f)} (full : Saturates f s) :
    s ⊆ indices f := by
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.all_eq_true.mpr (fun v hv => ?_)⟩
  exact (locked_iff_saturates f v).mpr ⟨s,full,Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hv⟩⟩

private theorem allowed_saturates {f : CNF Nat} {s : Finset (Index f)} (full : Saturates f s)
    {blocked : Option Nat} (external : ∀ v, locked f v = true → some v ≠ blocked) :
    allowed f blocked s = neighbors f s := by
  ext v
  simp only [allowed,Finset.mem_filter,and_iff_left_iff_imp]
  exact fun hv => external v ((locked_iff_saturates f v).mpr ⟨s,full,hv⟩)

private theorem saturation_image {f : CNF Nat} {blocked : Option Nat}
    (external : ∀ v, locked f v = true → some v ≠ blocked)
    {pick : Index f → Color} (inj : Function.Injective pick)
    (well : ∀ i, pick i ∈ offers f blocked (deficiency f none) i)
    {s : Finset (Index f)} (full : Saturates f s) :
    s.image pick = paletteOn f blocked (deficiency f none) s := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,out,eq⟩ | ⟨j,hj,eq⟩ := mem_offers.mp (well i)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hv⟩,out⟩,eq⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr hj,eq⟩))
  · rw [palette_card,Finset.card_image_of_injective _ inj,allowed_saturates full external]
    exact Nat.le_of_eq full

private theorem outside_real {f : CNF Nat} {blocked : Option Nat}
    (external : ∀ v, locked f v = true → some v ≠ blocked)
    {pick : Index f → Color} (inj : Function.Injective pick)
    (well : ∀ i, pick i ∈ offers f blocked (deficiency f none) i)
    {i : Index f} (out : keep f f[i.val] = false) :
    ∃ v ∈ names f[i.val], locked f v = false ∧ some v ≠ blocked ∧ pick i = real v := by
  have noImage {s : Finset (Index f)} (full : Saturates f s)
      (hit : pick i ∈ paletteOn f blocked (deficiency f none) s) : False := by
    rw [← saturation_image external inj well full] at hit
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hit
    have kept := (Finset.mem_filter.mp (subset_indices_of_saturates full (inj eq ▸ hj))).2
    rw [out] at kept
    contradiction
  obtain ⟨v,hv,apart,eq⟩ | ⟨j,hj,eq⟩ := mem_offers.mp (well i)
  · refine ⟨v,hv,Bool.eq_false_iff.mpr (fun fixed => ?_),apart,eq.symm⟩
    obtain ⟨s,full,live⟩ := (locked_iff_saturates f v).mp fixed
    have inside : v ∈ allowed f blocked s := Finset.mem_filter.mpr ⟨live,apart⟩
    exact noImage full (Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨v,inside,eq⟩)))
  · obtain ⟨s,full⟩ := exists_saturates f
    exact (noImage full (Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr hj,eq⟩)))).elim

theorem greatest_saturates (f : CNF Nat) : Saturates f (indices f) ∧ ∀ s, Saturates f s → s ⊆ indices f := by
  refine ⟨?_,fun _ => subset_indices_of_saturates⟩
  have good := (test_iff_deficiency f none (deficiency f none)).mpr (Nat.le_refl _)
  have lower := (test_hall f none _).mp good (indices f)
  obtain ⟨pick,inj,well⟩ := (test_exact ..).mp good
  have external (v : Nat) (_ : locked f v = true) : some v ≠ (none : Option Nat) := by simp
  have enough : paletteOn f none (deficiency f none) (indices f) ⊆ (indices f).image pick := by
    intro a ha
    have belongs {s : Finset (Index f)} (full : Saturates f s)
        (ha' : a ∈ paletteOn f none (deficiency f none) s) : a ∈ (indices f).image pick := by
      rw [← saturation_image external inj well full] at ha'
      obtain ⟨j,hj,equal⟩ := Finset.mem_image.mp ha'
      exact Finset.mem_image.mpr ⟨j,subset_indices_of_saturates full hj,equal⟩
    obtain hv | hd := Finset.mem_union.mp ha
    · obtain ⟨v,allowedHere,rfl⟩ := Finset.mem_map.mp hv
      have live : v ∈ neighbors f (indices f) := (Finset.mem_filter.mp allowedHere).1
      obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp live
      have fixed := List.all_eq_true.mp (Finset.mem_filter.mp hi).2 v (List.mem_toFinset.mp hv)
      obtain ⟨s,full,inside⟩ := (locked_iff_saturates f v).mp fixed
      exact belongs full (Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
        ⟨v,Finset.mem_filter.mpr ⟨inside,external v fixed⟩,rfl⟩)))
    · obtain ⟨s,full⟩ := exists_saturates f
      exact belongs full (Finset.mem_union.mpr (Or.inr hd))
  have upper := Finset.card_le_card enough
  rw [palette_card,allowed_plain,Finset.card_image_of_injective _ inj] at upper
  rw [allowed_plain] at lower
  exact Nat.le_antisymm upper lower

private theorem repair {f : CNF Nat} {blocked : Option Nat}
    (external : ∀ v, locked f v = true → some v ≠ blocked)
    (works : PaddedMatching f blocked (deficiency f none)) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ v, locked f v = true ∨ some v = blocked → b v = a v) ∧
      ∀ c ∈ f, keep f c = false → ∃ l ∈ c, some l.1 ≠ blocked ∧ b l.1 = l.2 := by
  classical
  obtain ⟨pick,inj,well⟩ := works
  have literal (i : Index f) (out : keep f f[i.val] = false) :
      ∃ l ∈ f[i.val], locked f l.1 = false ∧ some l.1 ≠ blocked ∧ pick i = real l.1 := by
    obtain ⟨v,hv,fixed,apart,eq⟩ := outside_real external inj well out
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact ⟨l,hl,fixed,apart,eq⟩
  let takes (v : Nat) := ∃ i, keep f f[i.val] = false ∧ pick i = real v
  let b (v : Nat) := if h : takes v then ((literal h.choose h.choose_spec.1).choose).2 else a v
  have same (v : Nat) (fixed : locked f v = true ∨ some v = blocked) : b v = a v := by
    have no : ¬ takes v := by
      rintro ⟨i,out,eq⟩
      obtain ⟨l,_,free,apart,hit⟩ := literal i out
      have sameName := real.injective (eq.symm.trans hit)
      rw [sameName] at fixed
      rcases fixed with lockedName | blockedName
      · rw [free] at lockedName
        contradiction
      · exact apart blockedName
    simp [b,no]
  refine ⟨b,same,?_⟩
  intro c hc out
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
  let i : Index f := ⟨k,hk⟩
  let l := (literal i out).choose
  obtain ⟨used,_,apart,eq⟩ := (literal i out).choose_spec
  have takesHere : takes l.1 := ⟨i,out,eq⟩
  have sameRow : takesHere.choose = i := inj (takesHere.choose_spec.2.trans eq.symm)
  exact ⟨l,used,apart,by simp only [b,dite_eq_left takesHere,sameRow,l]⟩

private theorem retained_eval {f : CNF Nat} {a b : Nat → Bool} {c : Clause Nat}
    (retained : keep f c = true) (same : ∀ v, locked f v = true → b v = a v) : c.eval b = true ↔ c.eval a = true :=
  eval_eq_of_names (fun v hv => same v (List.all_eq_true.mp retained v hv))

theorem core_projection_exact (f : CNF Nat) (a : Nat → Bool) :
    (core f).eval a = true ↔ ∃ b, f.eval b = true ∧ ∀ v, locked f v = true → b v = a v := by
  constructor
  · intro holds
    have works := (test_exact f none _).mp ((test_iff_deficiency f none _).mpr (Nat.le_refl _))
    obtain ⟨b,same,repaired⟩ := repair (by simp) works a
    have agrees (v : Nat) (hv : locked f v = true) := same v (Or.inl hv)
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun c hc => ?_),agrees⟩
    cases kept : keep f c with
    | false =>
      obtain ⟨l,hl,_,value⟩ := repaired c hc kept
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,value⟩
    | true =>
      exact (retained_eval kept agrees).mpr ((CNF.eval_eq_true_iff ..).mp holds c (List.mem_filter.mpr ⟨hc,kept⟩))
  · rintro ⟨b,model,agrees⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨here,kept⟩ := List.mem_filter.mp hc
    exact (retained_eval kept agrees).mp ((CNF.eval_eq_true_iff ..).mp model c here)

theorem core_sat (f : CNF Nat) : (core f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (core_projection_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(core_projection_exact f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem core_eq_tight {f : CNF Nat} (matched : Matching f none) : core f = AffineHallCore.core f := by
  have zero : deficiency f none = 0 := by
    have nice := (hall_plain f).mp matched
    have testZero := (test_hall f none 0).mpr (by simpa [allowed_plain] using nice)
    exact Nat.eq_zero_of_le_zero ((test_iff_deficiency f none 0).mp testZero)
  have eq (v : Nat) : locked f v = unavoidable f v := by
    apply Bool.eq_iff_iff.mpr
    rw [locked_iff_saturates,unavoidable_iff_tight matched]
    simp [Saturates,Tight,zero]
  unfold core AffineHallCore.core
  apply List.filter_congr
  intro c _
  exact congrArg (names c).all (funext eq)

theorem flip_models {f : CNF Nat} {v : Nat} (canAvoid : locked f v = false) (sat : f.Satisfiable) :
    ∃ b, ∀ bit, f.eval (Function.update b v bit) = true := by
  obtain ⟨a,model⟩ := sat
  have coreModel := (core_projection_exact f a).mpr ⟨a,model,fun _ _ => rfl⟩
  have external (w : Nat) (fixed : locked f w = true) : some w ≠ some v := by
    intro eq
    rw [Option.some.inj eq,canAvoid] at fixed
    contradiction
  have good : test ((f,some v),deficiency f none) = true := by
    simpa [locked,leastPadding_eq] using canAvoid
  obtain ⟨b,same,witness⟩ := repair external ((test_exact ..).mp good) a
  refine ⟨b,fun bit => (CNF.eval_eq_true_iff ..).mpr (fun c hc => ?_)⟩
  cases kept : keep f c with
  | false =>
    obtain ⟨l,hl,apart,value⟩ := witness c hc kept
    have off : l.1 ≠ v := fun eq => apart (congrArg some eq)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne off bit b).trans value⟩
  | true =>
    have agrees (w : Nat) (fixed : locked f w = true) : Function.update b v bit w = a w := by
      have off : w ≠ v := fun eq => external w fixed (congrArg some eq)
      exact (Function.update_of_ne off bit b).trans (same w (Or.inl fixed))
    exact (retained_eval kept agrees).mpr
      ((CNF.eval_eq_true_iff ..).mp coreModel c (List.mem_filter.mpr ⟨hc,kept⟩))

private theorem change_bit {f : CNF Nat} {e : AffineEquation Nat} {a : Nat → Bool} {v : Nat}
    (sat : f.Satisfiable) (consequence : Implies f e) (canAvoid : locked f v = false)
    (known : e.Holds a) (bit : Bool) : e.Holds (Function.update a v bit) := by
  by_cases equal : a v = bit
  · rwa [← equal,Function.update_eq_self]
  obtain ⟨b,both⟩ := flip_models canAvoid sat
  have closed := (isPolymorphism_parity_iff.mp e.isPolymorphism_parity) a known
    (Function.update b v false) (consequence _ (both false)) (Function.update b v true) (consequence _ (both true))
  have eq : a + Function.update b v false + Function.update b v true = Function.update a v bit := by
    funext w
    by_cases hit : w = v
    · subst w
      cases ha : a v <;> cases bit <;> simp_all [Bool.add_eq_xor]
    · simp [Function.update_of_ne hit,add_assoc,BooleanRing.add_self]
  exact eq ▸ closed

/-- Maximum deficiency keeps all affine consequences, including on unmatchable groups. -/
theorem core_affine_exact (f : CNF Nat) (e : AffineEquation Nat) : Implies (core f) e ↔ Implies f e := by
  constructor
  · intro consequence a model
    exact consequence a ((core_projection_exact f a).mpr ⟨a,model,fun _ _ => rfl⟩)
  · intro consequence a model
    obtain ⟨b,modelF,same⟩ := (core_projection_exact f a).mp model
    have patch (xs : List Nat) : ∃ c, e.Holds c ∧ (∀ v ∈ xs,c v = a v) ∧
        (∀ v, locked f v = true → c v = a v) := by
      induction xs with
      | nil => exact ⟨b,consequence b modelF,by simp,same⟩
      | cons v tail ih =>
        obtain ⟨c,hc,common,fixed⟩ := ih
        refine ⟨Function.update c v (a v),?_,?_,?_⟩
        · cases key : locked f v with
          | false => exact change_bit ⟨b,modelF⟩ consequence key hc _
          | true => rwa [← fixed v key,Function.update_eq_self]
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | inTail
          · simp
          · by_cases eq : w = v
            · subst w
              simp
            · rw [Function.update_of_ne eq]
              exact common w inTail
        · intro w hw
          by_cases eq : w = v
          · subst w
            simp
          · rw [Function.update_of_ne eq]
            exact fixed w hw
    obtain ⟨c,holds,agree,_⟩ := patch e.vars
    simpa only [AffineEquation.Holds,List.map_congr_left agree] using holds

#print axioms greatest_saturates
#print axioms core_projection_exact
#print axioms core_eq_tight
#print axioms flip_models
#print axioms core_affine_exact

end CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency
