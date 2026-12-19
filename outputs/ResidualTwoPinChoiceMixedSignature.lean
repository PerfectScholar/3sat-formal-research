import ResidualTwoPinChoiceCopiesNative

/-! Two empty backup copies make satisfiability unconditional. The entire two-pin
projection still depends on one decision about the distinguished source. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def mixed (f : CNF Nat) : Sources := (f,[],[])

def image (f : CNF Nat) : CNF Nat := Copies.compile (mixed f)

theorem mixed_shape {f : CNF Nat} (shape : f.IsExactThreeDistinct) : shaped (mixed f) :=
  (source_shape_exact _).mpr ⟨shape,by simp [mixed,CNF.IsExactThreeDistinct],
    by simp [mixed,CNF.IsExactThreeDistinct]⟩

private noncomputable def localPins (pins : Finset Position) (i : Axis) : Finset Slot :=
  pins.preimage (location i) (show Function.Injective (location i) from
    fun _ _ eq => congrArg Prod.snd eq).injOn

private theorem localPins_cap {pins : Finset Position} (cap : pins.card ≤ 2) (i : Axis) :
    (localPins pins i).card ≤ 2 := by
  classical
  unfold localPins
  rw [Finset.card_preimage]
  exact (Finset.card_filter_le _ _).trans cap

def Required (pins : Finset Position) (a : Position → Bool) (i : Axis) : Prop :=
  (i,.left) ∈ pins ∧ a (i,.left) = true ∧ (i,.right) ∈ pins ∧ a (i,.right) = true

def Disabled (pins : Finset Position) (a : Position → Bool) (i : Axis) : Prop :=
  ((i,.left) ∈ pins ∧ a (i,.left) = false) ∨ ((i,.right) ∈ pins ∧ a (i,.right) = false)

private theorem active_primary {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {a : Position → Bool} (model : (Copies.network (mixed f)).eval a = true)
    (left : a (0,.left) = true) (right : a (0,.right) = true) : f.Satisfiable := by
  let m : Slot → Bool := fun s => a (0,s)
  have fit : (localRows f).eval m = true := ((network_exact _ a).mp model).2 0
  have restored : localAssignment true true (fun n => m (.orig n)) (fun k => m (.head k))
      (fun k => m (.tail k)) = m := by
    have l : m .left = true := left
    have r : m .right = true := right
    simpa only [l,r] using (evaluate_endpoint m).symm
  exact ⟨_,active_local_exact shape (restored.symm ▸ fit)⟩

private theorem fill_backup (pins : Finset Position) (a : Position → Bool) (i : Axis)
    (available : ¬ Disabled pins a i) (s : Slot) (held : (i,s) ∈ pins) :
    (if s = .left ∨ s = .right then true else a (i,s)) = a (i,s) := by
  split
  · rename_i select
    symm
    rcases select with rfl | rfl
    · cases bit : a (i,.left)
      · exact (available (.inl ⟨held,bit⟩)).elim
      · rfl
    · cases bit : a (i,.right)
      · exact (available (.inr ⟨held,bit⟩)).elim
      · rfl
  · rfl

theorem network_signature_of_unsat {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (unsat : ¬ f.Satisfiable) (pins : Finset Position) (cap : pins.card ≤ 2)
    (a : Position → Bool) :
    (∃ m : Position → Bool, (Copies.network (mixed f)).eval m = true ∧
      ∀ p ∈ pins, m p = a p) ↔
      ¬ Required pins a 0 ∧ (¬ Disabled pins a 1 ∨ ¬ Disabled pins a 2) := by
  classical
  constructor
  · rintro ⟨m,good,kept⟩
    have active (i : Axis) (l : m (i,.left) = true) (r : m (i,.right) = true) :
        ¬ Disabled pins a i := by
      rintro (⟨held,no⟩ | ⟨held,no⟩)
      · exact Bool.noConfusion (l.symm.trans ((kept _ held).trans no))
      · exact Bool.noConfusion (r.symm.trans ((kept _ held).trans no))
    refine ⟨fun need => unsat (active_primary shape good
      ((kept _ need.1).trans need.2.1) ((kept _ need.2.2.1).trans need.2.2.2)),?_⟩
    obtain ⟨i,l,r⟩ := ((network_exact _ _).mp good).1
    fin_cases i
    · exact (unsat (active_primary shape good l r)).elim
    · exact .inl (active 1 l r)
    · exact .inr (active 2 l r)
  · rintro ⟨free,possible⟩
    obtain ⟨m,localGood,localKeeps⟩ := local_inactive_extension f shape (localPins pins 0)
      (localPins_cap cap 0) (fun s => a (0,s)) (by
        simpa only [Required,localPins,Finset.mem_preimage,location] using free)
    have install (i : Axis) (other : i ≠ 0) (available : ¬ Disabled pins a i) :
        ∃ w : Position → Bool, (Copies.network (mixed f)).eval w = true ∧
          ∀ p ∈ pins, w p = a p := by
      let w (p : Position) := if p.1 = 0 then m p.2 else
        if p.1 = i ∧ (p.2 = .left ∨ p.2 = .right) then true else a p
      refine ⟨w,(network_exact _ _).mpr ⟨⟨i,by simp [w,other],by simp [w,other]⟩,?_⟩,?_⟩
      · intro j
        fin_cases j
        · simpa [w,source,mixed] using localGood
        · simp [w,source,mixed,localRows]
        · simp [w,source,mixed,localRows]
      · rintro ⟨j,s⟩ held
        by_cases zero : j = 0
        · subst j
          have present : s ∈ localPins pins 0 := Finset.mem_preimage.mpr held
          simpa only [w,ite_true] using localKeeps s present
        · by_cases selected : j = i
          · subst j
            simpa [w,other] using fill_backup pins a i available s held
          · simp [w,zero,selected]
    exact possible.elim (install 1 (by decide)) (install 2 (by decide))

def ExtendsAt (g : CNF Nat) (a : Nat → Bool) (u v : Nat) : Prop :=
  ∃ w : Nat → Bool, g.eval w = true ∧ w u = a u ∧ w v = a v

private theorem relabel_signature_transfer {f : CNF Position} {g : CNF Nat}
    {name : Position → Nat} (inj : Function.Injective name) (perm : g.Perm (f.relabel name))
    (a : Nat → Bool) (u v : Nat) :
    ExtendsAt g a u v ↔
      ∃ w : Position → Bool, f.eval w = true ∧
        ∀ p ∈ ({u,v} : Finset Nat).preimage name inj.injOn, w p = a (name p) := by
  have ev (b : Nat → Bool) : g.eval b = true ↔ f.eval (b ∘ name) = true := by
    rw [← CNF.eval_relabel]
    simp only [CNF.eval_eq_true_iff]
    exact ⟨fun good r hr => good _ (perm.mem_iff.mpr hr),
      fun good r hr => good _ (perm.mem_iff.mp hr)⟩
  constructor
  · rintro ⟨b,good,first,second⟩
    refine ⟨b ∘ name,(ev b).mp good,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_preimage.mp hp) with same | other
    · simpa only [Function.comp_apply,same] using first
    · simpa only [Function.comp_apply,Finset.mem_singleton.mp other] using second
  · rintro ⟨w,good,keeps⟩
    classical
    let b := Function.extend name w a
    have same : b ∘ name = w := funext fun p => inj.extend_apply w a p
    have kept (n : Nat) (used : n ∈ ({u,v} : Finset Nat)) : b n = a n := by
      by_cases existing : n ∈ Set.range name
      · obtain ⟨p,rfl⟩ := existing
        exact (congrFun same p).trans (keeps p (Finset.mem_preimage.mpr used))
      · exact Function.extend_apply' w a n existing
    exact ⟨b,(ev b).mpr (same.symm ▸ good),kept u (by simp),kept v (by simp)⟩

def Pinned (a : Nat → Bool) (u v n : Nat) (bit : Bool) : Prop :=
  (n = u ∨ n = v) ∧ a n = bit

def Excluded (name : Position → Nat) (a : Nat → Bool) (u v : Nat) : Prop :=
  let atBit (i : Axis) (s : Slot) := Pinned a u v (name (i,s))
  (atBit 0 .left true ∧ atBit 0 .right true) ∨
    ((atBit 1 .left false ∨ atBit 1 .right false) ∧
      (atBit 2 .left false ∨ atBit 2 .right false))

theorem pair_signature {f g : CNF Nat} (shape : f.IsExactThreeDistinct)
    {name : Position → Nat} (inj : Function.Injective name)
    (perm : g.Perm ((Copies.network (mixed f)).relabel name))
    (a : Nat → Bool) (u v : Nat) :
    ExtendsAt g a u v ↔ f.Satisfiable ∨ ¬ Excluded name a u v := by
  classical
  by_cases sat : f.Satisfiable
  · refine iff_of_true ?_ (.inl sat)
    let pins := ({u,v} : Finset Nat).preimage name inj.injOn
    apply (relabel_signature_transfer inj perm _ _ _).mpr
    let h := Copies.compile (mixed f)
    have pair : PairExtends h := (compile_pairExtends (mixed_shape shape)).mpr (fun i => by
      fin_cases i
      · exact sat
      · exact ⟨fun _ => false,rfl⟩
      · exact ⟨fun _ => false,rfl⟩)
    have cap : pins.card ≤ 2 := by
      unfold pins
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans Finset.card_le_two
    obtain ⟨x,y,covered⟩ : ∃ x y : Position, pins ⊆ {x,y} := by
      by_cases empty : pins = ∅
      · exact ⟨(0,.left),(0,.left),empty ▸ Finset.empty_subset _⟩
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      by_cases one : pins = {x}
      · exact ⟨x,x,by simp [one]⟩
      obtain ⟨y,hy,different⟩ : ∃ y ∈ pins,y ≠ x := by
        by_contra! all
        exact one (Finset.Subset.antisymm (fun s hs => Finset.mem_singleton.mpr (all s hs))
          (Finset.singleton_subset_iff.mpr hx))
      refine ⟨x,y,fun z hz => ?_⟩
      by_contra missing
      have apart : z ≠ x ∧ z ≠ y := by simpa using missing
      have three : ({z,x,y} : Finset Position).card = 3 := by
        simp [apart.1,apart.2,different.symm]
      have sub : ({z,x,y} : Finset Position) ⊆ pins := by
        intro z hz'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl <;> assumption
      have bound := Finset.card_le_card sub
      omega
    let b : Nat → Bool := Function.extend visit (a ∘ name) (fun _ => false)
    obtain ⟨w,good,first,second⟩ := pair b (visit x) (visit y)
    refine ⟨w ∘ visit,by simpa only [h,compile_exact,CNF.eval_relabel] using good,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp (covered hp) with rfl | other
    · exact first.trans (visit_inj.extend_apply _ _ _)
    · obtain rfl := Finset.mem_singleton.mp other
      exact second.trans (visit_inj.extend_apply _ _ _)
  · rw [or_iff_right sat,relabel_signature_transfer inj perm]
    have cap : (({u,v} : Finset Nat).preimage name inj.injOn).card ≤ 2 := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans Finset.card_le_two
    rw [network_signature_of_unsat shape sat _ cap]
    simp only [Excluded,Required,Disabled,Pinned,Finset.mem_preimage,Finset.mem_insert,
      Finset.mem_singleton,and_assoc]
    exact (not_or.trans (and_congr_right fun _ => not_and_or)).symm

theorem image_signature {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (a : Nat → Bool) (u v : Nat) :
    ExtendsAt (image f) a u v ↔ f.Satisfiable ∨ ¬ Excluded visit a u v :=
  pair_signature shape visit_inj (by rw [image,compile_exact]) a u v

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.MixedSignature
