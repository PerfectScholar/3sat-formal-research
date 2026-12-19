import ResidualColourPaletteBoundaryRailIndependent
import CslibFrontier.Logics.Propositional.CNF.Majority

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness

open Cslib.Logic Cslib.Logic.PL

set_option maxRecDepth 6500
set_option maxHeartbeats 1050000

abbrev Visible := Fin 3 → Bool
abbrev Tuple (H : Type*) := (Fin 3 ⊕ H) → Bool

def ClauseRelation (v : Visible) : Prop := ∃ i,v i = true

def GateRelation (v : Visible) : Prop := v 0 = (v 1 || v 2)

def Realizes {H : Type*} (R : Set Visible) (B A : Set (Tuple H)) : Prop :=
  ∀ v,v ∈ R ↔ ∃ h : H → Bool,Sum.elim v h ∈ B ∩ A

def DeterminesWitness {H : Type*} (A : Set (Tuple H)) : Prop :=
  ∀ {a b},a ∈ A → b ∈ A → (∀ i : Fin 3,a (.inl i) = b (.inl i)) → a = b

private def smallSamples : Fin 5 → Visible :=
  ![![true,false,false],![false,true,false],![false,false,true],![true,true,false],![true,false,true]]

private theorem samples_distinct : Function.Injective smallSamples := by decide +kernel

private theorem samples_valid (i : Fin 5) : ClauseRelation (smallSamples i) := by
  have check : ∀ i : Fin 5,∃ j : Fin 3,smallSamples i j = true := by decide +kernel
  exact check i

private theorem all_affine_fibers {H : Type*} {B A : Set (Tuple H)}
    (affine : IsPolymorphism (Cslib.parity 3) A)
    (rep : Realizes {v | ClauseRelation v} B A) :
    ∀ v : Visible,∃ h : H → Bool,Sum.elim v h ∈ A := by
  classical
  intro v
  by_cases yes : ClauseRelation v
  · obtain ⟨h,_,aff⟩ := (rep v).mp yes
    exact ⟨h,aff⟩
  have zero (i : Fin 3) : v i = false := Bool.eq_false_iff.mpr (fun h => yes ⟨i,h⟩)
  obtain ⟨a,_,ha⟩ := (rep (smallSamples 0)).mp (samples_valid 0)
  obtain ⟨b,_,hb⟩ := (rep (smallSamples 1)).mp (samples_valid 1)
  obtain ⟨c,_,hc⟩ := (rep (smallSamples 3)).mp (samples_valid 3)
  have got := isPolymorphism_parity_iff.mp affine _ ha _ hb _ hc
  refine ⟨fun i => a i + b i + c i,?_⟩
  have eq : Sum.elim v (fun i => a i + b i + c i) =
      Sum.elim (smallSamples 0) a + Sum.elim (smallSamples 1) b + Sum.elim (smallSamples 3) c := by
    funext x
    cases x with
    | inl i =>
      change v i = smallSamples 0 i + smallSamples 1 i + smallSamples 3 i
      rw [zero i]
      fin_cases i <;> rfl
    | inr i => rfl
  rw [eq]
  exact got

private theorem extend_pair {H : Type*} {B A : Set (Tuple H)}
    (affine : IsPolymorphism (Cslib.parity 3) A)
    (rep : Realizes {v | ClauseRelation v} B A) (unique : DeterminesWitness A)
    {base : Tuple H} (ha : base ∈ A) (zero : ∀ i : Fin 3,base (.inl i) = false)
    (i j : Fin 3 ⊕ H) : ∃ w ∈ B,w i = base i ∧ w j = base j := by
  classical
  choose h accepted using fun k : Fin 5 => (rep (smallSamples k)).mp (samples_valid k)
  let d (k : Fin 5) := Sum.elim (smallSamples k) (h k)
  let paired (k : Fin 5) := (d k i,d k j)
  have collision : ¬ Function.Injective paired := by
    intro inj
    have count := Fintype.card_le_of_injective paired inj
    simp at count
  obtain ⟨u,v,same,diff⟩ := Function.not_injective_iff.mp collision
  let w := d u + d v + base
  have wA : w ∈ A := isPolymorphism_parity_iff.mp affine _ (accepted u).2 _ (accepted v).2 _ ha
  let visible (k : Fin 3) := w (.inl k)
  have model : ClauseRelation visible := by
    by_contra no
    apply diff
    apply samples_distinct
    funext k
    have wZero : visible k = false := Bool.eq_false_iff.mpr (fun one => no ⟨k,one⟩)
    change smallSamples u k + smallSamples v k + base (.inl k) = false at wZero
    rw [zero k] at wZero
    cases lu : smallSamples u k <;> cases lv : smallSamples v k <;> simp_all [Bool.add_eq_xor]
  obtain ⟨hw,wb,wa⟩ := (rep visible).mp model
  have determined : w = Sum.elim visible hw := unique wA wa (fun _ => rfl)
  have sameAt (x : Fin 3 ⊕ H) (hx : d u x = d v x) : w x = base x := by
    change d u x + d v x + base x = base x
    rw [hx,BooleanRing.add_self,zero_add]
  exact ⟨w,determined.symm ▸ wb,sameAt i (congrArg Prod.fst same),sameAt j (congrArg Prod.snd same)⟩

theorem clause_needs_nondetermined_witness {H : Type*} [Finite H] {B A : Set (Tuple H)}
    (binary : IsPolymorphism (Cslib.majority 3) B) (affine : IsPolymorphism (Cslib.parity 3) A)
    (rep : Realizes {v | ClauseRelation v} B A) : ¬ DeterminesWitness A := by
  intro unique
  let zero : Visible := fun _ => false
  obtain ⟨h,ha⟩ := all_affine_fibers affine rep zero
  obtain ⟨b,hb,_⟩ := (rep (smallSamples 0)).mp (samples_valid 0)
  have force := mem_of_pairwise_of_majority binary ⟨Sum.elim (smallSamples 0) b,hb⟩
    (Sum.elim zero h) (extend_pair affine rep unique ha (fun _ => rfl))
  obtain ⟨i,bad⟩ := (rep zero).mpr ⟨h,force,ha⟩
  cases bad

theorem clause_needs_two_shared_variables {H : Type*} [Finite H] [Subsingleton H]
    {B A : Set (Tuple H)} (binary : IsPolymorphism (Cslib.majority 3) B)
    (affine : IsPolymorphism (Cslib.parity 3) A) :
    ¬ Realizes {v | ClauseRelation v} B A := by
  classical
  intro rep
  have multiple := clause_needs_nondetermined_witness binary affine rep
  unfold DeterminesWitness at multiple
  push Not at multiple
  obtain ⟨a,b,ha,hb,same,different⟩ := multiple
  have diffHidden : ∃ h : H,a (.inr h) ≠ b (.inr h) := by
    by_contra! equal
    apply different
    funext x
    cases x with
    | inl i => exact same i
    | inr i => exact equal i
  obtain ⟨hidden,apart⟩ := diffHidden
  have full (q : Tuple H) : q ∈ A := by
    obtain ⟨c,hc⟩ := all_affine_fibers affine rep (fun i => q (.inl i))
    let t : Tuple H := Sum.elim (fun i => q (.inl i)) c
    by_cases eq : t = q
    · exact eq ▸ hc
    have opposite : c hidden ≠ q (.inr hidden) := by
      intro hit
      apply eq
      funext x
      cases x with
      | inl i => rfl
      | inr i =>
        have align : i = hidden := Subsingleton.elim _ _
        subst i
        exact hit
    have shifted := isPolymorphism_parity_iff.mp affine _ ha _ hb _ hc
    have eqShift : a + b + t = q := by
      funext x
      cases x with
      | inl i =>
        change a (.inl i) + b (.inl i) + q (.inl i) = q (.inl i)
        rw [same i,BooleanRing.add_self,zero_add]
      | inr i =>
        have align : i = hidden := Subsingleton.elim _ _
        subst i
        change a (.inr hidden) + b (.inr hidden) + c hidden = q (.inr hidden)
        cases l : a (.inr hidden) <;> cases r : b (.inr hidden) <;>
          cases u : c hidden <;> cases v : q (.inr hidden) <;>
          simp_all [Bool.add_eq_xor]
    exact eqShift ▸ shifted
  let embed (i : Fin 3) : Fin 5 := Fin.castLE (by decide) i
  choose h good using fun i : Fin 3 => (rep (smallSamples (embed i))).mp (samples_valid (embed i))
  let q : Tuple H := fun x => Cslib.majority 3 (fun i => Sum.elim (smallSamples (embed i)) (h i) x)
  have model : q ∈ B := binary _ (fun i => (good i).1)
  let u : Visible := fun v => q (.inl v)
  have split : Sum.elim u (fun i => q (.inr i)) = q := by
    funext x
    cases x <;> rfl
  have visible (i : Fin 3) : u i = false := by
    have check : ∀ j : Fin 3, Cslib.majority 3 (fun k : Fin 3 => smallSamples (embed k) j) = false :=
      by decide +kernel
    exact check i
  obtain ⟨i,on⟩ := (rep u).mpr ⟨fun j => q (.inr j),split.symm ▸ model,split.symm ▸ full q⟩
  simp [visible i] at on

def hidePrivate {V H : Type*} (R : Set ((V ⊕ H) → Bool)) : Set (V → Bool) :=
  {a | ∃ h : H → Bool,Sum.elim a h ∈ R}

theorem hide_private_preserves {I V H : Type*} {R : Set ((V ⊕ H) → Bool)}
    {op : (I → Bool) → Bool} (preserves : IsPolymorphism op R) :
    IsPolymorphism op (hidePrivate R) := by
  classical
  intro a models
  choose h good using models
  refine ⟨fun x => op (fun i => h i x),?_⟩
  have model := preserves (fun i => Sum.elim (a i) (h i)) good
  have eq : Sum.elim (fun x => op (fun i => a i x)) (fun x => op (fun i => h i x)) =
      (fun x => op (fun i => Sum.elim (a i) (h i) x)) := by
    funext x
    cases x <;> rfl
  exact eq.symm ▸ model

theorem clause_needs_two_shared_after_private {H X Y : Type*} [Finite H] [Subsingleton H]
    {B : Set (((Fin 3 ⊕ H) ⊕ X) → Bool)} {A : Set (((Fin 3 ⊕ H) ⊕ Y) → Bool)}
    (binary : IsPolymorphism (Cslib.majority 3) B) (affine : IsPolymorphism (Cslib.parity 3) A) :
    ¬ Realizes {v | ClauseRelation v} (hidePrivate B) (hidePrivate A) :=
  clause_needs_two_shared_variables (hide_private_preserves binary) (hide_private_preserves affine)

theorem two_choice_bits (a b c : Bool) :
    (a || b || c) = true ↔ ∃ u v : Bool,
      (u = false ∨ a = true) ∧ (v = false ∨ b = true) ∧ (u ^^ v ^^ c) = true := by
  have check : ∀ a b c : Bool,(a || b || c) = true ↔ ∃ u v : Bool,
      (u = false ∨ a = true) ∧ (v = false ∨ b = true) ∧ (u ^^ v ^^ c) = true := by decide +kernel
  exact check a b c

def clauseBinary : CNF (Fin 3 ⊕ Fin 2) :=
  [[(.inr 0,false),(.inl 0,true)],[(.inr 1,false),(.inl 1,true)]]

def clauseAffine : AffineSystem (Fin 3 ⊕ Fin 2) :=
  [⟨[.inr 0,.inr 1,.inl 2],true⟩]

theorem clause_realized_by_two :
    Realizes {v | ClauseRelation v} {a | clauseBinary.eval a = true} {a | clauseAffine.Holds a} := by
  intro v
  have read (u : Fin 2 → Bool) :
      Sum.elim v u ∈ {a | clauseBinary.eval a = true} ∩ {a | clauseAffine.Holds a} ↔
        (u 0 = false ∨ v 0 = true) ∧ (u 1 = false ∨ v 1 = true) ∧ (u 0 ^^ u 1 ^^ v 2) = true := by
    simp [clauseBinary,clauseAffine,CNF.eval_cons,Clause.eval_cons,Literal.eval,AffineSystem.Holds,
      AffineEquation.Holds,Bool.or_eq_true,Bool.add_eq_xor,Bool.zero_eq_false,← Bool.bne_eq_xor,and_assoc]
  have shape : ClauseRelation v ↔ (v 0 || v 1 || v 2) = true := by
    simp only [Bool.or_eq_true]
    constructor
    · rintro ⟨i,hit⟩
      fin_cases i
      · exact .inl (.inl hit)
      · exact .inl (.inr hit)
      · exact .inr hit
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  change ClauseRelation v ↔ _
  rw [shape,two_choice_bits]
  exact ⟨fun ⟨a,b,yes⟩ => ⟨![a,b],(read _).mpr yes⟩,
    fun ⟨u,yes⟩ => ⟨u 0,u 1,(read _).mp yes⟩⟩

def gateBinary : CNF (Fin 3 ⊕ Unit) :=
  [[(.inl 1,false),(.inl 0,true)],[(.inr (),false),(.inl 1,true)]]

def gateAffine : AffineSystem (Fin 3 ⊕ Unit) :=
  [⟨[.inr (),.inl 0,.inl 1,.inl 2],false⟩]

theorem gate_realized_by_one :
    Realizes {v | GateRelation v} {a | gateBinary.eval a = true} {a | gateAffine.Holds a} := by
  intro v
  have read (h : Unit → Bool) :
      Sum.elim v h ∈ {a | gateBinary.eval a = true} ∩ {a | gateAffine.Holds a} ↔
        (v 1 = false ∨ v 0 = true) ∧ (h () = false ∨ v 1 = true) ∧
          (h () ^^ v 0 ^^ v 1 ^^ v 2) = false := by
    simp [gateBinary,gateAffine,CNF.eval_cons,Clause.eval_cons,Literal.eval,AffineSystem.Holds,
      AffineEquation.Holds,Bool.or_eq_true,Bool.add_eq_xor,Bool.zero_eq_false,← Bool.bne_eq_xor,and_assoc]
  have check : ∀ s u v : Bool,s = (u || v) ↔ ∃ h : Bool,(u = false ∨ s = true) ∧
      (h = false ∨ u = true) ∧ (h ^^ s ^^ u ^^ v) = false := by decide +kernel
  change GateRelation v ↔ _
  rw [GateRelation,check]
  exact ⟨fun ⟨w,yes⟩ => ⟨fun _ => w,(read _).mpr yes⟩,
    fun ⟨h,yes⟩ => ⟨h (), (read _).mp yes⟩⟩

theorem gate_cannot_be_independent {B A : Set Visible}
    (binary : IsPolymorphism (Cslib.majority 3) B) (affine : IsPolymorphism (Cslib.parity 3) A)
    (sound : ∀ v,GateRelation v → v ∈ B ∩ A) :
    ∃ v, v ∈ B ∩ A ∧ ¬ GateRelation v := by
  let z : Visible := ![false,false,false]
  let u : Visible := ![true,true,false]
  let v : Visible := ![true,false,true]
  let w : Visible := ![true,true,true]
  let h : Visible := ![true,false,false]
  have bz := sound z rfl
  have bu := sound u rfl
  have bv := sound v rfl
  have bw := sound w rfl
  have distinct : ¬ GateRelation h := by
    change ¬(true = false)
    decide
  have d₁ : (fun i => Cslib.majority 3 (fun k => (![z,u,v] : Fin 3 → Visible) k i)) = h := by
    funext i
    fin_cases i <;> rfl
  have d₂ : u + v + w = h := by
    funext i
    fin_cases i <;> rfl
  have hb := binary ![z,u,v] (by intro k; fin_cases k; exacts [bz.1,bu.1,bv.1])
  have ha := isPolymorphism_parity_iff.mp affine u bu.2 v bv.2 w bw.2
  exact ⟨h,⟨d₁ ▸ hb,d₂ ▸ ha⟩,distinct⟩

theorem gate_matched_controls :
    let bad : Visible := ![true,false,false]
    let good : Visible := ![true,true,false]
    (∃ h : Unit → Bool,gateBinary.eval (Sum.elim bad h) = true) ∧
    (∃ h : Unit → Bool,gateAffine.Holds (Sum.elim bad h)) ∧
    (¬ ∃ h : Unit → Bool,gateBinary.eval (Sum.elim bad h) = true ∧ gateAffine.Holds (Sum.elim bad h)) ∧
    (∃ h : Unit → Bool,gateBinary.eval (Sum.elim good h) = true ∧ gateAffine.Holds (Sum.elim good h)) := by
  intro bad good
  have affBad : gateAffine.Holds (Sum.elim bad (fun _ => true)) := by
    simp [gateAffine,AffineSystem.Holds,AffineEquation.Holds,bad,Bool.add_eq_xor,Bool.zero_eq_false]
  have affGood : gateAffine.Holds (Sum.elim good (fun _ => false)) := by
    simp [gateAffine,AffineSystem.Holds,AffineEquation.Holds,good,Bool.add_eq_xor,Bool.zero_eq_false]
  refine ⟨⟨fun _ => false,rfl⟩,⟨fun _ => true,affBad⟩,?_,⟨fun _ => false,rfl,affGood⟩⟩
  intro both
  have forbidden := (gate_realized_by_one bad).mpr both
  change true = false at forbidden
  cases forbidden

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness
