import ResidualPhaseRelativeBorderPortChainParityLift
import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Composition

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString

def blockProduct {I : Type} {J : I → Type} (blocks : ∀ i, Set (J i → Bool)) :
    Set ((Sigma J) → Bool) := {z | ∀ i, (fun j => z ⟨i,j⟩)∈blocks i}

theorem blockProduct_exchange {I : Type} {J : I → Type}
    [DecidableEq I] [∀ i, DecidableEq (J i)] (blocks : ∀ i, Set (J i → Bool))
    (exchange : ∀ i, IsDeltaMatroid (blocks i)) :
    IsDeltaMatroid (blockProduct blocks) := by
  constructor
  · have witnesses : ∀ i, ∃ z, z∈blocks i := fun i => (exchange i).nonempty
    choose z ok using witnesses
    exact ⟨fun p => z p.1 p.2,ok⟩
  · intro x y hx hy i diff
    obtain ⟨a,k⟩ := i
    obtain ⟨j,other,moved⟩ := (exchange a).exchange (hx a) (hy a) diff
    refine ⟨⟨a,j⟩,other,?_⟩
    intro b
    by_cases same : b=a
    · subst b
      have localFlip : (fun w => flipOn {⟨a,k⟩,⟨a,j⟩} x ⟨a,w⟩)=
          flipOn {k,j} (fun w => x ⟨a,w⟩) := by
        funext w
        simp [flipOn_apply]
      change (fun w => flipOn {⟨a,k⟩,⟨a,j⟩} x ⟨a,w⟩)∈blocks a
      rwa [localFlip]
    · have untouched (w : J b) : (⟨b,w⟩ : Sigma J)∉({⟨a,k⟩,⟨a,j⟩} : Finset (Sigma J)) := by
        intro used
        simp only [Finset.mem_insert,Finset.mem_singleton] at used
        exact same (used.elim (congrArg Sigma.fst) (congrArg Sigma.fst))
      change (fun w => flipOn {⟨a,k⟩,⟨a,j⟩} x ⟨b,w⟩)∈blocks b
      simpa only [flipOn_apply_of_notMem (untouched _)] using hx b

abbrev Instance := CSP Table Nat

def accepted (f : Instance) : Set (CSP.Occurrence f → Bool) := {z | ValidLabeling Table.sem z}

theorem accepted_exchange (f : Instance) (localExchange : ∀ c∈f, IsDeltaMatroid (Allowed c)) :
    IsDeltaMatroid (accepted f) :=
  blockProduct_exchange (fun i : Fin f.length => Allowed f[i.val])
    (fun i => localExchange _ (List.getElem_mem i.isLt))

abbrev Fiber (f : Instance) (v : Nat) := {o : CSP.Occurrence f // o.var=v}

theorem fiber_card (f : Instance) (v : Nat) : Fintype.card (Fiber f v)=f.vars.count v := by
  rw [Fintype.card_subtype]
  exact CSP.card_occurrences_var f v

theorem fiber_unique {f : Instance} {o p : CSP.Occurrence f} (one : f.vars.count o.var=1)
    (same : p.var=o.var) : p=o := by
  have size : Fintype.card (Fiber f o.var)=Fintype.card Unit := by simp [fiber_card,one]
  let e := Fintype.equivOfCardEq size
  exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨p,same⟩) (e ⟨o,rfl⟩)))

abbrev Paired (f : Instance) := {v : Nat // f.vars.count v=2}

instance (f : Instance) : Finite (Paired f) := by
  let toSupport (v : Paired f) : f.vars.toFinset :=
    ⟨v.val,List.mem_toFinset.mpr (List.count_pos_iff.mp (by rw [v.property]; decide))⟩
  exact Finite.of_injective toSupport
    (fun _ _ h => Subtype.ext (congrArg (fun a : f.vars.toFinset => a.val) h))

noncomputable def pairFiber (f : Instance) (v : Paired f) : Bool ≃ Fiber f v.val :=
  Fintype.equivOfCardEq (by simp [fiber_card,v.property])

noncomputable def pairedEnd (f : Instance) : Paired f × Bool ↪ CSP.Occurrence f where
  toFun p := (pairFiber f p.1 p.2).val
  inj' := by
    rintro ⟨v,b⟩ ⟨w,c⟩ eq
    have same : v=w := Subtype.ext
      ((pairFiber f v b).property.symm.trans ((congrArg CSP.Occurrence.var eq).trans
        (pairFiber f w c).property))
    subst w
    obtain rfl := (pairFiber f v).injective (Subtype.ext eq)
    rfl

@[simp] theorem pairedEnd_var (f : Instance) (p : Paired f × Bool) :
    (pairedEnd f p).var=p.1.val := (pairFiber f p.1 p.2).property

theorem fiber_pairedEnd (f : Instance) (v : Paired f) (o : CSP.Occurrence f) (same : o.var=v.val) :
    ∃ b, pairedEnd f (v,b)=o := by
  obtain ⟨b,e⟩ := (pairFiber f v).surjective ⟨o,same⟩
  exact ⟨b,congrArg Subtype.val e⟩

abbrev Outside {A B : Type} (e : A ↪ B) := ((Set.range e)ᶜ : Set B)

noncomputable def splitRange {A B : Type} (e : A ↪ B) : Outside e ⊕ A ≃ B := by
  classical
  exact ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective e e.injective)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl _)

@[simp] theorem splitRange_left {A B : Type} (e : A ↪ B) (x : Outside e) :
    splitRange e (.inl x)=x.val := rfl

@[simp] theorem splitRange_right {A B : Type} (e : A ↪ B) (x : A) :
    splitRange e (.inr x)=e x := rfl

@[simp] theorem splitRange_at_left {A B : Type} (e : A ↪ B) (x : Outside e) :
    (splitRange e).symm x.val=.inl x :=
  (splitRange e).symm_apply_eq.mpr (splitRange_left e x).symm

@[simp] theorem splitRange_at_right {A B : Type} (e : A ↪ B) (x : A) :
    (splitRange e).symm (e x)=.inr x :=
  (splitRange e).symm_apply_eq.mpr (splitRange_right e x).symm

noncomputable abbrev Loose (f : Instance) := Outside (pairedEnd f)

def beforeTrace (f : Instance) : Set ((Loose f ⊕ (Paired f × Bool)) → Bool) :=
  {z | (fun o => z ((splitRange (pairedEnd f)).symm o))∈accepted f}

theorem beforeTrace_exchange (f : Instance) (ok : ∀ c∈f, IsDeltaMatroid (Allowed c)) :
    IsDeltaMatroid (beforeTrace f) := by
  classical
  exact (accepted_exchange f ok).reindex (splitRange (pairedEnd f)).symm

theorem trace_exact (f : Instance) (cap : ∀ v, f.vars.count v≤2) (x : Loose f → Bool) :
    x∈trace (beforeTrace f) ↔
      ∃ a : Nat → Bool, f.eval Table.sem a=true ∧ ∀ r : Loose f, a r.val.var=x r := by
  constructor
  · rintro ⟨y,localModel⟩
    let z : CSP.Occurrence f → Bool :=
      fun o => Sum.elim x (fun p => y p.1) ((splitRange (pairedEnd f)).symm o)
    have valid : ValidLabeling Table.sem z := localModel
    have agree : ConsistentLabeling z := by
      intro o p same
      by_cases pair : f.vars.count o.var=2
      · let v : Paired f := ⟨o.var,pair⟩
        obtain ⟨b,ob⟩ := fiber_pairedEnd f v o rfl
        obtain ⟨c,pc⟩ := fiber_pairedEnd f v p same.symm
        rw [← ob,← pc]
        simp [z]
      · have positive := List.count_pos_iff.mpr o.var_mem
        have upper := cap o.var
        have one : f.vars.count o.var=1 := by omega
        rw [fiber_unique one same.symm]
    refine ⟨reconstruct z false,eval_reconstruct valid agree false,fun r => ?_⟩
    rw [reconstruct_variable agree false]
    simp [z]
  · rintro ⟨a,model,phase⟩
    let y : Paired f → Bool := fun v => a v.val
    refine ⟨y,?_⟩
    change ValidLabeling Table.sem
      (fun o => Sum.elim x (fun p => y p.1) ((splitRange (pairedEnd f)).symm o))
    have assignment : (fun o => Sum.elim x (fun p => y p.1) ((splitRange (pairedEnd f)).symm o)) =
        labelAssignment a := by
      funext o
      obtain ⟨part,rfl⟩ := (splitRange (pairedEnd f)).surjective o
      cases part with
      | inl r => simpa [labelAssignment] using (phase r).symm
      | inr p => simp [labelAssignment,y]
    rw [assignment]
    exact (validLabeling_labelAssignment_iff _ _).mpr model

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface
