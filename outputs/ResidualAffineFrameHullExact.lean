import ResidualAffineFrameConsequences
import TwoCNFAffineHull
import BooleanWitnessCircuitCNF

/-! The binary-frame summary determines every affine consequence on its visible names. -/
namespace CanonicalResidual.AffineFrameConsequences

open Cslib.Logic.PL Cslib.Complexity
open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessCircuitCNF (asBit)
open AffineSubspace

private theorem bit_sum (xs : List Bool) : asBit xs.sum = (xs.map asBit).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have add (p q : Bool) : asBit (p + q) = asBit p + asBit q := by
      cases p <;> cases q <;> decide
    simp only [List.map_cons,List.sum_cons,add,ih]

private theorem bit_injective : Function.Injective asBit := by
  intro p q h
  cases p <;> cases q <;> simp_all [asBit]

private theorem decode_bit {V : Type} (x : V → F₂) (v : V) :
    asBit (TwoCNFAffineHull.decode x v) = x v := by
  rcases bit_cases (x v) with h | h <;> simp [TwoCNFAffineHull.decode,asBit,h]

private theorem holds_sum {V : Type} (label : Nat → V) (e : Eqn) (x : V → F₂) :
    ((e.vars.map (fun v => LinearMap.proj (R := F₂) (φ := fun _ : V => F₂) (label v))).sum) x =
      asBit e.rhs ↔ e.Holds (TwoCNFAffineHull.decode x ∘ label) := by
  have value (vs : List Nat) :
      ((vs.map (fun v => LinearMap.proj (R := F₂) (φ := fun _ : V => F₂) (label v))).sum) x =
        asBit ((vs.map (TwoCNFAffineHull.decode x ∘ label)).sum) := by
    rw [bit_sum,List.map_map]
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.proj_apply,
        Function.comp_apply,decode_bit,ih]
  rw [value]
  exact ⟨fun h => bit_injective h,fun h => congrArg asBit h⟩

private theorem unary_bit (a : Nat → Bool) (v : Nat) (b : Bool) :
    asBit (a v) = asBit b ↔ (⟨[v],b⟩ : Eqn).Holds a := by
  exact bit_injective.eq_iff.trans (by simp [AffineEquation.Holds])

private theorem binary_bit (a : Nat → Bool) (v w : Nat) (b : Bool) :
    asBit (a v) + asBit (a w) = asBit b ↔ (⟨[v,w],b⟩ : Eqn).Holds a := by
  rw [show asBit (a v) + asBit (a w) = asBit (a v + a w) from by
    cases a v <;> cases a w <;> decide]
  exact bit_injective.eq_iff.trans (by simp [AffineEquation.Holds])

theorem hull_entails_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (e : Eqn) (scope : e.vars ⊆ f.vars) :
    (∀ a, (hull f).Holds a → e.Holds a) ↔ (∀ a, f.eval a = true → e.Holds a) := by
  refine ⟨fun h a model => h a (hull_holds width model),?_⟩
  intro holds a summary
  by_cases live : f.Satisfiable
  · by_cases nonempty : f.vars.toFinset.Nonempty
    · let V := ↥f.vars.toFinset
      obtain ⟨v,hv⟩ := nonempty
      let label (u : Nat) : V := if h : u ∈ f.vars.toFinset then ⟨u,h⟩ else ⟨v,hv⟩
      let dense : CNF V := f.relabel label
      have name (u : Nat) (hu : u ∈ f.vars) : (label u).val = u := by
        dsimp [label]
        rw [dite_eq_left (List.mem_toFinset.mpr hu)]
      have reads (x : Nat → Bool) : dense.eval (fun i => x i.val) = f.eval x := by
        rw [show dense = f.relabel label from rfl,CNF.eval_relabel]
        exact CNF.eval_congr fun u hu => congrArg x (name u hu)
      have dense_live : dense.Satisfiable := by
        obtain ⟨x,model⟩ := live
        exact ⟨fun i => x i.val,(reads x).trans model⟩
      have dense_width : ∀ r ∈ dense, r.length ≤ 2 := by
        intro r hr
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
        simpa [Clause.relabel] using width c hc
      let x (u : V) := asBit (a u.val)
      have inferred (σ : Nat → Bool) (valid : f.eval σ = true) :=
        SignedImplication.model_inferred (TwoCNFAffineHull.graph dense)
          (TwoCNFAffineHull.model_to_graph dense (TwoCNFAffineHull.bits (fun i => σ i.val))
            (by rw [TwoCNFAffineHull.decode_bits,reads]; exact valid))
      have inHull : x ∈ affineSpan F₂ {z | dense.eval (TwoCNFAffineHull.decode z) = true} := by
        apply (TwoCNFAffineHull.affine_hull_two_sparse dense dense_width dense_live x).mpr
        constructor
        · intro l r same
          let b : Bool := decide (l.2 ≠ r.2)
          have bit : asBit b = if l.2 = r.2 then 0 else 1 := by
            by_cases sign : l.2 = r.2 <;> simp [asBit,b,sign]
          let row : Eqn := ⟨[l.1.val,r.1.val],b⟩
          have eqn (σ : Nat → Bool) (valid : f.eval σ = true) : row.Holds σ := by
            have bits := (TwoCNFAffineHull.equality_row _ l r).mp ((inferred σ valid).2.1 l r same)
            rw [← bit] at bits
            exact (binary_bit σ _ _ b).mp bits
          have included : row ∈ hull f := (hull_iff width row).mpr
            ⟨by simp [row],by simp [row,List.mem_toFinset.mp l.1.property,List.mem_toFinset.mp r.1.property],eqn⟩
          rw [← bit]
          exact (binary_bit _ _ _ _).mpr (summary _ included)
        · intro l forced
          let b := !l.2
          have bit : asBit b = if l.2 then 0 else 1 := by
            change asBit (!l.2) = _
            cases l.2 <;> rfl
          let row : Eqn := ⟨[l.1.val],b⟩
          have eqn (σ : Nat → Bool) (valid : f.eval σ = true) : row.Holds σ := by
            have bits := (TwoCNFAffineHull.forced_row _ l).mp ((inferred σ valid).2.2 l forced)
            rw [← bit] at bits
            exact (unary_bit σ _ b).mp bits
          have included : row ∈ hull f := (hull_iff width row).mpr
            ⟨by simp [row],by simp [row,List.mem_toFinset.mp l.1.property],eqn⟩
          rw [← bit]
          exact (unary_bit _ _ _).mpr (summary _ included)
      let L : (V → F₂) →ₗ[F₂] F₂ := (e.vars.map fun u => LinearMap.proj (label u)).sum
      have fit : affineSpan F₂ {z | dense.eval (TwoCNFAffineHull.decode z) = true} ≤
          (affineSpan F₂ ({asBit e.rhs} : Set F₂)).comap L.toAffineMap := by
        apply affineSpan_le.mpr
        intro z used
        apply (mem_affineSpan_singleton _ _).mpr
        apply (holds_sum label e z).mpr
        apply holds
        simpa only [dense,Set.mem_ofPred_eq,CNF.eval_relabel] using used
      have value : L x = asBit e.rhs := (mem_affineSpan_singleton _ _).mp (fit inHull)
      have actual := (holds_sum label e x).mp value
      unfold AffineEquation.Holds at actual ⊢
      rw [← actual]
      congr 1
      apply List.map_congr_left
      intro u hu
      change a u = TwoCNFAffineHull.decode x (label u)
      simp [x,TwoCNFAffineHull.decode,name u (scope hu)]
    · obtain ⟨b,hb⟩ := live
      have nil : e.vars = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
        nonempty ⟨v,List.mem_toFinset.mpr (scope hv)⟩
      simpa only [AffineEquation.Holds,nil,List.map_nil] using holds b hb
  · let empty : Eqn := ⟨[],true⟩
    have included : empty ∈ hull f := (hull_iff width empty).mpr
      ⟨by decide,by simp [empty],fun x yes => (live ⟨x,yes⟩).elim⟩
    have bad := summary _ included
    simp [empty,AffineEquation.Holds,Bool.zero_eq_false] at bad

end CanonicalResidual.AffineFrameConsequences
