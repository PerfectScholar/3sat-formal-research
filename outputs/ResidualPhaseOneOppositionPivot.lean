import ResidualPhaseOneOppositionNative
import ResidualPhasePrimeBasisPivot

namespace CanonicalResidual.ProjectionWidth.OneOpposition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input outsideRows)

abbrev Move := Input × Nat
private abbrev C := BinarySubstitution.encCNF

def focus (p : Move) : Query := (PrimeBasis.sides p.1,p.2)
def tryPivot (p : Move) : Option (CNF Nat) := (formThree (focus p)).elim none (PrimeBasis.cap p.1)

private theorem found_local {p : Move} {out : CNF Nat} (hit : tryPivot p = some out) :
    ∃ g, formThree (focus p) = some g ∧ PrimeBasis.cap p.1 g = some out := by
  cases h : formThree (focus p) with
  | none => simp [tryPivot,h] at hit
  | some g => exact ⟨g,rfl,by simpa [tryPivot,h] using hit⟩

theorem tryPivot_spec {p : Move} {out : CNF Nat} (hit : tryPivot p = some out) :
    (∀ a : Nat → Bool, out.eval a = true ↔ ∃ b : Bool, p.1.1.eval (Function.update a p.1.2 b) = true) ∧
      (C out).length ≤ (C p.1.1).length ∧
      ((∀ r ∈ p.1.1, r.length ≤ 3) → ∀ r ∈ out, r.length ≤ 3) := by
  obtain ⟨g,closed,paid⟩ := found_local hit
  obtain ⟨rfl,within⟩ := PrimeBasis.cap_spec.mp paid
  obtain ⟨width,exactRep,_⟩ := formThree_spec closed
  refine ⟨?_,within,?_⟩
  · intro a
    rw [← BoundedPivot.output_exact p.1 a,BoundedPivot.output,CNF.eval_append,CNF.eval_append,
      Bool.and_eq_true,Bool.and_eq_true,exactRep a,BoundedPivot.summary_eval]
    simp only [focus,PrimeBasis.sides,Unate.model,BoundedPivot.phase,CNF.eval_restrict,Bool.exists_bool]
  · intro wide r used
    rcases List.mem_append.mp used with outer | inner
    · exact wide r (List.mem_filter.mp outer).1
    · exact width r inner

theorem tryPivot_complete {p : Move} (ok : ready (focus p) = true) : (tryPivot p).isSome = true ↔
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ (∀ a, g.eval a = true ↔ Unate.model (focus p).1 a) ∧
      (C (outsideRows p.1 ++ g)).length ≤ (C p.1.1).length := by
  constructor
  · intro success
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨g,found,paid⟩ := found_local hit
    obtain ⟨width,exactRep,_⟩ := formThree_spec found
    exact ⟨g,width,exactRep,(PrimeBasis.cap_spec.mp paid).2⟩
  · rintro ⟨g,width,models,within⟩
    obtain ⟨h,found⟩ := Option.isSome_iff_exists.mp ((formThree_complete ok).mpr ⟨g,width,models⟩)
    have cheaper := ((formThree_spec found).2.2 g models).2
    have paid : (C (outsideRows p.1 ++ h)).length ≤ (C p.1.1).length := by
      rw [PrimeBasis.append_bits] at within ⊢
      exact (Nat.add_le_add_left cheaper _).trans within
    have cap := PrimeBasis.cap_spec.mpr ⟨rfl,paid⟩
    exact Option.isSome_iff_exists.mpr ⟨_,by simpa only [tryPivot,found,Option.elim_some] using cap⟩

private abbrev I := encPair C encNat
private abbrev E := encPair I encNat

section
attribute [local irreducible] formThree PrimeBasis.cap ComputableInPolyTime encList encPair

set_option maxHeartbeats 900000 in
theorem tryPivot_poly : ComputableInPolyTime tryPivot E (encOption C) := by
  let source := fst I encNat
  let guard := snd I encNat
  let phases := ((BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)).comp source
  have prepared : ComputableInPolyTime focus E (encPair (encPair C C) encNat) := phases.prod guard
  have result : ComputableInPolyTime (fun p : Move => formThree (focus p)) E (encOption C) :=
    formThree_poly.comp' prepared
  have output : ComputableInPolyTime (fun q : Move × CNF Nat => PrimeBasis.cap q.1.1 q.2) (encPair E C) (encOption C) :=
    PrimeBasis.cap_poly.comp' ((fst E C).fst'.prod (snd E C))
  unfold tryPivot
  exact optionElimWithInput (encA := E) (encB := C) (encC := encOption C)
    (value := fun q => formThree (focus q)) (fallback := fun _ => none)
    (body := fun (q : Move) g => PrimeBasis.cap q.1 g) result (const none) output

end

def opposingName (p : Unate.Phases) : Nat :=
  ((PrimeBasis.vocabulary p).find? (fun l => (PrimeBasis.vocabulary p).contains (Unate.flip l))).elim 0 Prod.fst

theorem opposingName_iff (p : Unate.Phases) : ready (p,opposingName p) = true ↔ ∃ x, ready (p,x) = true := by
  constructor
  · exact fun good => ⟨opposingName p,good⟩
  · rintro ⟨x,found⟩
    let test (l : Literal Nat) := (PrimeBasis.vocabulary p).contains (Unate.flip l)
    cases h : (PrimeBasis.vocabulary p).find? test with
    | none =>
      apply (Unate.consistent_spec _).mpr
      intro l hl reverse
      have used := (List.mem_filter.mp hl).1
      have opposite := (List.mem_filter.mp reverse).1
      exact List.find?_eq_none.mp h l used (List.contains_iff_mem.mpr opposite)
    | some l =>
      have opposite : Unate.flip l ∈ PrimeBasis.vocabulary p :=
        List.contains_iff_mem.mp (List.find?_some (p := test) h)
      have same : l.1 = x := by
        by_contra apart
        have left : l ∈ visible (p,x) := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some h,bne_iff_ne.mpr apart⟩
        have right : Unate.flip l ∈ visible (p,x) := List.mem_filter.mpr ⟨opposite,bne_iff_ne.mpr apart⟩
        exact (Unate.consistent_spec _).mp found l left right
      change ready (p,((PrimeBasis.vocabulary p).find? test).elim 0 Prod.fst) = true
      simpa only [h,Option.elim_some,same] using found

def tryAt (p : Input) : Option (CNF Nat) := tryPivot (p,opposingName (PrimeBasis.sides p))

theorem tryAt_spec {p : Input} {out : CNF Nat} (hit : tryAt p = some out) :
    (∀ a : Nat → Bool, out.eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true) ∧
      (C out).length ≤ (C p.1).length ∧ ((∀ r ∈ p.1, r.length ≤ 3) → ∀ r ∈ out, r.length ≤ 3) :=
  tryPivot_spec hit

theorem tryAt_complete {p : Input} (one : ∃ x, ready (PrimeBasis.sides p,x) = true) : (tryAt p).isSome = true ↔
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ (∀ a, g.eval a = true ↔ Unate.model (PrimeBasis.sides p) a) ∧
      (C (outsideRows p ++ g)).length ≤ (C p.1).length :=
  tryPivot_complete ((opposingName_iff _).mpr one)

private theorem opposingName_poly : ComputableInPolyTime opposingName (encPair C C) encNat := by
  let phases := encPair C C
  let literal := BatchBinary.encLit
  have flip : ComputableInPolyTime Unate.flip literal literal :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have found := findWithInput (test := fun (p : Unate.Phases) l => (PrimeBasis.vocabulary p).contains (Unate.flip l))
    PrimeBasis.vocabulary_poly (contains (PrimeBasis.vocabulary_poly.comp (fst phases literal)) (flip.comp (snd phases literal)))
  exact optionElimWithInput (body := fun (_ : Unate.Phases) l => l.1) found (const 0) (snd phases literal).fst'

theorem tryAt_poly : ComputableInPolyTime tryAt I (encOption C) :=
  tryPivot_poly.comp (id'.prod (opposingName_poly.comp ((BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true))))

end CanonicalResidual.ProjectionWidth.OneOpposition

#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.tryPivot_complete
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.tryPivot_poly
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.tryAt_complete
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.tryAt_poly
