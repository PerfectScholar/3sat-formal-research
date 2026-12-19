import ResidualPhasePrimeBasisNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input phase outsideRows)

private abbrev C := BinarySubstitution.encCNF

def sides (p : Input) : Unate.Phases := (phase p false,phase p true)

def cap (p : Input) (g : CNF Nat) : Option (CNF Nat) :=
  let out := outsideRows p ++ g
  if (C out).length ≤ (C p.1).length then some out else none

def tryPivot (p : Input) : Option (CNF Nat) := (synthesize (sides p)).elim none (cap p)

theorem cap_spec {p : Input} {g out : CNF Nat} : cap p g = some out ↔
    out = outsideRows p ++ g ∧ (C (outsideRows p ++ g)).length ≤ (C p.1).length := by
  change (if (C (outsideRows p ++ g)).length ≤ (C p.1).length then some (outsideRows p ++ g) else none) = some out ↔ _
  by_cases within : (C (outsideRows p ++ g)).length ≤ (C p.1).length
  · rw [ite_eq_left within]
    exact ⟨fun eq => ⟨(Option.some.inj eq).symm,within⟩,fun h => congrArg some h.1.symm⟩
  · rw [ite_eq_right within]
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact (within h.2).elim

private theorem found_local {p : Input} {out : CNF Nat} (found : tryPivot p = some out) :
    ∃ g, synthesize (sides p) = some g ∧ out = outsideRows p ++ g ∧
      (C (outsideRows p ++ g)).length ≤ (C p.1).length := by
  cases h : synthesize (sides p) with
  | none => simp [tryPivot,h] at found
  | some g =>
    have paid : cap p g = some out := by simpa [tryPivot,h] using found
    exact ⟨g,rfl,cap_spec.mp paid⟩

theorem tryPivot_spec {p : Input} {out : CNF Nat} (found : tryPivot p = some out) :
    (∀ a : Nat → Bool, out.eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true) ∧
      (C out).length ≤ (C p.1).length ∧
      ((∀ r ∈ p.1, r.length ≤ 3) → ∀ r ∈ out, r.length ≤ 3) := by
  obtain ⟨g,h,rfl,paid⟩ := found_local found
  obtain ⟨small,exactRep,_⟩ := synthesize_spec h
  refine ⟨?_,paid,?_⟩
  · intro a
    rw [← BoundedPivot.output_exact p a,BoundedPivot.output,CNF.eval_append,CNF.eval_append,
      Bool.and_eq_true,Bool.and_eq_true,exactRep a,BoundedPivot.summary_eval]
    simp only [Unate.model,sides,BoundedPivot.phase,CNF.eval_restrict,Bool.exists_bool]
  · intro wide r hr
    rcases List.mem_append.mp hr with outside | localRow
    · exact wide r (List.mem_filter.mp outside).1
    · exact small r localRow

theorem append_bits (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList BatchBinary.encRow (f ++ g)).length = _
  rw [encList_append,List.length_append]

theorem tryPivot_complete {p : Input} (ready : alignedCheck (sides p) = true) : (tryPivot p).isSome = true ↔
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ (∀ a, g.eval a = true ↔ Unate.model (sides p) a) ∧
      (C (outsideRows p ++ g)).length ≤ (C p.1).length := by
  constructor
  · intro success
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨g,check,_,within⟩ := found_local hit
    obtain ⟨small,exactRep,_⟩ := synthesize_spec check
    exact ⟨g,small,exactRep,within⟩
  · rintro ⟨g,small,models,within⟩
    have available := (accepts_width_three ready).mpr ⟨g,small,models⟩
    obtain ⟨h,found⟩ := Option.isSome_iff_exists.mp available
    have compared := ((synthesize_spec found).2.2 g models).2
    have cheaper : (C (outsideRows p ++ h)).length ≤ (C (outsideRows p ++ g)).length := by
      rw [append_bits,append_bits]
      exact Nat.add_le_add_left compared _
    rw [tryPivot,found,Option.elim_some]
    change (if (C (outsideRows p ++ h)).length ≤ (C p.1).length then some (outsideRows p ++ h) else none).isSome = true
    rw [ite_eq_left (cheaper.trans within)]
    rfl

private abbrev I := encPair C encNat
private abbrev G := encPair I C

private theorem outside_poly : ComputableInPolyTime outsideRows I C := by
  let v := snd C encNat
  exact PairProjection.outsideRows_poly.comp ((fst C encNat).prod (v.prod v))

theorem cap_poly : ComputableInPolyTime (fun p : Input × CNF Nat => cap p.1 p.2) G (encOption C) := by
  let out := listAppend' (outside_poly.comp (fst I C)) (snd I C)
  let bits := encoding_length C
  have within := unary_le' (bits.comp out) (bits.comp (fst I C).fst')
  exact ite_decide within ((optionSome C).comp out) (const none)

theorem tryPivot_poly : ComputableInPolyTime tryPivot I (encOption C) :=
  optionElimWithInput (body := cap) (synthesize_poly.comp ((BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)))
    (const none) cap_poly

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.tryPivot_complete
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.tryPivot_poly
