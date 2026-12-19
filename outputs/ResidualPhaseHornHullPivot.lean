import ResidualPhaseHornHullNative
import ResidualPhasePrimeBasisPivot
import ResidualPhaseGuardCoverSymbolicPivot

namespace CanonicalResidual.ProjectionWidth.HornHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardCover.Symbolic (pivotSides pivot_faces_exact faces_exact)

def tryPivot (p : BoundedPivot.Input) : Option (CNF Nat) :=
  (synthesize (pivotSides p)).elim none (fun h => PrimeBasis.cap p ((absorb h).dedup))

theorem tryPivot_spec {p : BoundedPivot.Input} {out : CNF Nat} (hit : tryPivot p = some out) :
    (∀ a : Nat → Bool, out.eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true) ∧
    (BinarySubstitution.encCNF out).length ≤ (BinarySubstitution.encCNF p.1).length ∧
    ((∀ c ∈ p.1, c.length ≤ 3) → ∀ c ∈ out, c.length ≤ 3) := by
  cases src : synthesize (pivotSides p) with
  | none => simp [tryPivot,src] at hit
  | some h =>
    have paid : PrimeBasis.cap p ((absorb h).dedup) = some out := by simpa [tryPivot,src] using hit
    obtain ⟨rfl,cost⟩ := PrimeBasis.cap_spec.mp paid
    obtain ⟨wide,exactRep⟩ := synthesize_exact src
    refine ⟨fun a => ?_,cost,?_⟩
    · rw [← BoundedPivot.output_exact p a,pivot_faces_exact p [] a,faces_exact,
        CNF.eval_append,Bool.and_eq_true,AutarkyProfile.dedup_eval,absorb_exact,exactRep]
    · intro source c hc
      rcases List.mem_append.mp hc with old | localRow
      · exact source c (List.mem_filter.mp old).1
      · exact wide c (List.mem_filter.mp (List.mem_dedup.mp localRow)).1

theorem tryPivot_removes {p : BoundedPivot.Input} {out : CNF Nat}
    (wide : ∀ c ∈ p.1, c.length ≤ 3) (hit : tryPivot p = some out) : p.2 ∉ out.vars := by
  intro used
  cases src : synthesize (pivotSides p) with
  | none => simp [tryPivot,src] at hit
  | some h =>
    have paid : PrimeBasis.cap p ((absorb h).dedup) = some out := by simpa [tryPivot,src] using hit
    obtain ⟨rfl,_⟩ := PrimeBasis.cap_spec.mp paid
    have same : h = hull (pivotSides p) := by
      unfold synthesize at src
      split at src
      · exact (Option.some.inj src).symm
      · contradiction
    subst h
    obtain ⟨c,hc,b,literal⟩ := CNF.mem_vars.mp used
    rcases List.mem_append.mp hc with source | localRow
    · exact BoundedPivot.outside_notMem p (CNF.mem_vars.mpr ⟨c,source,b,literal⟩)
    · have row : c ∈ hull (pivotSides p) := (List.mem_filter.mp (List.mem_dedup.mp localRow)).1
      obtain ⟨u,hu,tail⟩ := List.mem_flatMap.mp (List.mem_filter.mp row).1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
      have binary := GuardCover.Symbolic.pivotSides_binary p wide
      have name : p.2 ∈ Unate.names (pivotSides p) :=
        (Implicate.mem_alphabet (p := pivotSides p) (l := (p.2,b))).mp
          ((List.mem_append.mp (List.mem_dedup.mp literal)).elim
            ((Implicate.pair_width binary false u hu).2.2 ·)
            ((Implicate.pair_width binary true v (List.mem_filter.mp hv).1).2.2 ·))
      rcases List.mem_append.mp name with left | right
      · exact CNF.notMem_vars_restrict _ _ _ (CNF.mem_distinctVars.mp left)
      · exact CNF.notMem_vars_restrict _ _ _ (CNF.mem_distinctVars.mp right)

theorem tryPivot_poly :
    ComputableInPolyTime tryPivot (encPair encCNF encNat) (encOption encCNF) := by
  let port := encPair encCNF encNat
  have run := synthesize_poly.comp ((BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true))
  have trim := (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (absorb_poly.comp (snd port encCNF))
  have capped := PrimeBasis.cap_poly.comp ((fst port encCNF).prod trim)
  exact optionElimWithInput (body := fun p h => PrimeBasis.cap p ((absorb h).dedup)) run (const none) capped

end CanonicalResidual.ProjectionWidth.HornHull
