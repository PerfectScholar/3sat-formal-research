import ResidualColourNeighbourhoodBoundaryNAEAffineGuideNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 21300
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev O := encOption B

def close (f : Formula) : Formula := reduce^[f.length] f

private theorem iterate_sat (n : Nat) (f : Formula) : (reduce^[n] f).NAESatisfiable ↔ f.NAESatisfiable := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_sat _).trans ih

theorem close_sat (f : Formula) : (close f).NAESatisfiable ↔ f.NAESatisfiable :=
  iterate_sat _ f

private theorem iterate_sublist (n : Nat) (f : Formula) : (reduce^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_sublist _).trans ih

private theorem iterate_fixed (n : Nat) (f : Formula) (enough : f.length ≤ n) :
    reduce (reduce^[n] f) = reduce^[n] f := by
  induction n generalizing f with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (by omega : f.length = 0)
    rfl
  | succ n ih =>
    by_cases fixed : reduce f = f
    · simpa [Function.iterate_fixed fixed] using fixed
    · have sub := reduce_sublist f
      have less : (reduce f).length < f.length :=
        lt_of_le_of_ne sub.length_le (fun eq => fixed (sub.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (f : Formula) : reduce (close f) = close f :=
  iterate_fixed f.length f le_rfl

theorem close_poly : ComputableInPolyTime close C C := by
  have code := iterateWith (step := fun (_ : Formula) f => reduce f) (id' (encIn := C))
    (length_list R) id' (reduce_poly.comp (snd C C)) PolyBounded.self
    (fun f n _ => length_encList_sublist R (iterate_sublist n f))
  exact code

def finish (f : Formula) : Option Bool :=
  if f.isEmpty then some true else AffineSubsumption.solve f

def solve (f : Formula) : Option Bool :=
  (finish (close f)).orElse (fun _ => AffineSubsumption.solve f)

private theorem finish_exact {f : Formula} {b : Bool} (found : finish f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases f with
  | nil => have : b = true := by simpa [finish] using found.symm
           exact iff_of_true this ⟨fun _ => false,rfl⟩
  | cons r rest =>
    exact AffineSubsumption.solve_exact (by simpa [finish] using found)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases fresh : finish (close f) with
  | none => exact AffineSubsumption.solve_exact (by simpa [solve,fresh] using found)
  | some y =>
    have same : y = b := by simpa [solve,fresh] using found
    subst y
    exact (finish_exact fresh).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (old : AffineSubsumption.solve f = some b) :
    solve f = some b := by
  cases fresh : finish (close f) with
  | none => simpa [solve,fresh] using old
  | some y =>
    have same : y = true ↔ b = true :=
      ((finish_exact fresh).trans (close_sat f)).trans (AffineSubsumption.solve_exact old).symm
    cases y <;> cases b <;> simp_all [solve]

private theorem finish_poly : ComputableInPolyTime finish C O :=
  (listIsEmpty' R).ite (const (some true)) AffineSubsumption.solve_poly

theorem solve_poly : ComputableInPolyTime solve C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (finish_poly.comp close_poly) AffineSubsumption.solve_poly

def decision (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve f).getD false

theorem decision_poly : ComputableInPolyTime decision C B :=
  bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput solve_poly (const false))

theorem P_eq_NP_of_total_ternary
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision,decision_poly,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have check := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,check,found] using (solve_exact found).symm
  · have check : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,check]

#print axioms close_fixed
#print axioms close_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
