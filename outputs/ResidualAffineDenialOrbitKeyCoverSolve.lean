import ResidualAffineDenialOrbitKeyCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (encSystem)
open AffineCoverLeaf (Query SAT)

set_option maxRecDepth 22000
set_option maxHeartbeats 4600000
attribute [local irreducible] ComputableInPolyTime

def close (q : Query) : Query := PeriodQuotient.Reclassify.closeUsing shrink q

def run (q : Query) : Option Bool := PeriodQuotient.Reclassify.runUsing shrink q

def finish (q : Query) : Option Bool := (run q).orElse fun _ => PeriodQuotient.Reclassify.finish q

theorem close_fixed (q : Query) : ¬ (shrink (close q)).2.length < (close q).2.length :=
  PeriodQuotient.Reclassify.closeUsing_fixed shrink q

theorem close_no_cross_cover (q : Query) {t u : Table}
    (ht : t ∈ OrderedOverlap.compileBanks (close q)) (hu : u ∈ OrderedOverlap.compileBanks (close q))
    (distinct : t ≠ u) {w : Word} (hw : w ∈ t.2) (live : XORSAT.Satisfiable (close q).1) :
    ¬ ∀ a : Assignment, (close q).1.Holds a → signature t.1 a = w → signature u.1 a ∈ u.2 :=
  fixed_no_cross_cover (close_fixed q) ht hu distinct hw live

theorem close_no_period (q : Query) {t : Table} (ht : t ∈ OrderedOverlap.compileBanks (close q))
    (nonempty : t.2 ≠ []) {v : Word} :
    ¬ PeriodQuotient.Period t.1.length t.2 v :=
  fixed_no_period (close_fixed q) ht nonempty

theorem close_exact (q : Query) : SAT (close q) ↔ SAT q :=
  PeriodQuotient.Reclassify.closeUsing_exact shrink_sat (fun _ _ => shrink_scope) q

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q :=
  PeriodQuotient.Reclassify.runUsing_exact shrink_sat (fun _ _ => shrink_scope) hit

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases h : run q with
  | none => exact PeriodQuotient.Reclassify.finish_exact (by simpa [finish,h] using hit)
  | some k => exact run_exact (h.trans (by simpa [finish,h] using hit))

theorem finish_retains {q : Query} {b : Bool}
    (old : PeriodQuotient.Reclassify.finish q = some b) : finish q = some b := by
  cases h : run q with
  | none => simpa [finish,h] using old
  | some k =>
    have same : k = true ↔ b = true :=
      (run_exact h).trans (PeriodQuotient.Reclassify.finish_exact old).symm
    have eq : k = b := by cases k <;> cases b <;> simp_all
    simp [finish,h,eq]

private abbrev Q := encPair encSystem (encList encSystem)
private abbrev B := encBool
private abbrev O := encOption B

theorem close_poly : ComputableInPolyTime close Q Q :=
  PeriodQuotient.Reclassify.closeUsing_poly shrink_poly (fun _ => rfl) (fun _ _ => shrink_width)

theorem run_poly : ComputableInPolyTime run Q O :=
  PeriodQuotient.Reclassify.runUsing_poly shrink_poly (fun _ => rfl) (fun _ _ => shrink_width)

attribute [local irreducible] run PeriodQuotient.Reclassify.finish in
theorem finish_poly : ComputableInPolyTime finish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) run_poly
    PeriodQuotient.Reclassify.finish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold finish; cases run q <;> rfl

#print axioms close_no_cross_cover
#print axioms close_no_period
#print axioms close_exact
#print axioms finish_exact
#print axioms finish_retains
#print axioms close_poly
#print axioms finish_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover
