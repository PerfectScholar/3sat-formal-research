import ResidualAffineCoverGroupedSaturationGreatest

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineCoverClosure (Within)
open AffineRelativeBasis (holds_append)
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good encode_sat)

set_option maxRecDepth 13700
set_option maxHeartbeats 4600000

def run (q : Query) : Option Bool := AffineCoverPairClosure.finish (close q)

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then
    run (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f))
  else none

theorem run_exact {q : Query} {bit : Bool} (hit : run q = some bit) :
    bit = true ↔ AffineCoverLeaf.SAT q := by
  unfold run AffineCoverPairClosure.finish at hit
  split at hit
  · rename_i done
    have empty := List.isEmpty_iff.mp done
    have result : XORSAT.solve (close q).1 = bit := Option.some.inj hit
    rw [← result,XORSAT.solve_eq_true_iff]
    constructor
    · rintro ⟨a,on⟩
      exact ⟨a,(close_exact q a).mp (by simp [AffineCoverClosure.Holds,empty,on])⟩
    · rintro ⟨a,solved⟩
      exact ⟨a,((close_exact q a).mpr solved).1⟩
  · contradiction

theorem keeps_grouped_answer {q : Query} {bit : Bool} (old : AffineCoverGrouped.run q = some bit) :
    run q = some bit := by
  let first := AffineCoverPairClosure.close q
  let start := tighten first
  let last := AffineCoverPairClosure.close start
  have lastGeometry := AffineCoverPairClosure.rounds_geometry start start.2.length
  have lastEmpty : last.2 = [] := by
    by_cases done : first.2.isEmpty = true
    · have empty := List.isEmpty_iff.mp done
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d used
      have still : d ∈ first.2 := lastGeometry.2.subset used
      simp [empty] at still
    · have hit : AffineCoverPairClosure.run start = some bit := by
        simpa [AffineCoverGrouped.run,first,start,done] using old
      unfold AffineCoverPairClosure.run AffineCoverPairClosure.finish at hit
      split at hit
      · rename_i empty
        exact List.isEmpty_iff.mp empty
      · contradiction
  have smaller : Within (close q).1 last.1 := close_inside_grouped_pass q
  have empty : (close q).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d used
    have original : d ∈ q.2 := (rounds_geometry q q.2.length).2.subset used
    have live := ((stopped_exact _).mp (close_stops q)).1 d used
    obtain ⟨a,both⟩ := live
    obtain ⟨hit,on⟩ := (holds_append ..).mp both
    have lastOn := smaller a on
    by_cases wasPending : d ∈ first.2
    · have gone : d ∉ last.2 := by simp [lastEmpty]
      exact AffineCoverPairClosure.rounds_removed start start.2.length wasPending gone lastOn hit
    · have startOn : start.1.Holds a := lastGeometry.1 a lastOn
      have firstOn : first.1.Holds a :=
        ((holds_append first.1 (equations first) a).mp startOn).1
      exact AffineCoverPairClosure.rounds_removed q q.2.length original wasPending firstOn hit
  have result : run q = some (XORSAT.solve (close q).1) := by
    simp [run,AffineCoverPairClosure.finish,empty]
  have answer := (run_exact result).trans (AffineCoverGrouped.run_exact old).symm
  rwa [Bool.eq_iff_iff.mpr answer] at result

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) :
    bit = true ↔ f.Satisfiable := by
  unfold runCNF at hit
  split at hit
  · rename_i checked
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp checked
    have good := shift_good shape
    have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨l,used,eq⟩ := support_mem.mp zero
      have marked := List.all_eq_true.mp (good.2 c hc) l used
      simp [eq] at marked
    have models := exists_congr (AffineCoverGuard.Restriction.ScopePair.Shared.compile_exact good.1 nz)
    have origin : AffineCoverLeaf.SAT (AffineCoverGuard.Linear.query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [AffineCoverGuard.Linear.query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (run_exact hit).trans (models.trans origin)
  · contradiction

theorem runCNF_keeps_grouped_answer {f : CNF Nat} {bit : Bool}
    (old : AffineCoverGrouped.runCNF f = some bit) : runCNF f = some bit := by
  unfold AffineCoverGrouped.runCNF at old
  split at old
  · rename_i legal
    simpa [runCNF,legal] using keeps_grouped_answer old
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Saturation

