import ResidualHornSharedProductFactoredTransversalTriangleForestCycle
import ResidualHornSharedProductFactoredTransversalTriangleForestScheduleNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encPlan
private abbrev Ns := encList N
private abbrev R := BatchBinary.encRow
private abbrev O := encOption B
private abbrev P := encPair N S
private abbrev Arg := encPair C P

private theorem candidates_poly : ComputableInPolyTime candidates C Ns := by
  let count := unary_succ.comp (length_list R)
  exact ((map unary_to_binary).comp (unary_range' count)).of_enc_eq
    (fun _ => by simp [candidates])

private theorem source_schedule_poly :
    ComputableInPolyTime (fun p : CNF Nat × Scope => sourceSchedule p.1 p.2)
      (encPair C Ns) (encOption S) :=
  schedule_poly.comp ((group_edges_poly.comp (source_graph_poly.comp (fst C Ns))).prod (snd C Ns))

private theorem offer_pivot_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => offerPivot p.1 p.2) (encPair C N) (encOption P) := by
  let f := fst C N
  let v := snd C N
  let pending := without_poly.comp ((candidates_poly.comp f).prod v)
  let plan := source_schedule_poly.comp (f.prod pending)
  exact optionMapWithInput (f := fun (p : CNF Nat × Nat) s => (p.2,s))
    plan ((fst (encPair C N) S).snd'.prod (snd (encPair C N) S))

theorem find_pivot_poly : ComputableInPolyTime findPivot C (encOption P) :=
  findSome_poly candidates_poly offer_pivot_poly

private theorem branch_poly (j : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Plan) => decideSource p.1 p.2.2 (patch p.2.1 j []))
      Arg O := by
  let v := (snd C P).fst'
  let pin (k : Nat) := ((slot_binary_poly k).comp v).prod (const (encOut := B) (j == k))
  let pins := cons' (pin 0) (cons' (pin 1) (cons' (pin 2) (const (encOut := R) [])))
  exact decide_source_poly.comp (((fst C P).prod (snd C P).snd').prod pins)

private theorem bind_poly {X Y Z : Type} {eX : X ↪ List Bool} {eY : Y ↪ List Bool} {eZ : Z ↪ List Bool}
    {first : X → Option Y} {next : X → Y → Option Z}
    (a : ComputableInPolyTime first eX (encOption eY))
    (b : ComputableInPolyTime (fun p : X × Y => next p.1 p.2) (encPair eX eY) (encOption eZ)) :
    ComputableInPolyTime (fun p => (first p).bind (next p)) eX (encOption eZ) :=
  (optionElimWithInput (body := next) a (const none) b).of_enc_eq (fun p => by cases first p <;> rfl)

private theorem branches_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Plan) => branches p.1 p.2.1 p.2.2) Arg O := by
  let A := encPair Arg B
  let t := fst A B
  let afterTwo := optionMapWithInput (f := fun (p : ((CNF Nat × (Nat × Plan)) × Bool) × Bool) c =>
      p.1.2 || p.2 || c)
    ((branch_poly 2).comp t.fst')
    (bool_or' (bool_or' (fst (encPair A B) B).fst'.snd' (fst (encPair A B) B).snd') (snd (encPair A B) B))
  let afterOne := bind_poly (next := fun (p : (CNF Nat × (Nat × Plan)) × Bool) b =>
      (decideSource p.1.1 p.1.2.2 (patch p.1.2.1 2 [])).map fun c => p.2 || b || c)
    ((branch_poly 1).comp (fst Arg B)) afterTwo
  exact bind_poly (next := fun (p : CNF Nat × (Nat × Plan)) a =>
      (decideSource p.1 p.2.2 (patch p.2.1 1 [])).bind fun b =>
        (decideSource p.1 p.2.2 (patch p.2.1 2 [])).map fun c => a || b || c)
    (branch_poly 0) afterOne

theorem solve_poly : ComputableInPolyTime solve C O := by
  let order := source_schedule_poly.comp ((id' (encIn := C)).prod candidates_poly)
  let cyclic := bind_poly (next := fun (f : CNF Nat) (p : Nat × Plan) => branches f p.1 p.2)
    find_pivot_poly branches_poly
  let direct := decide_source_poly.comp ((id' (encIn := encPair C S)).prod (const (encOut := R) []))
  exact optionElimWithInput (body := fun (f : CNF Nat) s => decideSource f s [])
    order cyclic direct

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule
