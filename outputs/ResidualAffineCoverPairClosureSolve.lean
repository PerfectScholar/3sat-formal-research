import ResidualAffineCoverPairClosureNative

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations encSystem)
open AffineCoverGuard.Restriction (rank encoded_rank_three findUnion)
open AffineCoverGuard.Linear (pattern patch patch_relative make_pins)
open DistinctSupports (support support_mem)
open AffineCoverLeaf (Query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift_good)

private abbrev familyEncode :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

set_option maxRecDepth 13500
set_option maxHeartbeats 3800000
attribute [local irreducible] ComputableInPolyTime

def finish (q : Query) : Option Bool :=
  if q.2.isEmpty then some (XORSAT.solve q.1) else none

def run (q : Query) : Option Bool := finish (close q)

theorem run_exact {q : Query} {bit : Bool} (hit : run q = some bit) :
    bit = true ↔ AffineCoverLeaf.SAT q := by
  simp only [run,finish] at hit
  split at hit
  · rename_i done
    have empty := List.isEmpty_iff.mp done
    have yes : XORSAT.solve (close q).1 = bit := Option.some.inj hit
    rw [← yes,XORSAT.solve_eq_true_iff]
    constructor
    · rintro ⟨a,on⟩
      exact ⟨a,(close_exact q a).mp (by simp [AffineCoverClosure.Holds,empty,on])⟩
    · rintro ⟨a,on⟩
      exact ⟨a,((close_exact q a).mpr on).1⟩
  · contradiction

private abbrev Q := encPair encSystem (encList encSystem)
private abbrev O := encOption encBool

theorem run_poly : ComputableInPolyTime run Q O := by
  let empty := (listIsEmpty' encSystem).comp (snd encSystem (encList encSystem))
  let consistent := XORSAT.computableInPolyTime_solve.comp (fst encSystem (encList encSystem))
  exact (empty.ite ((optionSome encBool).comp consistent) (const none)).comp close_poly

theorem encoded_stopped {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Stopped ([],familyEncode f) := by
  have live (d : Equations) (used : d ∈ familyEncode f) : XORSAT.Satisfiable (d ++ []) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    have good := shift_good shape
    have nz : 0 ∉ support c := by
      intro zero
      obtain ⟨l,hl,eq⟩ := support_mem.mp zero
      have check := List.all_eq_true.mp (good.2 c hc) l hl
      simp [eq] at check
    let a : Assignment := patch (support c) (pattern c) (fun _ => false)
    have on := (make_pins (good.1 c hc) a).mpr (fun v hv => by simp [a,patch_relative nz,hv])
    exact ⟨a,by simpa using on⟩
  refine ⟨(AffineCoverClosure.no_pick _).mpr ?_,(no_pair _).mpr ?_⟩
  · intro d used
    have three := encoded_rank_three shape used
    exact ⟨live d used,by change 1 < rank [] d; omega⟩
  · intro c hc d hd
    change findUnion ([],(c,d)) = none
    cases hit : findUnion ([],(c,d)) with
    | none => rfl
    | some e =>
      have two := (AffineCoverGuard.Restriction.findUnion_exact hit).1.2.2.1
      change rank [] c = 2 at two
      rw [encoded_rank_three shape hc] at two
      contradiction

theorem run_encoded_nonempty {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    run ([],familyEncode f) = none := by
  let q : Query := ([],familyEncode f)
  have stop : Stopped q := encoded_stopped shape
  have fixed : step q = q := by simp [step,stop.1,stop.2]
  have closed : close q = q := Function.iterate_fixed fixed q.2.length
  have pending : q.2 ≠ [] := by
    intro empty
    apply nonempty
    cases f with
    | nil => rfl
    | cons c rest => change _ :: _ = [] at empty; contradiction
  change finish (close q) = none
  rw [closed]
  simp [finish,List.isEmpty_iff,pending]

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure

