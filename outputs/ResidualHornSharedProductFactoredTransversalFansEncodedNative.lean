import ResidualHornSharedProductFactoredTransversalFansEncoded
import ResidualHornSharedProductFactoredTransversalFansNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineCoverLeaf (Query)
open AffineRows (encSystem)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny)

set_option maxRecDepth 19000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

def compileEncoded (f : CNF Nat) : Query :=
  if f.isEmpty then source (encode []) else
    (board f ++ [pin (0,false)],(conflicts (marks f)).map deny)

theorem compile_encoded_eq {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    compileEncoded f = compile (f,packed f) := by
  cases f with
  | nil => decide +kernel
  | cons c f =>
    exact (packed_compile shape (List.cons_ne_nil c f)).symm

theorem compile_encoded_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) (a : Assignment) :
    AffineCoverClosure.Holds (compileEncoded f) a ↔ AffineCoverClosure.Holds (source (encode f)) a := by
  rw [compile_encoded_eq shape,← packed_query f]
  exact compile_exact (packed_shape f) a

theorem encoded_removed_count {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    (packed f).length = (compileEncoded f).2.length + (3*f.length+2) := by
  have count (ps : List Entry) : (ps.flatMap packet).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,ih,Nat.mul_succ,Nat.add_comm]; omega
  have marked : (marks f).length = 3*f.length := by simpa [marks] using count f.zipIdx
  have init := congrArg (fun q : Query => q.2.length) (packed_query f)
  simp only [query,source,encode,List.length_map] at init
  rw [compile_encoded_eq shape,packed_compile shape nonempty,init]
  simp [ordinary,marked,Nat.add_assoc,Nat.add_comm]
  omega

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev Q := encPair G (encList G)
private abbrev R := BatchBinary.encRow

theorem compile_encoded_poly : ComputableInPolyTime compileEncoded C Q := by
  let board := listAppend' Transversal.board_poly (const (encOut := G) [pin (0,false)])
  let needed := conflicts_poly.comp marks_poly
  let rest := (map AffineClauseVolume.deny_poly).comp needed
  exact (listIsEmpty' R).ite (const (encOut := Q) (source (encode []))) (board.prod rest)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
