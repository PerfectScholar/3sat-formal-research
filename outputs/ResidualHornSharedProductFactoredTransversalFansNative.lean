import ResidualHornSharedProductFactoredTransversalFansScan
import ResidualHornSharedProductFactoredTransversalNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open AffineClauseVolume (deny)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Ed := encPair N N
private abbrev Gr := encList Ed
private abbrev H := encPair C Gr
private abbrev Ns := encList N
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev A := encPair Gr Ed
private abbrev GU := encPair Gr N
private abbrev T := encPair GU U
private abbrev HN := encPair H N

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) U N :=
  binary_add' (binary_mul' (const (encOut := N) 3) unary_to_binary) (const j)

theorem adjacent_poly : ComputableInPolyTime (fun z : Graph × (Nat × Nat) => adjacent z.1 z.2.1 z.2.2) A B := by
  let es := fst Gr Ed
  let args := snd Gr Ed
  exact bool_or' (contains es args) (contains es (args.snd'.prod args.fst'))

theorem tests_poly :
    ComputableInPolyTime (fun z : (Graph × Nat) × Nat => tests z.1.1 z.1.2 z.2) T B := by
  let p := fst GU U
  let i := snd GU U
  let pos (j : Nat) := (slot_poly j).comp i
  let adj (j : Nat) := adjacent_poly.comp (p.fst'.prod (p.snd'.prod (pos j)))
  let diff (j : Nat) := bool_not.comp (beq p.snd' (pos j))
  let ext := bool_and' (bool_and' (diff 0) (diff 1)) (diff 2)
  exact bool_and' (bool_and' (bool_and' ext (adj 0)) (adj 1)) (adj 2)

theorem detects_poly : ComputableInPolyTime (fun z : Input × Nat => detects z.1 z.2) HN B := by
  let f := (fst H N).fst'
  let positions := unary_range' (unary_succ.comp ((length_list R).comp f))
  let gu := ((fst H N).snd').prod (snd H N)
  exact anyWithInput (test := fun (p : Input × Nat) i => tests p.1.2 p.2 i)
    positions (tests_poly.comp ((gu.comp (fst HN U)).prod (snd HN U)))

theorem centres_poly : ComputableInPolyTime centres H Ns := by
  let count := unary_mul' (const (encOut := U) 3) (unary_succ.comp ((length_list R).comp (fst C Gr)))
  have positions : ComputableInPolyTime (fun p : Input => List.range (3*(p.1.length+1))) H Ns :=
    ((map unary_to_binary).comp (unary_range' count)).of_enc_eq (fun _ => by simp [Function.comp_def])
  exact filterWithInput (test := detects) positions detects_poly

theorem compile_poly : ComputableInPolyTime compile H Q := by
  let centre := centres_poly
  let rule := AffineClauseLearning.pin_poly.comp ((id' (encIn := N)).prod (const (encOut := B) false))
  let fixed := (map rule).comp centre
  let domain := listAppend' (Transversal.board_poly.comp (fst C Gr)) fixed
  let hit := centre.comp (fst H Ed)
  let endpoint := snd H Ed
  let retained := filterWithInput (test := fun (p : Input) e => keep (centres p) e) (snd C Gr)
    (bool_and' (bool_not.comp (contains hit endpoint.fst')) (bool_not.comp (contains hit endpoint.snd')))
  let q := AffineClauseLearning.pin_poly
  let first := q.comp ((fst N N).prod (const (encOut := B) true))
  let second := q.comp ((snd N N).prod (const (encOut := B) true))
  let denial := cons' first (cons' second (const (encOut := G) []))
  exact domain.prod ((map denial).comp retained)

theorem solve_poly : ComputableInPolyTime solve H (encOption B) :=
  AffineCoverPairClosure.run_poly.comp compile_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
