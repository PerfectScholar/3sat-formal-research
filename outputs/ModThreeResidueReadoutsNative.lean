import ModThreeResidueReadouts
import ModThreeResiduePairsNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ResiduePairs (Ban State encEntry encBan encState)
open ParallelPivot (Table lookup)

private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
private abbrev W := encWord
private abbrev R := encBan
private abbrev S := encState
private abbrev D := encPair B (encPair B B)
abbrev encInput := encPair (encList W) S
private abbrev Q := encInput
private abbrev J := encPair Q N

set_option maxHeartbeats 2200000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

theorem reachable_poly : ComputableInPolyTime reachable W D := by
  have op : ComputableInPolyTime (fun p : Table × F => add p.2 p.1) (encPair D E) D := .of_finite _
  let args := encPair W D
  have constSize (x : Table) : (D x).length = (D first).length := by
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  have loop : ComputableInPolyTime (fun cs : List F => cs.reverse.foldl (fun t c => add c t) first) W D := by
    refine foldlWithInput_of_bounded_growth (encA := E) (encL := W) (encB := D)
      (list := List.reverse) (step := fun (_ : List F) t c => add c t) (const first)
      ⟨listReverse E,op.comp (((fst args E).snd').prod (snd args E)),inferInstance,inferInstance⟩
      (growth := fun _ => 0) ⟨.const 0,?_⟩
    intro _ t c _
    rw [constSize (add c t),constSize t]
    exact Nat.le_refl _
  exact loop.of_enc_eq (fun cs => by simp [reachable])

private theorem block_poly :
    ComputableInPolyTime (fun p : Input × Nat => block p.1 p.2) J W :=
  listGetD_binary [] ((fst Q N).fst') (snd Q N)

private theorem holes_poly : ComputableInPolyTime holes R S := by
  let left := fst encEntry encEntry
  let right := snd encEntry encEntry
  have shift : ComputableInPolyTime (fun c : F => c-1) E E := .of_finite _
  let prevLeft := left.fst'.prod (shift.comp left.snd')
  let prevRight := right.fst'.prod (shift.comp right.snd')
  exact cons' (left.prod prevRight) (cons' (prevLeft.prod right) (const []))

private theorem unsupported_poly :
    ComputableInPolyTime (fun p : Input × Nat => unsupported p.1 p.2) J S := by
  let I := encPair N D
  let p := fst I E
  let c := snd I E
  have off : ComputableInPolyTime (fun p : Table × F => !lookup p.1 p.2) (encPair D E) B := .of_finite _
  let invalid := filterWithInput (test := fun (p : Nat × Table) c => !lookup p.2 c)
    (const (encOut := W) PlanePivot.residues) (off.comp (p.snd'.prod c))
  let unary := p.fst'.prod c
  let bans := mapWithInput (f := fun (p : Nat × Table) c => ((p.1,c),(p.1,c))) invalid (unary.prod unary)
  exact bans.comp ((snd Q N).prod (reachable_poly.comp block_poly))

theorem board_poly : ComputableInPolyTime board Q S := by
  let names := ResiduePairs.names_poly.comp (snd (encList W) S)
  let pads := flatMapWithInput (f := fun (q : Input) v => unsupported q v) names unsupported_poly
  let projected := flatMapWithInput (f := fun (_ : Input) e => holes e) (snd (encList W) S)
    (holes_poly.comp (snd Q R))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly R).comp (listAppend' pads projected)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) :=
  ResiduePairs.solve_poly.comp board_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts
