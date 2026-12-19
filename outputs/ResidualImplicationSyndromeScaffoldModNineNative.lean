import ModNineDenseNative
import ResidualImplicationSyndromeScaffoldModNine
import ResidualImplicationSyndromeScaffoldTriangleRefoldNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple)
open ModNineDense (E encElem encWord encRow encInput)

set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev X := encElem
private abbrev C := encCNF
private abbrev T := encPair N (encPair N N)
private abbrev Ts := encList T

private theorem coeff_poly : ComputableInPolyTime (fun p : Triple × Nat => coeff p.1 p.2) (encPair T N) X := by
  let t := fst T N
  let v := snd T N
  let slot {f : Triple × Nat → Nat} (x : ComputableInPolyTime f (encPair T N) N) :=
    (beq x v).ite' (const (encOut := X) 1) (const (encOut := X) 0)
  let add : ComputableInPolyTime (fun p : E × E => p.1 + p.2) (encPair X X) X :=
    ComputableInPolyTime.of_finite _
  let first := add.comp ((slot t.fst').prod (slot t.snd'.fst'))
  exact (add.comp (first.prod (slot t.snd'.snd'))).of_enc_eq (fun _ => by simp [coeff,oneAt,Function.comp_apply])

private theorem row_poly : ComputableInPolyTime (fun p : List Nat × Triple =>
    (⟨p.1.map (coeff p.2),[],1⟩ : ModNineDense.Row)) (encPair V T) encRow := by
  let inRow := encPair V T
  let test := coeff_poly.comp ((fst inRow N).snd'.prod (snd inRow N))
  let values := mapWithInput (f := fun (p : List Nat × Triple) v => coeff p.2 v) (fst V T) test
  exact ModNineDense.rowMk_poly.comp
    (values.prod ((const (encOut := encWord) []).prod (const (encOut := X) 1)))

theorem compile9_poly : ComputableInPolyTime compile9 Ts encInput := by
  let query := encPair V Ts
  let row := row_poly.comp ((fst query T).fst'.prod (snd query T))
  let rows := mapWithInput (f := fun (p : List Nat × List Triple) t =>
    (⟨p.1.map (coeff t),[],1⟩ : ModNineDense.Row)) (snd V Ts) row
  let width := (length_list N).comp (fst V Ts)
  exact (ModNineDense.inputMk_poly.comp (width.prod rows)).comp
    (collectColumns_poly.prod (id' (encIn := Ts)))

theorem compatible9_poly : ComputableInPolyTime compatible9 Ts B :=
  ModNineDense.decide_poly.comp compile9_poly

theorem reject_poly : ComputableInPolyTime reject C B :=
  bool_not.comp (compatible9_poly.comp recover_poly)

theorem fallback_poly (k cap : Nat) : ComputableInPolyTime (fallback k cap) C O :=
  reject_poly.ite' (const (some false)) (Differences.ZeroSums.decideCNF_poly k cap)

theorem finish_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => finish k cap p.1 p.2) (encPair C C) O :=
  (reject_poly.comp (snd C C)).ite' (const (some false)) (TriangleCell.Refold.finish_poly k cap)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C O :=
  optionElimWithInput (body := finish k cap) TriangleCell.Refold.rawFold_poly (fallback_poly k cap) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine
