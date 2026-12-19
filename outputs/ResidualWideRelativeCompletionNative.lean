import ResidualWideRelativeCompletion

namespace CanonicalResidual.WideRelativeCompletion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open SameScopeTrim (Names Table Words value)
open ScopeConsistency (Word)
open PhaseJoin
open PhaseJoin.AffineRows (encEqn encSystem)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev I := encPair T Ws
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encList R
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev M := encPair G C
private abbrev K := encPair M (encPair Ns W)
private abbrev J := encPair K E
private abbrev O := encOption M

set_option maxHeartbeats 1800000

private theorem pins_poly : ComputableInPolyTime (fun p : Names × Word => pins p.1 p.2) (encPair Ns W) R :=
  mapWithInput (f := fun (q : Names × Word) v => (v,value q.1 q.2 v)) (fst Ns W)
    ((snd (encPair Ns W) N).prod SameScopeTrim.value_poly)

theorem binary_poly : ComputableInPolyTime binary T C := by
  let input := fst T W
  let word := snd T W
  let build := pins_poly.comp (input.fst'.prod word)
  let all := mapWithInput (f := fun (q : Table) w => pins q.1 w) (snd Ns Ws) build
  exact BinarySummary.hull_poly.comp ((fst Ns Ws).prod all)

theorem affine_poly : ComputableInPolyTime affine T G := by
  let one := cons' (id' (encIn := T)) (const (encOut := encList T) [])
  exact EvenExport.exportEven_poly.comp (ScopeAffineSamples.board_poly.comp one)

theorem candidate_poly : ComputableInPolyTime candidate T M := affine_poly.prod binary_poly

theorem check_poly : ComputableInPolyTime (fun p : State × Names × Word => check p.1 p.2.1 p.2.2) K B := by
  let a := SameScopeTrim.value_poly.comp (((fst K N).snd').prod (snd K N))
  have frame : ComputableInPolyTime (fun p : State × Names × Word => p.1.2.eval (value p.2.1 p.2.2)) K B :=
    CNF.computableInPolyTime_eval ((fst M (encPair Ns W)).snd') a
  let equation := snd K E
  let rhs := encAffineEquation_rhs_polyTime encNat equation
  let vars := encAffineEquation_vars_polyTime encNat equation
  let input := fst J N
  let v := snd J N
  let lookup := SameScopeTrim.value_poly.comp (input.fst'.snd'.prod v)
  let word := mapToBitsWithInput
    (f := fun (p : (State × Names × Word) × AffineEquation Nat) v => value p.1.2.1 p.1.2.2 v) vars lookup
  have ok : ComputableInPolyTime (fun (q : (State × Names × Word) × AffineEquation Nat) =>
      decide (q.2.Holds (value q.1.2.1 q.1.2.2))) J B :=
    decide_eq' (XORSAT.computableInPolyTime_sum.comp word) rhs
  have parity : ComputableInPolyTime (fun q : State × Names × Word => AffineRows.test q.1.1 (value q.2.1 q.2.2)) K B := by
    unfold AffineRows.test
    exact allWithInput (test := fun (q : State × Names × Word) e => decide (e.Holds (value q.2.1 q.2.2)))
      (fst M (encPair Ns W)).fst' ok
  exact bool_and' parity frame

theorem compile_poly : ComputableInPolyTime compile I O := by
  let D := encPair M (encPair Ns Ws)
  let fields := fst D W
  let w := snd D W
  let run := check_poly.comp (fields.fst'.prod (fields.snd'.fst'.prod w))
  let all := allWithInput (test := fun (q : State × Names × Words) w => !(check q.1 q.2.1 w))
    (snd M (encPair Ns Ws)).snd' (bool_not.comp run)
  let prepared := (candidate_poly.comp (fst T Ws)).prod ((fst T Ws).fst'.prod (snd T Ws))
  let yes := (optionSome M).comp (fst M (encPair Ns Ws))
  exact ((all.ite yes (const (encOut := O) none)).comp prepared).of_enc_eq (fun _ => rfl)

end CanonicalResidual.WideRelativeCompletion

