import ResidualNAEGuardQuotient
import ResidualNAESelectorMotifEntry

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NAEMotif (neg sameRow)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing (encForm)

set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev I := encPair F N
private abbrev K := encList N
private abbrev J := encPair N L
private abbrev P := encList J
private abbrev O := GuardImplicationTable.encOracle

theorem suitable_poly : ComputableInPolyTime (fun q : Input × Clause Nat => suitable q.1 q.2)
    (encPair I R) B := by
  let base := encPair I R
  let f := (fst I R).fst'
  let row := snd I R
  let lengthOk := unary_le' ((length_list L).comp row) (const (encOut := encUnary) 3)
  let touched := anyWithInput (test := fun (q : Input × Clause Nat) l => l.1 == q.1.2) row
    (beq (snd base L).fst' (fst base L).fst'.snd')
  let query := (fst base R).snd'
  let matched := NAEMotif.sameRow_poly.comp ((snd base R).prod ((ComputableInPolyTime.map NAEMotif.neg_poly).comp query))
  let containsMate := anyWithInput (test := fun (q : Input × Clause Nat) s =>
      sameRow s (q.2.map neg)) f matched
  exact bool_and' (bool_and' lengthOk touched) containsMate

theorem paired_poly : ComputableInPolyTime paired I F :=
  filterWithInput (test := suitable) (fst F N) suitable_poly

theorem board_poly : ComputableInPolyTime board I F := by
  let v := snd F N
  let restrict := TwoTerminal.restrict_poly.comp (paired_poly.prod (v.prod (const true)))
  exact cons' (cons' (v.prod (const true)) (const (encOut := R) [])) restrict

private theorem equalRows_poly : ComputableInPolyTime equalRows J F := by
  let x := fst N L
  let y := snd N L
  let row (b : Bool) {sign : Pair → Bool} (bit : ComputableInPolyTime sign J B) :=
    cons' (x.prod (const (encOut := B) b)) (cons' (y.fst'.prod bit) (const (encOut := R) []))
  exact cons' (row false (bool_not.comp y.snd')) (cons' (row true y.snd') (const []))

theorem planWith_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × List Nat => planWith p.1 p.2) (encPair O K) P :=
  mapWithInput (f := fun (p : GuardImplicationTable.Oracle × List Nat) x => (x,SignedQuotient.choose p.1 p.2 x))
    (snd O K) ((snd (encPair O K) N).prod SignedQuotient.choose_poly)

private theorem keys_poly : ComputableInPolyTime (fun b => Projected.keys (state b)) F K :=
  Projected.keys_poly.comp (id'.prod (const (encOut := encForm) []))

theorem learned_poly : ComputableInPolyTime learned I F := by
  let a := fst O K
  let rows := flatMapWithInput (f := fun (_ : Plan) p => equalRows p) id' (equalRows_poly.comp (snd P J))
  let out := a.fst'.ite (const (encOut := F) [[]]) (rows.comp planWith_poly)
  exact out.comp ((GuardImplicationTable.build_poly.prod keys_poly).comp board_poly)

theorem aggregate_poly : ComputableInPolyTime aggregate F F :=
  flatMapWithInput (f := fun f v => learned (f,v)) (CNF.computableInPolyTime_distinctVars N) learned_poly

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let frame := encPair F F
  let b := snd F F
  let knowledge := ((GuardImplicationTable.build_poly.prod keys_poly).comp b)
  let answer := (snd frame (encPair O K)).fst'.fst'
  let plan := planWith_poly.comp (snd frame (encPair O K))
  let f := (fst frame (encPair O K)).fst'
  let run := answer.ite (const (encOut := F) [[]]) (SignedQuotient.contract_poly.comp (plan.prod f))
  exact run.comp ((id'.prod knowledge).comp (id'.prod aggregate_poly))

def solve (f : CNF Nat) : Option Bool := NAEMotif.solve (reduce f)

theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  (NAEMotif.solve_exact found).trans (reduce_sat f)

attribute [local irreducible] NAEMotif.solve reduce in
theorem solve_poly : ComputableInPolyTime solve F (encOption B) := by
  unfold solve
  exact NAEMotif.solve_poly.comp reduce_poly

end CanonicalResidual.LiteralSelector.NAEGuardQuotient
