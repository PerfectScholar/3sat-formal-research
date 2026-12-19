import ResidualRelativeAffineUnion
import ResidualSharedXORTwoSATNative
import ResidualSharedXORPropagationNative

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion (Query encQuery)
open PrivateXORProjection (Loads encLoads)
open AffineClauseLearning (pin pin_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encBoardTerm := encPair encSystem encRow
private abbrev encProbe := encPair encBoardTerm encLit
private abbrev encPairTerms := encPair encSystem (encPair encRow encRow)
private abbrev encEmit := encPair encProbe encRow

private theorem pins_poly : ComputableInPolyTime Propagation.pins encRow encSystem := map pin_poly

private theorem forces_poly : ComputableInPolyTime forces encProbe encBool := by
  let p := fst encBoardTerm encLit
  let l := snd encBoardTerm encLit
  exact AffineWidthTwo.implies_poly.comp ((listAppend' (pins_poly.comp p.snd') p.fst').prod (pin_poly.comp l))

private theorem fixed_poly : ComputableInPolyTime fixed encProbe encBool := by
  let p := fst encBoardTerm encLit
  let v := snd encBoardTerm encLit
  let flip := v.fst'.prod (bool_not.comp v.snd')
  exact bool_or' forces_poly (forces_poly.comp (p.prod flip))

private theorem contained_poly : ComputableInPolyTime contained encPairTerms encBool := by
  let p := fst encPairTerms encLit
  let l := snd encPairTerms encLit
  have arguments := (p.fst'.prod p.snd'.fst').prod l
  exact allWithInput (test := fun (p : Pair) l => forces ((p.1,p.2.1),l)) (snd encSystem (encPair encRow encRow)).snd'
    (forces_poly.comp arguments)

private theorem determines_poly : ComputableInPolyTime determines encPairTerms encBool := by
  let p := fst encPairTerms encLit
  let l := snd encPairTerms encLit
  have arguments := (p.fst'.prod p.snd'.fst').prod l
  exact allWithInput (test := fun (p : Pair) l => fixed ((p.1,p.2.1),l)) (snd encSystem (encPair encRow encRow)).snd'
    (fixed_poly.comp arguments)

private theorem link_poly : ComputableInPolyTime link (encPair encLit encLit) encEqn := by
  let l := fst encLit encLit
  let p := snd encLit encLit
  let support := cons' l.fst' (cons' p.fst' (const ([] : List Nat)))
  exact encAffineEquation_mk_polyTime encNat support (bool_xor.comp (l.snd'.prod p.snd'))

private theorem emit_poly : ComputableInPolyTime emit encEmit encSystem := by
  let p := fst encEmit encLit
  let l := snd encEmit encLit
  have same := forces_poly.comp (p.fst'.fst'.prod l)
  have joined := link_poly.comp (l.prod p.fst'.snd')
  exact mapWithInput (f := fun (p : Emit) l => if forces (p.1.1,l) then pin l else link (l,p.1.2))
    (snd encProbe encRow) (same.ite (pin_poly.comp l) joined)

attribute [local irreducible] forces contained determines emit

theorem pair_poly : ComputableInPolyTime pair encPairTerms (encOption encSystem) := by
  let p := snd encSystem (encPair encRow encRow)
  let base := fst encSystem (encPair encRow encRow)
  let swap := base.prod (p.snd'.prod p.fst')
  let read := fst encPairTerms encLit
  let v := snd encPairTerms encLit
  let right := read.fst'.prod read.snd'.snd'
  have test := bool_not.comp (forces_poly.comp (right.prod v))
  have pivot := findWithInput (test := fun (p : Pair) l => !forces ((p.1,p.2.2),l)) p.fst' test
  have writes := emit_poly.comp ((right.prod v).prod read.snd'.fst')
  have collect := optionMapWithInput (f := fun (p : Pair) l => emit (((p.1,p.2.2),l),p.2.1)) pivot writes
  have cond := bool_and' determines_poly (determines_poly.comp swap)
  let somePins := (optionSome encSystem).comp pins_poly
  exact contained_poly.ite (somePins.comp p.snd')
    ((contained_poly.comp swap).ite (somePins.comp p.fst') (cond.ite collect (const none)))

private abbrev encDispatch := encPair encSystem encCNF

private theorem dispatch_poly : ComputableInPolyTime dispatch encDispatch (encOption encSystem) := by
  let base := fst encSystem encCNF
  let ts := snd encSystem encCNF
  let size := (length_list encRow).comp ts
  let hd := (headD (encA := encRow) (encL := encList encRow) ([] : Term)).comp ts
  let second := listGetDWithInput ts (const 1) ([] : Term)
  have empty : ComputableInPolyTime (fun p : Equations × Binary.Terms => p.2.isEmpty) encDispatch encBool :=
    (decide_eq' size (const 0)).of_enc_eq (fun ⟨_,ts⟩ => by cases ts <;> rfl)
  have one := (optionSome encSystem).comp (pins_poly.comp hd)
  have two := pair_poly.comp (base.prod (hd.prod second))
  exact empty.ite (const (some ([⟨[],true⟩] : Equations))) ((decide_eq' size (const 1)).ite one
    ((decide_eq' size (const 2)).ite two (const none)))

theorem convert_poly : ComputableInPolyTime convert (encPair encSystem encLoads) (encOption encSystem) :=
  dispatch_poly.comp ((fst encSystem encLoads).prod Binary.live_poly)

private theorem ready_poly : ComputableInPolyTime ready encState encBool := by
  let p := fst encState encLoads
  let f := snd encState encLoads
  have run := convert_poly.comp (p.fst'.fst'.prod f)
  exact allWithInput (test := fun (s : State) (f : Loads) => (convert (s.1.1,f)).isSome)
    (snd encQuery encFactors) (optionIsSome run)

private theorem joined_poly : ComputableInPolyTime joined encState encQuery := by
  let q := fst encQuery encFactors
  let p := fst encState encLoads
  let f := snd encState encLoads
  have run := convert_poly.comp (p.fst'.fst'.prod f)
  have emitOne := optionGetDWithInput run (const ([] : Equations))
  have more := flatMapWithInput (f := fun (s : State) (f : Loads) => (convert (s.1.1,f)).getD [])
    (snd encQuery encFactors) emitOne
  exact (listAppend' more q.fst').prod q.snd'

theorem decideJoined_poly : ComputableInPolyTime decideJoined encState (encOption encBool) :=
  ready_poly.ite (AffineClauseVolume.solve_poly.comp joined_poly) (const none)

def solve (s : State) : Option Bool := decideJoined (Propagation.strengthen s)

theorem solve_exact {s : State} {b : Bool} (got : solve s = some b) : b = true ↔ Satisfiable s :=
  (decideJoined_exact got).trans (exists_congr (Propagation.strengthen_exact s))

theorem solve_poly : ComputableInPolyTime solve encState (encOption encBool) :=
  decideJoined_poly.comp Propagation.strengthen_poly

def solveQuery (q : Query) : Option Bool := solve (SharedXORFactors.normalize q)

theorem solveQuery_exact {q : Query} {b : Bool} (got : solveQuery q = some b) : b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact got).trans (normalize_sat q)

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery (encOption encBool) :=
  solve_poly.comp SharedXORFactors.normalize_poly

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.pair_poly
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.solveQuery_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.solveQuery_poly
