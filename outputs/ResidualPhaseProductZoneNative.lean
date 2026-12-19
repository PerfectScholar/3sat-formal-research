import ResidualPhaseProductZoneDecision
import ResidualPhaseComponentWidthNative
import ResidualPhaseSharedProductNative

namespace CanonicalResidual.ProjectionWidth.ProductZone

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open SharedProduct (Prepared short)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair encCNF F
private abbrev V := encList encNat
private abbrev E := encPair V F
private abbrev B := encList E
private abbrev A := encOption encBool
private abbrev K := encPair B R

set_option maxHeartbeats 900000

private theorem short_poly : ComputableInPolyTime short D encCNF :=
  listAppend' (fst encCNF F) (snd encCNF F).fst'

private theorem slice_poly :
    ComputableInPolyTime (fun q : Prepared × List Nat => slice q.1 q.2) (encPair D V) E := by
  let d := fst D V
  let s := snd D V
  have c := TwoTerminal.localRows_poly.comp (d.fst'.prod s)
  have t := TwoTerminal.localRows_poly.comp (d.snd'.fst'.prod s)
  exact s.prod (c.prod t)

theorem board_poly : ComputableInPolyTime board D B :=
  mapWithInput (f := slice) (Component.zones_poly.comp short_poly) slice_poly

private theorem entryFor_poly :
    ComputableInPolyTime (fun q : Board × Literal Nat => entryFor q.1 q.2) (encPair B L) E := by
  let P := encPair B L
  have selected := findWithInput (test := fun (q : Board × Literal Nat) e => e.1.contains q.2.1)
    (fst B L) (contains (snd P E).fst' (fst P E).snd'.fst')
  exact optionGetDWithInput selected (const ([],([],[])))

private theorem retained_poly :
    ComputableInPolyTime (fun e : Entry => !e.1.isEmpty) E encBool := by
  have test := bool_not.comp (beq (fst V F) (const []))
  exact test.of_enc_eq (by rintro ⟨s,rest⟩; cases s <;> rfl)

theorem affected_poly :
    ComputableInPolyTime (fun q : Board × Clause Nat => affected q.1 q.2) K B := by
  have picked := mapWithInput (f := fun (q : Board × Clause Nat) l => entryFor q.1 l)
    (snd B R) (entryFor_poly.comp ((fst K L).fst'.prod (snd K L)))
  exact (AutarkyProfile.dedup_poly E).comp ((filter retained_poly).comp picked)

private theorem localTarget_poly :
    ComputableInPolyTime (fun q : Entry × Clause Nat => localTarget q.1 q.2) (encPair E R) R := by
  let P := encPair E R
  exact filterWithInput (test := fun (q : Entry × Clause Nat) l => q.1.1.contains l.1)
    (snd E R) (contains (fst P L).fst'.fst' (snd P L).fst')

private theorem localProbe_poly :
    ComputableInPolyTime (fun q : Clause Nat × Entry => localProbe q.1 q.2) (encPair R E) A := by
  let e := snd R E
  let r := fst R E
  exact SharedProduct.probe_poly.comp
    (e.snd'.prod (localTarget_poly.comp (e.prod r)))

private theorem localAnswers_poly :
    ComputableInPolyTime (fun q : Board × Clause Nat => localAnswers q.1 q.2) K (encList A) :=
  mapWithInput (f := fun (q : Board × Clause Nat) e => localProbe q.2 e)
    affected_poly (localProbe_poly.comp ((fst K E).snd'.prod (snd K E)))

private theorem chooseAnswer_poly (b : Bool) :
    ComputableInPolyTime (chooseAnswer b) (encList A) A :=
  (contains id' (const (some b))).ite (const (some b))
    ((contains id' (const (none : Option Bool))).ite (const none) (const (some (!b))))

theorem probeBoard_poly : ComputableInPolyTime (fun q : Board × Clause Nat => probeBoard q.1 q.2) K A :=
  (Unate.consistent_poly.comp (snd B R)).ite ((chooseAnswer_poly true).comp localAnswers_poly)
    (const (some true))

private theorem runBoard_poly :
    ComputableInPolyTime (fun q : Board × CNF Nat => runBoard q.1 q.2) (encPair B encCNF) A := by
  let P := encPair B encCNF
  have tests := mapWithInput (f := fun (q : Board × CNF Nat) r => probeBoard q.1 r)
    (snd B encCNF) (probeBoard_poly.comp ((fst P R).fst'.prod (snd P R)))
  exact (chooseAnswer_poly false).comp tests

theorem run_poly : ComputableInPolyTime run D A := by
  have input : ComputableInPolyTime (fun d : Prepared => (board d,d.2.2)) D (encPair B encCNF) :=
    board_poly.prod (snd encCNF F).snd'
  exact (runBoard_poly.comp input).of_enc_eq (fun _ => rfl)

private theorem binary_poly : ComputableInPolyTime Mixed.binary F encBool := by
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))

theorem solvable_poly : ComputableInPolyTime solvable F encBool :=
  bool_or' (TwoSAT.computableInPolyTime_solve.comp (fst encCNF encCNF))
    (TwoSAT.computableInPolyTime_solve.comp (snd encCNF encCNF))

private theorem prepareInput_poly :
    ComputableInPolyTime (fun p : Phases => SharedProduct.prepare (Implicate.pair p)) F D :=
  SharedProduct.prepare_poly.comp Implicate.pair_poly

theorem recognize_poly : ComputableInPolyTime recognize F A :=
  binary_poly.ite (solvable_poly.ite (run_poly.comp prepareInput_poly) (const (some true))) (const none)

private theorem emit_poly : ComputableInPolyTime emit D (encOption encCNF) :=
  (beq run_poly (const (some true))).ite ((optionSome encCNF).comp short_poly) (const none)

theorem summarize_poly : ComputableInPolyTime summarize F (encOption encCNF) :=
  binary_poly.ite (solvable_poly.ite (emit_poly.comp prepareInput_poly) (const (some [[]]))) (const none)

end CanonicalResidual.ProjectionWidth.ProductZone

#print axioms CanonicalResidual.ProjectionWidth.ProductZone.board_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.probeBoard_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.summarize_poly
