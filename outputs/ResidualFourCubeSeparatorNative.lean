import ResidualFourCubeSeparatorSummary

namespace CanonicalResidual.FourCube.Separator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Unate (Phases)

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev K := encList N
private abbrev Q := FourCube.encQuad
private abbrev G := Guarded.encQuery
private abbrev F := Unate.encPhases
private abbrev Fs := encList F
private abbrev H := encPair G Fs
private abbrev T := encPair K (encList C)
private abbrev D := encPair B (encList T)
private abbrev J := encPair N (encPair H H)
private abbrev A := encPair N (encPair D D)
private abbrev P := encPair K (encPair (encOption T) (encOption A))
private abbrev Ps := encList (encOption P)
private abbrev I := encPair G Ps
private abbrev E := encPair R (encPair Q (encPair B Ps))
private abbrev O := encOption C

private theorem restricted_poly (b : Bool) :
    ComputableInPolyTime (fun p : Phases × Nat => restricted p.1 p.2 b) (encPair F N) G := by
  let p := id' (encIn := encPair F N)
  let args := p.snd'.prod (const (encOut := B) b)
  exact (TwoTerminal.restrict_poly.comp (p.fst'.fst'.prod args)).prod
    ((TwoTerminal.restrict_poly.comp (p.fst'.snd'.prod args)).prod (const ([],[],[],[])))

theorem after_poly (b : Bool) :
    ComputableInPolyTime (fun p : Phases × Nat => after p.1 p.2 b) (encPair F N) H :=
  (id'.prod ComponentFrames.parts_poly).comp (restricted_poly b)

private theorem trial_poly :
    ComputableInPolyTime (fun p : Phases × Nat => trial p.1 p.2) (encPair F N) J :=
  (snd F N).prod ((after_poly false).prod (after_poly true))

private theorem admissible_poly : ComputableInPolyTime admissible J B := by
  let p := (snd N (encPair H H))
  exact bool_and' (ComponentFrames.ready_poly.comp p.fst') (ComponentFrames.ready_poly.comp p.snd')

theorem choose_poly : ComputableInPolyTime choose F (encOption J) := by
  have all := listAppend' (fst C C) (snd C C)
  have names := (CNF.computableInPolyTime_distinctVars N).comp all
  have candidate := mapWithInput (f := fun p v => trial p v) names trial_poly
  exact findWithInput (test := fun (_ : Phases) t => admissible t) candidate
    (admissible_poly.comp (snd F J))

private theorem form_poly : ComputableInPolyTime form H D :=
  ComponentFrames.board_poly.comp ((ComponentFrames.frame_poly.comp (fst G Fs)).prod (snd G Fs))

theorem plan_poly : ComputableInPolyTime plan F (encOption P) := by
  let cv := CNF.computableInPolyTime_distinctVars N
  let ns := listAppend' (cv.comp (fst C C)) (cv.comp (snd C C))
  have data : ComputableInPolyTime
      (fun p : Phases => (Unate.names p,some (ComponentFrames.table p),none)) F P :=
    ns.prod (((optionSome T).comp ComponentFrames.table_poly).prod (const none))
  have direct := (optionSome P).comp data
  let j := snd F J
  have paired := (optionSome A).comp
    (j.fst'.prod ((form_poly.comp j.snd'.fst').prod (form_poly.comp j.snd'.snd')))
  have add : ComputableInPolyTime (fun p : Phases × Trial =>
      (Unate.names p.1,none,some (p.2.1,form p.2.2.1,form p.2.2.2))) (encPair F J) P :=
    (ns.comp (fst F J)).prod ((const none).prod paired)
  exact ComponentFrames.localRoom_poly.ite direct
    (optionMapWithInput (f := fun p j => (Unate.names p,none,some (j.1,form j.2.1,form j.2.2))) choose_poly add)

theorem trySplit_poly : ComputableInPolyTime (fun p : Split × Clause Nat => trySplit p.1 p.2)
    (encPair A R) B := by
  let j := fst A R
  let pins (b : Bool) := cons' (j.fst'.prod (const b)) (snd A R)
  have lo := ComponentFrames.allows_poly.comp (j.snd'.fst'.prod (pins false))
  have hi := ComponentFrames.allows_poly.comp (j.snd'.snd'.prod (pins true))
  exact bool_or' lo hi

set_option maxHeartbeats 1400000 in
attribute [local irreducible] ComponentFrames.localCheck trySplit ComponentFrames.clip in
theorem testPiece_poly : ComputableInPolyTime (fun p : Piece × Clause Nat => testPiece p.1 p.2)
    (encPair P R) B := by
  let X := encPair P R
  let p := fst P R
  let bits := snd P R
  have clipped := ComponentFrames.clip_poly.comp (p.fst'.prod bits)
  have branch : ComputableInPolyTime (fun p : (Piece × Clause Nat) × Split =>
      trySplit p.2 (ComponentFrames.clip p.1.1.1 p.1.2)) (encPair X A) B :=
    trySplit_poly.comp ((snd X A).prod (clipped.comp (fst X A)))
  have other := optionElimWithInput (body := fun (p : Piece × Clause Nat) s =>
      trySplit s (ComponentFrames.clip p.1.1 p.2))
    p.snd'.snd' (const false) branch
  have localTest : ComputableInPolyTime (fun p : (Piece × Clause Nat) × ComponentFrames.Table =>
      ComponentFrames.localCheck p.2 p.1.2) (encPair X T) B :=
    ComponentFrames.localCheck_poly.comp ((snd X T).prod (fst X T).snd')
  apply (optionElimWithInput (body := fun (p : Piece × Clause Nat) t =>
    ComponentFrames.localCheck t p.2) p.snd'.fst' other localTest).of_enc_eq
  intro x
  cases h : x.1.2.1 <;> simp [testPiece,h]

theorem plans_poly : ComputableInPolyTime plans G Ps :=
  (map plan_poly).comp ComponentFrames.parts_poly

private theorem test_poly : ComputableInPolyTime test I B := by
  let q := fst G Ps
  have thin := (computableInPolyTime_all_length_le 2).comp q.fst'
  have wide := (computableInPolyTime_all_length_le 3).comp q.snd'.fst'
  have results := allWithInput (test := fun (_ : Input) t => t.isSome) (snd G Ps)
    (optionIsSome (snd I (encOption P)))
  exact bool_and' thin (bool_and' wide results)

private abbrev W := encPair B (encPair Ps R)

theorem allows_poly : ComputableInPolyTime (fun p : Bool × Plans × Clause Nat => allows p.1 p.2.1 p.2.2) W B := by
  let p := id' (encIn := W)
  let opt := snd W (encOption P)
  let cell := encPair W (encOption P)
  let r := (fst cell P).fst'.snd'.snd'
  have branch : ComputableInPolyTime (fun p : ((Bool × Plans × Clause Nat) × Option Piece) × Piece =>
      testPiece p.2 p.1.1.2.2) (encPair cell P) B :=
    testPiece_poly.comp ((snd cell P).prod r)
  have t := optionElimWithInput (body := fun (c : (Bool × Plans × Clause Nat) × Option Piece) u =>
    testPiece u c.1.2.2) opt (const false) branch
  have all := allWithInput
    (test := fun (x : Bool × Plans × Clause Nat) t => t.elim false (fun u => testPiece u x.2.2)) p.snd'.fst' t
  exact bool_and' p.fst' (bool_and' (ComponentFrames.consistent_poly.comp p.snd'.snd') all)

private theorem prepare_poly : ComputableInPolyTime prepare I E := by
  let q := fst G Ps
  have alpha := Guarded.alphabet_poly.comp q
  have valid := ComponentFrames.noEmpty_poly.comp (ComponentFrames.frame_poly.comp q)
  exact alpha.prod (q.snd'.snd'.prod (valid.prod (snd G Ps)))

private theorem checked_poly : ComputableInPolyTime checked (encPair E R) B := by
  let X := encPair E R
  let p := fst X R
  let flips := (map ComponentFrames.flip_poly).comp p.snd'
  let pins := listAppend' (snd X R) flips
  let data := p.fst'.snd'.snd'
  have test := allows_poly.comp (data.fst'.prod (data.snd'.prod pins))
  have alts := ComponentFrames.terms_poly.comp (fst E R).snd'.fst'
  exact bool_not.comp (anyWithInput (test := fun (p : Prepared × Clause Nat) t =>
    allows p.1.2.2.1 p.1.2.2.2 (t ++ p.2.map Unate.flip)) alts test)

theorem summary_poly : ComputableInPolyTime summary I C := by
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp (fst R (encPair Q (encPair B Ps)))
  exact (filterWithInput (test := fun p r => checked (p,r)) candidates checked_poly).comp prepare_poly

theorem synth_poly : ComputableInPolyTime synth G O := by
  have finish : ComputableInPolyTime Guarded.finish G O :=
    Guarded.witness_poly.ite (const none) ((optionSome C).comp (fst C (encPair C Q)))
  have run := test_poly.ite (finish.comp (summary_poly.prod (fst G Ps).snd')) (const none)
  exact run.comp (id'.prod plans_poly)

end CanonicalResidual.FourCube.Separator
