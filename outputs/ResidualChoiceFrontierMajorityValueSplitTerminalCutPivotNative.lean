import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPeel
import ResidualChoiceFrontierMajorityValueSplitTerminalCutNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Pin := encPair N N
private abbrev Q := encPair F Pin
private abbrev A := encPair N B
private abbrev R := encList A
private abbrev P := encPair F N
private abbrev Test := encPair N (encPair T T)

theorem requests_poly : ComputableInPolyTime (fun q : Triple × Bool => requests q.1 q.2) (encPair T B) R := by
  let r := fst T B
  let v := snd T B
  let flipped := bool_not.comp v
  exact cons' (r.fst'.prod v)
    (cons' (r.snd'.fst'.prod flipped) (cons' (r.snd'.snd'.prod flipped) (const ([] : List Request))))

theorem consistent_poly : ComputableInPolyTime consistent R B := by
  let ar := fst (encPair R A) A
  let z := snd (encPair R A) A
  have test := bool_or' (ComputableInPolyTime.bne ar.snd'.fst' z.fst') (beq ar.snd'.snd' z.snd')
  have one := allWithInput (test := fun (q : List Request × Request) (z : Request) =>
    q.2.1 != z.1 || q.2.2 == z.2) (fst R A) test
  exact allWithInput (test := fun (xs : List Request) (a : Request) =>
    xs.all fun b => a.1 != b.1 || a.2 == b.2) id' one

theorem pinMatches_poly : ComputableInPolyTime (fun q : (Nat × Bool) × List Request =>
    pinMatches q.1.1 q.1.2 q.2) (encPair A R) B := by
  let fixed := (fst (encPair A R) A).fst'
  let z := snd (encPair A R) A
  have test := bool_or' (ComputableInPolyTime.bne z.fst' fixed.fst') (beq z.snd' fixed.snd')
  exact allWithInput (test := fun (q : (Nat × Bool) × List Request) (z : Request) =>
    z.1 != q.1.1 || z.2 == q.1.2) (snd A R) test

theorem unpinned_poly : ComputableInPolyTime (fun q : Nat × List Request => unpinned q.1 q.2) (encPair N R) R := by
  let fixed := (fst (encPair N R) A).fst'
  let z := (snd (encPair N R) A).fst'
  exact filterWithInput (test := fun (q : Nat × List Request) (z : Request) => z.1 != q.1)
    (snd N R) (ComputableInPolyTime.bne z fixed)

theorem compatible_poly : ComputableInPolyTime (fun q : Nat × List Request × List Request =>
    compatible q.1 q.2.1 q.2.2) (encPair N (encPair R R)) B := by
  let p := fst N (encPair R R)
  let arms := snd N (encPair R R)
  have lo := pinMatches_poly.comp ((p.prod (const false)).prod arms.fst')
  have hi := pinMatches_poly.comp ((p.prod (const true)).prod arms.snd')
  have kept := unpinned_poly.comp (p.prod (listAppend' arms.fst' arms.snd'))
  exact bool_and' (bool_and' lo hi) (consistent_poly.comp kept)

theorem conflict_poly : ComputableInPolyTime (fun q : Nat × Triple × Triple => conflict q.1 q.2.1 q.2.2)
    Test B := by
  let pack := encPair Test B
  let q := (fst pack B).fst'
  let c := (fst pack B).snd'
  let d := snd pack B
  have lo := requests_poly.comp (q.snd'.fst'.prod c)
  have hi := requests_poly.comp (q.snd'.snd'.prod d)
  have check : ComputableInPolyTime (fun z : ((Nat × Triple × Triple) × Bool) × Bool =>
      compatible z.1.1.1 (requests z.1.1.2.1 z.1.2) (requests z.1.1.2.2 z.2))
      (encPair pack B) B := (compatible_poly.comp (q.fst'.prod (lo.prod hi))).of_enc_eq (fun _ => rfl)
  let bits := encList B
  have inner := anyWithInput (test := fun (p : (Nat × Triple × Triple) × Bool) d =>
    compatible p.1.1 (requests p.1.2.1 p.2) (requests p.1.2.2 d)) (const (encOut := bits) [false,true]) check
  exact anyWithInput (test := fun (p : Nat × Triple × Triple) c =>
    [false,true].any fun d => compatible p.1 (requests p.2.1 c) (requests p.2.2 d))
    (const (encOut := bits) [false,true]) inner

theorem mentions_poly : ComputableInPolyTime (fun q : Triple × Nat => mentions q.1 q.2) (encPair T N) B := by
  let r := fst T N
  let p := snd T N
  exact bool_or' (bool_or' (beq r.fst' p) (beq r.snd'.fst' p)) (beq r.snd'.snd' p)

theorem incident_poly : ComputableInPolyTime (fun q : Form × Nat => incident q.1 q.2) P F := by
  have hit := mentions_poly.comp ((snd P T).prod (fst P T).snd')
  exact filterWithInput (test := fun (q : Form × Nat) (r : Triple) => mentions r q.2) (fst F N) hit

theorem erase_poly : ComputableInPolyTime (fun q : Form × Nat => erase q.1 q.2) P F := by
  have hit := mentions_poly.comp ((snd P T).prod (fst P T).snd')
  exact filterWithInput (test := fun (q : Form × Nat) (r : Triple) => !mentions r q.2)
    (fst F N) (bool_not.comp hit)

theorem accepts_poly : ComputableInPolyTime (fun q : Form × Nat => accepts q.1 q.2) P B := by
  let lhs := encPair P T
  let data := fst lhs T
  let z := snd lhs T
  have clash := conflict_poly.comp (data.fst'.snd'.prod (data.snd'.prod z))
  have scan := allWithInput (test := fun (q : (Form × Nat) × Triple) (s : Triple) =>
    !conflict q.1.2 q.2 s) (fst P T).fst' (bool_not.comp clash)
  exact allWithInput (test := fun (q : Form × Nat) (r : Triple) =>
    q.1.all fun s => !conflict q.2 r s) (fst F N) scan

theorem names_poly : ComputableInPolyTime names F (encList N) := by
  have one : ComputableInPolyTime rowNames T (encList N) :=
    cons' (fst N Pin) (cons' (snd N Pin).fst' (cons' (snd N Pin).snd' (const ([] : List Nat))))
  exact flatMapWithInput (f := fun (_ : Form) (r : Triple) => rowNames r) id'
    (one.comp (snd F T))

theorem eligible_poly : ComputableInPolyTime (fun q : Query × Nat => eligible q.1.1 q.1.2 q.2)
    (encPair Q N) B := by
  let q := fst Q N
  let p := snd Q N
  have block := incident_poly.comp (q.fst'.prod p)
  have okay := accepts_poly.comp (block.prod p)
  exact bool_and' (bool_and' (ComputableInPolyTime.bne p q.snd'.fst')
    (ComputableInPolyTime.bne p q.snd'.snd')) okay

theorem pick_poly : ComputableInPolyTime (fun q : Query => pick q.1 q.2) Q (encOption N) :=
  findWithInput (test := fun (q : Query) (p : Nat) => eligible q.1 q.2 p)
    (names_poly.comp (fst F Pin)) eligible_poly

theorem step_poly : ComputableInPolyTime (fun q : Query => step q.2 q.1) Q F := by
  have eraseAt := erase_poly.comp ((fst Q N).fst'.prod (snd Q N))
  have native := optionElimWithInput (body := fun (q : Query) p => erase q.1 p) pick_poly (fst F Pin) eraseAt
  exact native.of_enc_eq (fun q => by cases h : pick q.1 q.2 <;> simp [step,h])

theorem core_poly : ComputableInPolyTime core Q Q := by
  let seed := fst F Pin
  let q := fst Q F
  let cur := snd Q F
  have count := (length_list T).comp seed
  have transition : ComputableInPolyTime (fun z : Query × Form => step z.1.2 z.2) (encPair Q F) F :=
    (step_poly.comp (cur.prod q.snd')).of_enc_eq (fun _ => rfl)
  have loop := iterateWith_of_bounded_growth (step := fun (q : Query) f => step q.2 f)
    (id' (encIn := Q)) count seed transition seed.polyBounded_length
    (fun (q : Query) (f : Form) => (length_encList_sublist T (step_sublist q.2 f)).trans (Nat.le_add_right _ _))
  exact loop.prod (snd F Pin)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have first := decide_poly.comp core_poly
  have keep := (optionSome B).comp (snd Q B)
  have run := optionElimWithInput (body := fun (_ : Query) b => some b) first decide_poly keep
  exact run.of_enc_eq (fun q => by cases h : decide (core q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
