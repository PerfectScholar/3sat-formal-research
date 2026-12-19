import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranchCore
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch

open Merge (Edges connected_poly)
open SignedSharing (Form Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Pins := Nat × Nat
private abbrev Pin := encPair N N
private abbrev G := encList Pin
private abbrev Q := encPair F Pin
private abbrev K := encList N
private abbrev Env := Edges × Pins × Nat
private abbrev V := encPair G (encPair Pin N)
private abbrev P := encPair Q N
private abbrev C := encPair Q K

theorem withoutVertex_poly : ComputableInPolyTime (fun q : Edges × Nat => withoutVertex q.1 q.2)
    (encPair G N) G := by
  let p := (fst (encPair G N) Pin).snd'
  let e := snd (encPair G N) Pin
  have off1 := ComputableInPolyTime.bne e.fst' p
  have off2 := ComputableInPolyTime.bne e.snd' p
  exact filterWithInput (test := fun (q : Edges × Nat) e => e.1 != q.2 && e.2 != q.2)
    (fst G N) (bool_and' off1 off2)

theorem keep_poly : ComputableInPolyTime (fun q : Env × Nat => keep q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair V N) B := by
  let data := fst V N
  let x := snd V N
  let pins := data.snd'.fst'
  let p := data.snd'.snd'
  have g := withoutVertex_poly.comp (data.fst'.prod p)
  have left : ComputableInPolyTime (fun q : Env × Nat => Merge.connected
      (withoutVertex q.1.1 q.1.2.2) q.1.2.1.1 q.2) (encPair V N) B :=
    (connected_poly.comp (g.prod (pins.fst'.prod x))).of_enc_eq (fun _ => rfl)
  have right : ComputableInPolyTime (fun q : Env × Nat => Merge.connected
      (withoutVertex q.1.1 q.1.2.2) q.1.2.1.2 q.2) (encPair V N) B :=
    (connected_poly.comp (g.prod (pins.snd'.prod x))).of_enc_eq (fun _ => rfl)
  exact bool_or' (bool_or' (beq x p) left) right

theorem keepRow_poly : ComputableInPolyTime (fun q : Env × Triple => keepRow q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair V T) B := by
  let data := fst V T
  let r := snd V T
  have center := keep_poly.comp (data.prod r.fst')
  have left := keep_poly.comp (data.prod r.snd'.fst')
  have right := keep_poly.comp (data.prod r.snd'.snd')
  exact (bool_and' (bool_and' center left) right).of_enc_eq (fun _ => rfl)

private theorem realize_poly : ComputableInPolyTime (fun q : Query × Nat =>
    (support q.1.1,q.1.2,q.2)) P V := by
  let src := fst Q N
  exact (support_poly.comp src.fst').prod (src.snd'.prod (snd Q N))

theorem detachRows_poly : ComputableInPolyTime (fun q : Query × Nat => detachRows q.1.1 q.1.2 q.2) P F := by
  let q := fst P T
  let r := snd P T
  have test := keepRow_poly.comp ((realize_poly.comp q).prod r)
  exact filterWithInput (test := fun (q : Query × Nat) (r : Triple) =>
    keepRow (support q.1.1) q.1.2 q.2 r) (fst Q N).fst' test

theorem detach_poly : ComputableInPolyTime (fun q : Query × Nat => detach q.1 q.2) P Q :=
  detachRows_poly.prod (fst Q N).snd'

theorem shrinks_poly : ComputableInPolyTime (fun q : Form × Env => shrinks q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair F V) B := by
  let data := fst (encPair F V) T
  let r := snd (encPair F V) T
  have test := bool_not.comp (keepRow_poly.comp (data.snd'.prod r))
  exact anyWithInput (test := fun (q : Form × Env) r => !keepRow q.2.1 q.2.2.1 q.2.2.2 r)
    (fst F V) test

theorem pick_poly : ComputableInPolyTime (fun z : Query × List Nat => pick z.1.1 z.1.2 z.2)
    C (encOption N) := by
  let C' := encPair (encPair Q G) K
  let data := (fst C' N).fst'
  let p := snd C' N
  have nativeTest : ComputableInPolyTime (fun z : ((Query × Edges) × List Nat) × Nat =>
      shrinks z.1.1.1.1 z.1.1.2 z.1.1.1.2 z.2) (encPair C' N) B :=
    (shrinks_poly.comp (data.fst'.fst'.prod (data.snd'.prod (data.fst'.snd'.prod p)))).of_enc_eq (fun _ => rfl)
  have scan := findWithInput (test := fun (z : (Query × Edges) × List Nat) p =>
    shrinks z.1.1.1 z.1.2 z.1.1.2 p) (snd (encPair Q G) K) nativeTest
  let q := fst Q K
  exact (scan.comp ((q.prod (support_poly.comp q.fst')).prod (snd Q K))).of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime (fun z : Query × List Nat => step z.1.2 z.2 z.1.1) C F := by
  have filterRows := detachRows_poly.comp ((fst C N).fst'.prod (snd C N))
  have run := optionElimWithInput (body := fun (z : Query × List Nat) p => detachRows z.1.1 z.1.2 p)
    pick_poly (fst Q K).fst' filterRows
  exact run.of_enc_eq (fun z => by cases h : pick z.1.1 z.1.2 z.2 <;> simp [step,h])

theorem pivots_poly : ComputableInPolyTime pivots Q K := by
  let pins := snd F Pin
  exact cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst F Pin)))

theorem core_poly : ComputableInPolyTime core Q Q := by
  let seed := fst F Pin
  let q := fst Q F
  let cur := snd Q F
  have count := (length_list T).comp seed
  have transition : ComputableInPolyTime (fun z : Query × Form => step z.1.2 (pivots z.1) z.2)
      (encPair Q F) F :=
    (step_poly.comp ((cur.prod q.snd').prod (pivots_poly.comp q))).of_enc_eq (fun _ => rfl)
  have reduce := iterateWith_of_bounded_growth (step := fun (q : Query) f => step q.2 (pivots q) f)
    (id' (encIn := Q)) count seed transition seed.polyBounded_length
    (fun (q : Query) (f : Form) =>
      (length_encList_sublist T (step_sublist q.2 (pivots q) f)).trans (Nat.le_add_right _ _))
  exact reduce.prod (snd F Pin)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have first := Pivot.solve_poly.comp core_poly
  have run := optionElimWithInput (body := fun (_ : Query) b => some b)
    first Pivot.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Pivot.solve (core q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch
