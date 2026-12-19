import ResidualSemanticSupportPrivateWitnessPhases
import ResidualPairProjectionSupportNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open PairProjectionSupport (masks_poly)

set_option maxHeartbeats 1750000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Reg := encPair Ns Ns
private abbrev Q := encPair C Reg
private abbrev CW := encPair Q Ns
private abbrev Found := encOption Ns
private abbrev Item := encPair C Found
private abbrev Memo := encList Item
private abbrev ProfileCode := encPair Q Memo
private abbrev Frame := encPair ProfileCode Ns

theorem slice_poly : ComputableInPolyTime (fun p : TableInput × Names => slice p.1.2.2 p.2 p.1.1) CW C := by
  let context := (fst (encPair CW R) L).fst'
  let l := snd (encPair CW R) L
  let name := l.fst'
  let outside := bool_not.comp (contains context.fst'.snd'.snd' name)
  let agrees := beq (contains context.snd' name) l.snd'
  let hit := anyWithInput (test := fun (p : (TableInput × Names) × Clause Nat) (l : Literal Nat) =>
    !p.1.1.2.2.contains l.1 && (p.1.2.contains l.1 == l.2)) (snd CW R) (bool_and' outside agrees)
  let raw := (fst Q Ns).fst'
  let keep := filterWithInput (test := fun (p : TableInput × Names) r => !exteriorTrue p.1.2.2 p.2 r)
    raw (bool_not.comp hit)
  let slim := filterWithInput (test := fun (p : (TableInput × Names) × Clause Nat) l => p.1.1.2.2.contains l.1)
    (snd CW R) (contains context.fst'.snd'.snd' name)
  exact (AutarkyProfile.dedup_poly R).comp (mapWithInput
    (f := fun (p : TableInput × Names) r => r.filter (fun l => p.1.2.2.contains l.1)) keep slim)

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) C Found := by
  let s := encPair C Ns
  have test := CNF.computableInPolyTime_eval (σ := fun (p : CNF Nat × Names) => p.2.contains) (fst C Ns)
    (contains (fst s N).snd' (snd s N))
  exact findWithInput (test := fun (f : CNF Nat) (w : Names) => f.eval w.contains)
    ((masks_poly k).comp (CNF.computableInPolyTime_distinctVars N)) test

attribute [local irreducible] slice in
theorem keys_poly : ComputableInPolyTime keys Q (encList C) := by
  let words := (masks_poly 3).comp (snd C Reg).fst'
  unfold keys
  exact (AutarkyProfile.dedup_poly C).comp
    (mapWithInput (f := fun (req : TableInput) w => slice req.2.2 w req.1) words slice_poly)

attribute [local irreducible] keys pick in
theorem fill_poly (k : Nat) : ComputableInPolyTime (fill k) Q Memo := by
  unfold fill
  exact (map (id'.prod (pick_poly k))).comp keys_poly

theorem inspect_poly (k : Nat) : ComputableInPolyTime (inspect k) Q ProfileCode :=
  id'.prod (fill_poly k)

theorem lookup_poly : ComputableInPolyTime (fun p : Cache × Key => lookup p.1 p.2)
    (encPair Memo C) Found := by
  let input := encPair Memo C
  let task := fst input Item
  let record := snd input Item
  let search := findWithInput (test := fun (p : Cache × Key) (entry : Key × Option Names) =>
    entry.1 == p.2) (fst Memo C) (beq record.fst' task.snd')
  have machine := optionElimWithInput (body := fun (_ : Cache × Key) e => e.2)
    search (const none) (snd input Item).snd'
  apply machine.of_enc_eq
  intro p
  change Found ((p.1.find? (fun e => e.1 == p.2)).bind Prod.snd) =
    Found ((p.1.find? (fun e => e.1 == p.2)).elim none Prod.snd)
  cases p.1.find? (fun e => e.1 == p.2) <;> rfl

attribute [local irreducible] slice lookup in
theorem outcomes_poly : ComputableInPolyTime (fun p : Profile × Names => outcomes p.1 p.2) Frame Found := by
  let p := fst ProfileCode Ns
  let residual := slice_poly.comp (p.fst'.prod (snd ProfileCode Ns))
  unfold outcomes
  exact lookup_poly.comp (p.snd'.prod residual)

private theorem blocker_poly : ComputableInPolyTime (fun p : Names × Names => block p.1 p.2)
    (encPair Ns Ns) R := by
  let q := fst Reg N
  let v := snd Reg N
  exact mapWithInput (f := fun (p : Names × Names) v => (v,!p.2.contains v)) (fst Ns Ns)
    (v.prod (bool_not.comp (contains q.snd' v)))

attribute [local irreducible] block outcomes in
theorem summary_poly : ComputableInPolyTime summary ProfileCode C := by
  let border := (fst Q Memo).snd'.fst'
  let accepted := filterWithInput (test := fun p word => !(outcomes p word).isSome)
    ((masks_poly 3).comp border) (bool_not.comp (optionIsSome outcomes_poly))
  let source := fst ProfileCode Ns
  unfold summary
  exact mapWithInput (f := fun (q : Profile) w => block q.1.2.1 w) accepted
    (blocker_poly.comp ((border.comp source).prod (snd ProfileCode Ns)))

private theorem paste_poly : ComputableInPolyTime (fun p : Names × (Names × Names) => paste p.1 p.2.1 p.2.2)
    (encPair Ns Reg) Ns := by
  let data := encPair Ns Reg
  let v := snd data N
  let test := contains (fst data N).fst' v
  let keep := filterWithInput (test := fun (p : Names × (Names × Names)) v => p.1.contains v)
    (snd Ns Reg).fst' test
  let outside := filterWithInput (test := fun (p : Names × (Names × Names)) v => !p.1.contains v)
    (snd Ns Reg).snd' (bool_not.comp test)
  exact listAppend' keep outside

attribute [local irreducible] paste outcomes in
theorem lift_poly : ComputableInPolyTime (fun p : Profile × Names => lift p.1 p.2) Frame Found := by
  let root := fst ProfileCode Ns
  let inside := root.fst'.snd'.snd'
  let border := root.fst'.snd'.fst'
  let outside := snd ProfileCode Ns
  let word := filterWithInput (test := fun (p : Profile × Names) v => p.2.contains v) border
    (contains (fst Frame N).snd' (snd Frame N))
  let results := outcomes_poly.comp (root.prod word)
  let env := fst Frame Ns
  let stitch := paste_poly.comp ((inside.comp env).prod ((snd Frame Ns).prod env.snd'))
  unfold lift
  exact optionMapWithInput (f := fun (p : Profile × Names) w => paste p.1.1.2.2 w p.2) results stitch

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases
