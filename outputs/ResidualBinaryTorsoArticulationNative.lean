import ResidualBinaryTorsoArticulation

namespace CanonicalResidual.BinaryTorsoPath.Articulation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev Q := encPair C N
private abbrev O := encOption encBool
private abbrev PairEnc := encPair O O
private abbrev H := encPair C (encList PairEnc)

set_option maxHeartbeats 1450000

private theorem query_poly : ComputableInPolyTime query Q (encPair C K) := by
  let source := fst C N
  let names := (CNF.computableInPolyTime_distinctVars N).comp source
  let x := fst Q N
  let v := snd Q N
  have left := filterWithInput (test := fun (q : Query) v => v != q.2)
    names (bool_not.comp (beq v x.snd'))
  exact source.prod left

theorem regions_poly : ComputableInPolyTime regions Q (encList K) :=
  discover_poly.comp query_poly

theorem arms_poly : ComputableInPolyTime arms Q (encList C) := by
  have scan := TwoTerminal.localRows_poly.comp ((fst Q K).fst'.prod (snd Q K))
  exact mapWithInput (f := fun (q : Query) s => TwoTerminal.localRows q.1 s) regions_poly scan

theorem guard_poly : ComputableInPolyTime guard Q C := by
  let u := fst (encPair Q R) L
  let l := snd (encPair Q R) L
  have test := allWithInput (test := fun (x : Query × Clause Nat) (l : Literal Nat) => l.1 == x.1.2)
    (snd Q R) (beq l.fst' u.fst'.snd')
  exact filterWithInput (test := fun (q : Query) r => r.all (fun l => l.1 == q.2)) (fst C N) test

private theorem withValue_poly (b : Bool) :
    ComputableInPolyTime (withValue · b) Q C := by
  let literal := (snd C N).prod (const b (encOut := encBool))
  exact cons' (cons' literal (const ([] : Clause Nat))) (fst C N)

theorem localProfile_poly : ComputableInPolyTime localProfile Q PairEnc :=
  (Cycle.MixedCover.solve_poly.comp (withValue_poly false)).prod
    (Cycle.MixedCover.solve_poly.comp (withValue_poly true))

theorem prepare_poly : ComputableInPolyTime prepare Q H := by
  let x := fst Q C
  let a := snd Q C
  have one := localProfile_poly.comp (a.prod x.snd')
  have many := mapWithInput (f := fun (q : Query) f => localProfile (f,q.2)) arms_poly one
  exact guard_poly.prod many

private theorem checkBit_poly (b : Bool) : ComputableInPolyTime (checkBit b) H O := by
  let protect := fst C (encList PairEnc)
  let read := snd C (encList PairEnc)
  have model : ComputableInPolyTime (fun p => p.1.eval (fun _ => b)) H encBool :=
    CNF.computableInPolyTime_eval protect (const b (encOut := encBool))
  have bit : ComputableInPolyTime (valueAt b) PairEnc O := by
    cases b
    · exact fst O O
    · exact snd O O
  exact model.ite (Mixed.meet_poly.comp ((map bit).comp read)) (const (some false))

theorem inspect_poly : ComputableInPolyTime inspect Q PairEnc :=
  ((checkBit_poly false).prod (checkBit_poly true)).comp prepare_poly

theorem tryPort_poly : ComputableInPolyTime tryPort Q O := by
  have pair := cons' (fst O O) (cons' (snd O O) (const [] (encOut := encList O)))
  exact either_poly.comp (pair.comp inspect_poly)

private theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let trial := fun (f : CNF Nat) v => tryPort (f,v)
  have first := findWithInput (test := fun f v => (trial f v).isSome)
    (CNF.computableInPolyTime_distinctVars N) (optionIsSome tryPort_poly)
  have out := optionElimWithInput (body := trial) first (const none) tryPort_poly
  apply out.of_enc_eq
  intro f
  rw [attempt,← find_bind]
  change (encOption encBool) ((f.distinctVars.find? (fun v => (tryPort (f,v)).isSome)).bind
      (fun v => tryPort (f,v))) =
    (encOption encBool) ((f.distinctVars.find? (fun v => (tryPort (f,v)).isSome)).elim
      none (fun v => tryPort (f,v)))
  cases (f.distinctVars.find? (fun v => (tryPort (f,v)).isSome)) <;> rfl

end CanonicalResidual.BinaryTorsoPath.Articulation
