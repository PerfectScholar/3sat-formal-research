import ResidualBinaryTorsoTwoCut

namespace CanonicalResidual.BinaryTorsoPath.TwoCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal.SignedIncidence.Components (discover_poly)
open PhaseJoin.Cofactor
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev O := encOption encBool
private abbrev OP := encPair O O
private abbrev P := encPair OP OP
private abbrev H := encPair C (encList P)
private abbrev R := encPair E H

set_option maxHeartbeats 1900000

private theorem hidden_poly : ComputableInPolyTime hidden Q (encPair C K) := by
  let f := fst C E
  let p := (fst Q N).snd'
  let v := snd Q N
  have allowed := bool_and' (bool_not.comp (beq v p.fst')) (bool_not.comp (beq v p.snd'))
  have rest := filterWithInput (test := fun (q : Query) v => v != q.2.1 && v != q.2.2)
    ((CNF.computableInPolyTime_distinctVars N).comp f) allowed
  exact f.prod rest

theorem regions_poly : ComputableInPolyTime regions Q (encList K) :=
  discover_poly.comp hidden_poly

theorem arms_poly : ComputableInPolyTime arms Q (encList C) := by
  have scan := TwoTerminal.localRows_poly.comp ((fst Q K).fst'.prod (snd Q K))
  exact mapWithInput (f := fun (q : Query) s => TwoTerminal.localRows q.1 s) regions_poly scan

theorem guard_poly : ComputableInPolyTime guard Q C :=
  Trim.header_poly.comp hidden_poly

private theorem withBits_poly (b : Bits) : ComputableInPolyTime (withBits · b) Q C := by
  let p := snd C E
  let r1 := cons' (p.fst'.prod (const b.1 (encOut := encBool))) (const ([] : Clause Nat))
  let r2 := cons' (p.snd'.prod (const b.2 (encOut := encBool))) (const ([] : Clause Nat))
  exact cons' r1 (cons' r2 (fst C E))

theorem localProfile_poly : ComputableInPolyTime localProfile Q P := by
  let cell (b : Bits) := Articulation.Contraction.Sweep.solve_poly.comp (withBits_poly b)
  exact ((cell (false,false)).prod (cell (false,true))).prod
    ((cell (true,false)).prod (cell (true,true)))

theorem prepare_poly : ComputableInPolyTime prepare Q H := by
  let arg := fst Q C
  let arm := snd Q C
  have profile := localProfile_poly.comp (arm.prod arg.snd')
  exact guard_poly.prod (mapWithInput (f := fun (q : Query) f => localProfile (f,q.2)) arms_poly profile)

private theorem value_poly (b : Bits) : ComputableInPolyTime (valueAt b) P O := by
  obtain ⟨x,y⟩ := b
  cases x <;> cases y
  · exact (fst OP OP).fst'
  · exact (fst OP OP).snd'
  · exact (snd OP OP).fst'
  · exact (snd OP OP).snd'

private theorem checkAt_poly (b : Bits) :
    ComputableInPolyTime (fun q : Pins × Reports => checkAt q.1 b q.2) R O := by
  let guardMachine := (snd E H).fst'
  let summaries := (snd E H).snd'
  let arg := fst R N
  let name := snd R N
  let bit := (beq name arg.fst'.fst').ite (const b.1 (encOut := encBool)) (const b.2 (encOut := encBool))
  have test := CNF.computableInPolyTime_eval
    (σ := fun (q : Pins × Reports) v => assignment q.1 b v) guardMachine bit
  have reply := Mixed.meet_poly.comp ((map (value_poly b)).comp summaries)
  exact test.ite reply (const (some false))

theorem finish_poly :
    ComputableInPolyTime (fun q : Pins × Reports => finish q.1 q.2) R P :=
  ((checkAt_poly (false,false)).prod (checkAt_poly (false,true))).prod
    ((checkAt_poly (true,false)).prod (checkAt_poly (true,true)))

attribute [local irreducible] finish prepare ComputableInPolyTime encPair encList in
theorem inspect_poly : ComputableInPolyTime inspect Q P := by
  have ready : ComputableInPolyTime (fun q : Query => (q.2,prepare q)) Q R :=
    (snd C E).prod prepare_poly
  exact finish_poly.comp ready

attribute [local irreducible] inspect ComputableInPolyTime encPair encList in
theorem tryPins_poly : ComputableInPolyTime tryPins Q O := by
  let p := snd C E
  let cell := value_poly
  have list := cons' (cell (false,false)) (cons' (cell (false,true))
    (cons' (cell (true,false)) (cons' (cell (true,true)) (const [] (encOut := encList O)))))
  exact (beq p.fst' p.snd').ite (const none) (either_poly.comp (list.comp inspect_poly))

theorem candidates_poly : ComputableInPolyTime candidates C (encList E) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let f := (fst (encPair C N) N).fst'
  let x := (fst (encPair C N) N).snd'
  let y := snd (encPair C N) N
  have inner := mapWithInput (f := fun (p : CNF Nat × Nat) w => (p.2,w)) (names.comp (fst C N))
    (x.prod y)
  exact flatMapWithInput (f := fun (f : CNF Nat) v => f.distinctVars.map (v,·)) names inner

private theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let trial := fun (f : CNF Nat) e => tryPins (f,e)
  have pick := findWithInput (test := fun f e => (trial f e).isSome)
    candidates_poly (optionIsSome tryPins_poly)
  have result := optionElimWithInput (body := trial) pick (const none) tryPins_poly
  apply result.of_enc_eq
  intro f
  rw [attempt,← find_bind]
  cases ((candidates f).find? (fun e => (tryPins (f,e)).isSome)) <;> rfl

end CanonicalResidual.BinaryTorsoPath.TwoCut
