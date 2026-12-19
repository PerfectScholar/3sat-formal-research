import ResidualChoiceTernaryTable

namespace CanonicalResidual.ProjectionWidth.ChoicePair.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice State Relation Model)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev T := encList (encPair V V)
private abbrev S := encPair G T
private abbrev B := encPair D (encPair D D)
private abbrev E := encPair V (encPair V V)
private abbrev P := encPair S D
private abbrev I := encPair P B
private abbrev O := encOption encBool

theorem near_poly : ComputableInPolyTime (fun p : State × Domain => near p.1 p.2) P G := by
  let s := fst S D
  let r := snd S D
  have rest := ChoicePair.others_poly.comp (s.fst'.prod r)
  exact ChoicePair.neighbors_poly.comp ((s.snd'.prod r).prod rest)

theorem entries_poly : ComputableInPolyTime entries B (encList E) := by
  let X := encPair B L
  let Y := encPair X L
  let q := fst Y L
  let p := q.fst'.fst'
  let a := ChoicePair.offer_poly.comp (p.fst'.prod q.fst'.snd')
  let b := ChoicePair.offer_poly.comp (p.snd'.fst'.prod q.snd')
  let c := ChoicePair.offer_poly.comp (p.snd'.snd'.prod (snd Y L))
  have third := mapWithInput (f := fun (p : (Boundary × Literal Nat) × Literal Nat) c =>
    (offer p.1.1.1 p.1.2,offer p.1.1.2.1 p.2,offer p.1.1.2.2 c))
    (fst X L).fst'.snd'.snd'.fst' (a.prod (b.prod c))
  have second := flatMapWithInput (f := fun (p : Boundary × Literal Nat) b =>
    p.1.2.2.1.map (fun c => (offer p.1.1 p.2,offer p.1.2.1 b,offer p.1.2.2 c)))
    (fst B L).snd'.fst'.fst' third
  exact flatMapWithInput (f := fun (p : Boundary) a => p.2.1.1.flatMap fun b =>
    p.2.2.1.map fun c => (offer p.1 a,offer p.2.1 b,offer p.2.2 c)) (fst D (encPair D D)).fst' second

theorem table_poly :
    ComputableInPolyTime (fun p : (State × Domain) × Boundary => table p.1.1 p.1.2 p.2)
      I (encList E) := by
  let p := fst I E
  let key := p.fst'.fst'.snd'.prod p.fst'.snd'
  let t := snd I E
  have test : ComputableInPolyTime (fun q : ((State × Domain) × Boundary) × Entry =>
      ChoiceHelly.commonThree q.1.1.1.2 q.1.1.2 q.2.1 q.2.2.1 q.2.2.2) (encPair I E) encBool :=
    ChoiceHelly.commonThree_poly.comp (key.prod ((t.fst'.prod t.snd'.fst').prod t.snd'.snd'))
  exact filterWithInput (test := fun (p : (State × Domain) × Boundary) (t : Entry) =>
    ChoiceHelly.commonThree p.1.1.2 p.1.2 t.1 t.2.1 t.2.2) (entries_poly.comp (snd P B)) test

private theorem agrees_poly :
    ComputableInPolyTime (fun p : Choice × Choice => agrees p.1 p.2) (encPair V V) encBool := by
  let a := fst V V
  let b := snd V V
  exact bool_or' (bne a.fst' b.fst') (beq a.snd' b.snd')

private theorem locks_poly :
    ComputableInPolyTime (fun p : Entry × Choice => locks p.1 p.2) (encPair E V) encBool := by
  let t := fst E V
  let a := snd E V
  have first := agrees_poly.comp (a.prod t.fst')
  have second := agrees_poly.comp (a.prod t.snd'.fst')
  have third := agrees_poly.comp (a.prod t.snd'.snd')
  exact bool_and' (bool_and' first second) third

private theorem lockRow_poly :
    ComputableInPolyTime (fun p : Entry × Domain => lockRow p.1 p.2) (encPair E D) D := by
  let q := encPair E D
  let p := fst q L
  let selected := ChoicePair.offer_poly.comp (p.snd'.prod (snd q L))
  have filter := filterWithInput (test := fun (p : Entry × Domain) l => locks p.1 (offer p.2 l))
    (snd E D).fst' (locks_poly.comp (p.fst'.prod selected))
  exact filter.prod (snd E D).snd'

theorem lock_poly :
    ComputableInPolyTime (fun p : (State × Domain) × Entry => lock p.1.1 p.1.2 p.2) (encPair P E) S := by
  let X := encPair P E
  let p := fst P E
  have rows := ChoicePair.others_poly.comp (p.fst'.fst'.prod p.snd')
  have one := lockRow_poly.comp ((fst X D).snd'.prod (snd X D))
  exact (mapWithInput (f := fun (x : (State × Domain) × Entry) d => lockRow x.2 d) rows one).prod p.fst'.snd'

theorem finishEntry_poly : ComputableInPolyTime
    (fun p : (State × Domain) × Entry => finishEntry p.1.1 p.1.2 p.2) (encPair P E) O :=
  ChoicePair.decideResidual_poly.comp (ChoicePair.sweep_poly.comp lock_poly)

private abbrev TableCall := ((State × Domain) × Boundary) × Entry

private theorem map_argument_poly :
    ComputableInPolyTime (fun x : TableCall => (x.1.1,x.2)) (encPair I E) (encPair P E) :=
  ((fst P B).comp' (fst I E)).prod (snd I E)

private theorem lifted_lock_poly :
    ComputableInPolyTime (fun x : TableCall => lock x.1.1.1 x.1.1.2 x.2) (encPair I E) S :=
  ComputableInPolyTime.comp' (f := fun p : (State × Domain) × Entry => lock p.1.1 p.1.2 p.2)
    (g := fun x : TableCall => (x.1.1,x.2)) lock_poly map_argument_poly

private theorem lifted_finish_poly :
    ComputableInPolyTime (fun x : TableCall => finishEntry x.1.1.1 x.1.1.2 x.2) (encPair I E) O := by
  unfold finishEntry
  exact ChoicePair.decideResidual_poly.comp' (ChoicePair.sweep_poly.comp' lifted_lock_poly)

theorem outcomes_poly : ComputableInPolyTime (fun p : (State × Domain) × Boundary =>
      outcomes p.1.1 p.1.2 p.2) I (encList O) := by
  unfold outcomes
  exact mapWithInput (encA := E) (encB := O) (encIn := I)
    (f := fun (p : (State × Domain) × Boundary) (t : Entry) => finishEntry p.1.1 p.1.2 t)
    table_poly lifted_finish_poly

private theorem summarize_poly :
    ComputableInPolyTime (fun rs : List (Option Bool) =>
      if rs.contains (some false) then some false else if rs.all (· == some true) then some true else none)
      (encList O) O := by
  let Y := encList O
  have yes : ComputableInPolyTime (fun rs : List (Option Bool) => rs.contains (some false)) Y encBool :=
    contains (id' (encIn := Y)) (const (encOut := O) (some false))
  have no := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true)
    id' (beq (snd Y O) (const (some true)))
  exact yes.ite (const (encOut := O) (some false)) (no.ite (const (encOut := O) (some true)) (const none))

theorem decideTable_poly : ComputableInPolyTime
    (fun p : (State × Domain) × Boundary => decideTable p.1.1 p.1.2 p.2) I O := by
  unfold decideTable
  exact summarize_poly.comp' outcomes_poly

private theorem atDegreeThree_poly :
    ComputableInPolyTime (fun p : State × Domain => atDegreeThree p.1 p.2) P encBool :=
  beq ((length_list D).comp near_poly) (const 3)

private theorem tryTable_poly :
    ComputableInPolyTime (fun p : State × Domain => tryTable p.1 p.2) P O := by
  let list := snd P G
  let get (i : Nat) := listGetDWithInput list (const i) ([],0)
  have ready := beq ((length_list D).comp list) (const 3)
  have run := decideTable_poly.comp ((fst P G).prod ((get 0).prod ((get 1).prod (get 2))))
  apply ((ready.ite run (const none)).comp (id'.prod near_poly)).of_enc_eq
  intro p
  unfold tryTable
  cases eq : near p.1 p.2 with
  | nil => simp [eq]
  | cons a rem =>
    cases rem with
    | nil => simp [eq]
    | cons b rem =>
      cases rem with
      | nil => simp [eq]
      | cons c rem => cases rem <;> simp [eq]

theorem resume_poly : ComputableInPolyTime resume S O := by
  have chosen : ComputableInPolyTime pick S (encOption D) :=
    findWithInput (fst G T) atDegreeThree_poly
  exact (optionElimWithInput (body := tryTable) chosen (const none) tryTable_poly).of_enc_eq
    (fun s => by cases h : pick s <;> simp [resume,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.Ternary
