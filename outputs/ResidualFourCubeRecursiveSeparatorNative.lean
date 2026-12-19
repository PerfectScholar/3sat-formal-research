import ResidualFourCubeRecursiveSeparatorSummary

namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Unate (Phases)

private abbrev C := encCNF
private abbrev F := Unate.encPhases
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev K := encList N
private abbrev T := encPair K (encList C)
private abbrev G := Guarded.encQuery
private abbrev FS := encList F
private abbrev X := encPair G FS
private abbrev Q := FourCube.encQuad
private abbrev J := encPair N (encPair X X)
private abbrev O := encOption C

abbrev encEntry {A : Type} (e : A ↪ List Bool) := encPair K e
abbrev encPacket {A : Type} (e : A ↪ List Bool) := encPair B (encList (encOption (encEntry e)))
abbrev encCut {A : Type} (e : A ↪ List Bool) := encPair N (encPair (encPacket e) (encPacket e))
abbrev encNode {A Lf : Type} (l : Lf ↪ List Bool) (e : A ↪ List Bool) := encPair (encOption l) (encOption (encCut e))

def encSkeleton : (k : Nat) → Skeleton k ↪ List Bool
  | 0 => F
  | k+1 => encNode F (encSkeleton k)

def encProgram : (k : Nat) → Program k ↪ List Bool
  | 0 => T
  | k+1 => encNode T (encProgram k)

private theorem option_map_poly {A D : Type} {f : A → D} {a : A ↪ List Bool} {d : D ↪ List Bool}
    (poly : ComputableInPolyTime f a d) :
    ComputableInPolyTime (Option.map f) (encOption a) (encOption d) :=
  optionMapWithInput (f := fun _ x => f x) id' (poly.comp (snd (encOption a) a))

theorem collect_poly {A : Type} {a : A ↪ List Bool} {next : Phases → Option A}
    (h : ComputableInPolyTime next F (encOption a)) : ComputableInPolyTime (collect next) X (encPacket a) := by
  let vars := CNF.computableInPolyTime_distinctVars N
  let names := listAppend' (vars.comp (fst C C)) (vars.comp (snd C C))
  have entry := optionMapWithInput (f := fun p x => (Unate.names p,x)) h
    ((names.comp (fst F a)).prod (snd F a))
  have valid := ComponentFrames.noEmpty_poly.comp (ComponentFrames.frame_poly.comp (fst G FS))
  exact valid.prod ((map entry).comp (snd G FS))

theorem complete_poly {A : Type} (a : A ↪ List Bool) : ComputableInPolyTime complete (encPacket a) B := by
  let op := encOption (encEntry a)
  let P := encPacket a
  exact allWithInput (test := fun (_ : Packet A) t => t.isSome) (snd B (encList op))
    (optionIsSome (snd P op))

private theorem cuts_poly {A : Type} {a : A ↪ List Bool} {next : Phases → Option A}
    (h : ComputableInPolyTime next F (encOption a)) :
    ComputableInPolyTime (cuts next) F (encList (encCut a)) := by
  have both := (Separator.after_poly false).prod (Separator.after_poly true)
  have trial := (snd F N).prod both
  have names := (CNF.computableInPolyTime_distinctVars N).comp (listAppend' (fst C C) (snd C C))
  have candidates := mapWithInput (f := fun p v => Separator.trial p v) names trial
  let j := id' (encIn := J)
  have step := collect_poly h
  have gather := j.fst'.prod ((step.comp j.snd'.fst').prod (step.comp j.snd'.snd'))
  exact (map gather).comp candidates

private theorem good_poly {A : Type} (a : A ↪ List Bool) : ComputableInPolyTime good (encCut a) B := by
  let p := snd N (encPair (encPacket a) (encPacket a))
  exact bool_and' ((complete_poly a).comp p.fst') ((complete_poly a).comp p.snd')

private theorem findCut_poly {A : Type} {a : A ↪ List Bool} {next : Phases → Option A}
    (h : ComputableInPolyTime next F (encOption a)) :
    ComputableInPolyTime (findCut next) F (encOption (encCut a)) :=
  findWithInput (test := fun (_ : Phases) t => good t) (cuts_poly h) ((good_poly a).comp (snd F (encCut a)))

theorem discover_poly (k : Nat) : ComputableInPolyTime (discover k) F (encOption (encSkeleton k)) := by
  induction k with
  | zero => exact ComponentFrames.localRoom_poly.ite (optionSome F) (const none)
  | succ k ih =>
    let a := encSkeleton k
    let S := encNode F a
    have yes : ComputableInPolyTime (fun p : Phases => (some p,none)) F S :=
      (optionSome F).prod (const none)
    have skip : ComputableInPolyTime (fun p : Phases × Cut (Skeleton k) => (none,some p.2))
        (encPair F (encCut a)) S :=
      (const none).prod ((optionSome (encCut a)).comp (snd F (encCut a)))
    have no := optionMapWithInput (f := fun _ t => (none,some t)) (findCut_poly ih) skip
    exact ComponentFrames.localRoom_poly.ite ((optionSome S).comp yes) no

theorem mapPacket_poly {A D : Type} {a : A ↪ List Bool} {d : D ↪ List Bool} {f : A → D}
    (poly : ComputableInPolyTime f a d) : ComputableInPolyTime (mapPacket f) (encPacket a) (encPacket d) := by
  have entryMap := (fst K a).prod (poly.comp (snd K a))
  let o := encList (encOption (encEntry a))
  exact (fst B o).prod ((map (option_map_poly entryMap)).comp (snd B o))

private theorem mapCut_poly {A D : Type} {a : A ↪ List Bool} {d : D ↪ List Bool} {f : A → D}
    (poly : ComputableInPolyTime f a d) : ComputableInPolyTime (mapCut f) (encCut a) (encCut d) := by
  let p := id' (encIn := encCut a)
  have each := mapPacket_poly poly
  exact p.fst'.prod ((each.comp p.snd'.fst').prod (each.comp p.snd'.snd'))

theorem materialize_poly (k : Nat) : ComputableInPolyTime (materialize k) (encSkeleton k) (encProgram k) := by
  induction k with
  | zero => exact ComponentFrames.table_poly
  | succ k ih =>
    let p := id' (encIn := encNode F (encSkeleton k))
    exact ((option_map_poly ComponentFrames.table_poly).comp p.fst').prod
      ((option_map_poly (mapCut_poly ih)).comp p.snd')

theorem checkPacket_poly {A : Type} {a : A ↪ List Bool} {f : A → Clause Nat → Bool}
    (poly : ComputableInPolyTime (fun p : A × Clause Nat => f p.1 p.2) (encPair a R) B) :
    ComputableInPolyTime (fun p : Packet A × Clause Nat => checkPacket f p.1 p.2) (encPair (encPacket a) R) B := by
  let P := encPacket a
  let I := encPair P R
  let V := encEntry a
  let member := encOption V
  let X := encPair I member
  let y := fst X V
  let elt := snd X V
  have pins := ComponentFrames.clip_poly.comp (elt.fst'.prod y.fst'.snd')
  have work : ComputableInPolyTime (fun p : ((Packet A × Clause Nat) × Option (Entry A)) × Entry A =>
      f p.2.2 (ComponentFrames.clip p.2.1 p.1.1.2)) (encPair X V) B :=
    poly.comp (elt.snd'.prod pins)
  have one := optionElimWithInput
    (body := fun (p : (Packet A × Clause Nat) × Option (Entry A)) t => f t.2 (ComponentFrames.clip t.1 p.1.2))
    (snd I member) (const false) work
  have tests := allWithInput (test := fun (p : Packet A × Clause Nat) e =>
    e.elim false (fun t => f t.2 (ComponentFrames.clip t.1 p.2))) (fst P R).snd' one
  exact bool_and' (fst P R).fst' (bool_and' (ComponentFrames.consistent_poly.comp (snd P R)) tests)

private theorem checkCut_poly {A : Type} {a : A ↪ List Bool} {f : A → Clause Nat → Bool}
    (poly : ComputableInPolyTime (fun p : A × Clause Nat => f p.1 p.2) (encPair a R) B) :
    ComputableInPolyTime (fun p : Cut A × Clause Nat => checkCut f p.1 p.2) (encPair (encCut a) R) B := by
  let p := fst (encCut a) R
  let pins (b : Bool) := cons' (p.fst'.prod (const b)) (snd (encCut a) R)
  have check := checkPacket_poly poly
  exact bool_or' (check.comp (p.snd'.fst'.prod (pins false))) (check.comp (p.snd'.snd'.prod (pins true)))

set_option maxHeartbeats 900000 in
theorem evaluate_poly (k : Nat) :
    ComputableInPolyTime (fun p : Program k × Clause Nat => evaluate k p.1 p.2) (encPair (encProgram k) R) B := by
  induction k with
  | zero => exact ComponentFrames.localCheck_poly
  | succ k ih =>
    let e := encCut (encProgram k)
    let z := encNode T (encProgram k)
    let X := encPair z R
    let f := fst z R
    let pins := snd z R
    have viaCut : ComputableInPolyTime (fun p : (Program (k+1) × Clause Nat) × Cut (Program k) =>
        checkCut (evaluate k) p.2 p.1.2) (encPair X e) B :=
      (checkCut_poly ih).comp ((snd X e).prod (fst X e).snd')
    have branch := optionElimWithInput (body := fun (p : Program (k+1) × Clause Nat) c => checkCut (evaluate k) c p.2)
      f.snd' (const false) viaCut
    have direct : ComputableInPolyTime (fun p : (Program (k+1) × Clause Nat) × ComponentFrames.Table =>
        ComponentFrames.localCheck p.2 p.1.2) (encPair X T) B :=
      ComponentFrames.localCheck_poly.comp ((snd X T).prod (pins.comp (fst X T)))
    apply (optionElimWithInput (body := fun (p : Program (k+1) × Clause Nat) t => ComponentFrames.localCheck t p.2)
      f.fst' branch direct).of_enc_eq
    intro p
    have status : p.1.1 = none ∨ ∃ t,p.1.1 = some t := by cases p.1.1 <;> simp
    rcases status with h | ⟨t,h⟩ <;> simp [evaluate,h]

private theorem assembled_poly (k : Nat) :
    ComputableInPolyTime (assembled k) G (encPacket (encSkeleton k)) :=
  (collect_poly (discover_poly k)).comp (id'.prod ComponentFrames.parts_poly)

private theorem ready_poly {A : Type} (a : A ↪ List Bool) : ComputableInPolyTime ready (encPair G (encPacket a)) B := by
  let q := fst G (encPacket a)
  have thin := (computableInPolyTime_all_length_le 2).comp q.fst'
  have wide := (computableInPolyTime_all_length_le 3).comp q.snd'.fst'
  exact bool_and' thin (bool_and' wide ((complete_poly a).comp (snd G (encPacket a))))

private theorem prepared_poly (k : Nat) :
    ComputableInPolyTime (prepared k) (encPair G (encPacket (encSkeleton k))) (encPair R (encPair Q (encPacket (encProgram k)))) := by
  let a := encPacket (encSkeleton k)
  let q := fst G a
  have al := Guarded.alphabet_poly.comp q
  have table := (mapPacket_poly (materialize_poly k)).comp (snd G a)
  exact al.prod (q.snd'.snd'.prod table)

private theorem checked_poly (k : Nat) :
    ComputableInPolyTime (checked k) (encPair (encPair R (encPair Q (encPacket (encProgram k)))) R) B := by
  let S := encPair R (encPair Q (encPacket (encProgram k)))
  let X := encPair S R
  let p := fst X R
  let flips := (map ComponentFrames.flip_poly).comp p.snd'
  let pins := listAppend' (snd X R) flips
  have tryTerm := (checkPacket_poly (evaluate_poly k)).comp (p.fst'.snd'.snd'.prod pins)
  have alts := ComponentFrames.terms_poly.comp (fst S R).snd'.fst'
  exact bool_not.comp (anyWithInput (test := fun (p : Prepared k × Clause Nat) t =>
    checkPacket (evaluate k) p.1.2.2 (t ++ p.2.map Unate.flip)) alts tryTerm)

theorem summary_poly (k : Nat) : ComputableInPolyTime (summary k) (encPair G (encPacket (encSkeleton k))) C := by
  let scope := fst R (encPair Q (encPacket (encProgram k)))
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp scope
  exact (filterWithInput (test := fun (p : Prepared k) r => checked k (p,r)) candidates (checked_poly k)).comp
    (prepared_poly k)

theorem synth_poly (k : Nat) : ComputableInPolyTime (synth k) G O := by
  let sc := encPacket (encSkeleton k)
  have finish : ComputableInPolyTime Guarded.finish G O :=
    Guarded.witness_poly.ite (const none) ((optionSome C).comp (fst C (encPair C Q)))
  have run := (ready_poly (encSkeleton k)).ite (finish.comp ((summary_poly k).prod (fst G sc).snd')) (const none)
  exact run.comp (id'.prod (assembled_poly k))

def decideQuery (k : Nat) (q : Guarded.Query) : Option Bool :=
  let input := (q,assembled k q)
  if ready input then some (!checked k (prepared k input,[])) else none

theorem decideQuery_of_ready {k : Nat} {q : Guarded.Query} (ok : ready (q,assembled k q) = true) :
    ∃ b,decideQuery k q = some b :=
  ⟨!checked k (prepared k (q,assembled k q),[]),by simp only [decideQuery,ok,ite_true]⟩

theorem decideQuery_exact {k : Nat} {q : Guarded.Query} {b : Bool}
    (out : decideQuery k q = some b) : b = true ↔ ∃ a,Guarded.Holds q a := by
  dsimp only [decideQuery] at out
  split at out
  · rename_i ok
    have equal := Option.some.inj out
    subst b
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    have tested := checked_exact ok []
    constructor
    · intro no
      by_contra missing
      exact no (tested.mpr (fun a has => (missing ⟨a,has⟩).elim))
    · rintro ⟨a,has⟩ hit
      exact Bool.false_ne_true (tested.mp hit a has)
  · contradiction

theorem decideQuery_poly (k : Nat) :
    ComputableInPolyTime (decideQuery k) G (encOption B) := by
  have verdict := (checked_poly k).comp ((prepared_poly k).prod (const []))
  have answer := (optionSome B).comp (bool_not.comp verdict)
  have run := (ready_poly (encSkeleton k)).ite answer (const none)
  exact run.comp (id'.prod (assembled_poly k))

end CanonicalResidual.FourCube.RecursiveSeparator
