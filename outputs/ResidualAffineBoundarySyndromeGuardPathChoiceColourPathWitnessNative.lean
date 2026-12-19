import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessSearch

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.Orbit (kernel_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1350000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encList E
private abbrev V := encList N
private abbrev ON := encOption N
private abbrev S := encPair ON B
private abbrev CellCode := encPair S S
private abbrev TC := encList CellCode
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev O := encOption Ks
private abbrev Q := encRequest

private theorem equality_poly : ComputableInPolyTime equality CellCode E := by
  let single := cons' (snd S N) (const (encOut := V) [])
  have names : ComputableInPolyTime (fun p : Signal => p.1.toList) S V := by
    let source := optionElimWithInput (body := fun (_ : Signal) n => [n]) (fst ON B) (const []) single
    exact source.of_enc_eq (fun p => by cases p.1 <;> rfl)
  let left := fst S S
  let right := snd S S
  exact encAffineEquation_mk_polyTime N (listAppend' (names.comp left) (names.comp right))
    (bool_not.comp (beq left.snd' right.snd'))

theorem offers_poly : ComputableInPolyTime offers TC G :=
  (map (AffineWidthTwo.negate_poly.comp equality_poly)).of_enc_eq
    (fun _ => by simp [offers,denial,List.map_map,Function.comp_def])

private theorem pivot_poly : ComputableInPolyTime (fun e : Eqn => (⟨e.vars,true⟩ : Eqn)) E E := by
  have support : ComputableInPolyTime (fun e : Eqn => e.vars) E V := by fun_prop
  exact encAffineEquation_mk_polyTime N support (const true)

private abbrev F := encPair G (encPair G E)
private abbrev GG := encPair G G

theorem free_poly : ComputableInPolyTime (fun p : Equations × Equations × Eqn => free p.1 p.2.1 p.2.2) F B := by
  let back := snd G (encPair G E)
  let homogeneous := kernel_poly.comp (listAppend' (fst G (encPair G E)) back.fst')
  exact XORSAT.computableInPolyTime_solve.comp (cons' (pivot_poly.comp back.snd') homogeneous)

theorem independent_poly :
    ComputableInPolyTime (fun p : Equations × Equations => independent p.1 p.2) GG B := by
  let tag := encPair E U
  let p := fst GG tag
  let r := snd GG tag
  let after := listDropWithInput p.snd' (unary_add' r.snd' (const 1))
  let ask := free_poly.comp (p.fst'.prod (after.prod r.fst'))
  exact allWithInput (test := fun (p : Equations × Equations) (r : Eqn × Nat) => free p.1 (p.2.drop (r.2+1)) r.1)
    ((zipIdx E).comp (snd G G)) ask

private abbrev BG := encPair encBank G

theorem covers_poly : ComputableInPolyTime (fun p : Bank × Equations => covers p.1 p.2) BG B := by
  let root := fst (encPair BG TC) E
  let test := contains root.fst'.snd' (snd (encPair BG TC) E)
  let onRow := anyWithInput (test := fun (p : (Bank × Equations) × Track) r => p.1.2.contains r)
    (offers_poly.comp (snd BG TC)) test
  exact allWithInput (test := fun (p : Bank × Equations) t => (offers t).any p.2.contains)
    (fst encBank G) onRow

theorem choices_poly : ComputableInPolyTime (fun p : Query × Nat => choices p.1 p.2)
    (encPair Q N) Ks := by
  let p := fst Q N
  let r := snd Q N
  let track := listGetD_binary (encA := TC) [] p.snd' r
  let indices := unary_range' ((length_list CellCode).comp track)
  let i := unary_to_binary.comp (snd (encPair Q N) U)
  exact (mapWithInput (f := fun (p : Query × Nat) i => (p.2,i)) indices
    ((fst (encPair Q N) U).snd'.prod i)).of_enc_eq (fun _ => by simp [choices])

theorem catalog_poly : ComputableInPolyTime catalog Q Ks := by
  let ids := unary_range' ((length_list TC).comp (snd encSystem encBank))
  let index := unary_to_binary.comp (snd Q U)
  exact (flatMapWithInput (f := choices) ids (choices_poly.comp ((fst Q U).prod index))).of_enc_eq
    (fun _ => by simp [catalog])

theorem equationAt_poly : ComputableInPolyTime (fun p : Query × Pick => equationAt p.1 p.2)
    (encPair Q K) E := by
  let p := fst Q K
  let i := snd Q K
  let path := listGetD_binary (encA := TC) [] p.snd' i.fst'
  exact listGetD_binary (encA := E) ⟨[],false⟩ (offers_poly.comp path) i.snd'

theorem rowsAt_poly : ComputableInPolyTime (fun p : Query × Picks => rowsAt p.1 p.2)
    (encPair Q Ks) G := by
  let p := fst (encPair Q Ks) K
  let emit := equationAt_poly.comp (p.fst'.prod (snd (encPair Q Ks) K))
  exact mapWithInput (f := fun (q : Query × Picks) k => equationAt q.1 k) (snd Q Ks) emit

private abbrev Take := encPair Q (encPair G N)

attribute [local irreducible] ComputableInPolyTime encPair encList equationAt choices free in
private theorem takeOne_poly :
    ComputableInPolyTime (fun s : Query × Equations × Nat => takeOne s.1 s.2.1 s.2.2) Take (encOption K) := by
  let queue := choices_poly.comp ((fst Q (encPair G N)).prod (snd Q (encPair G N)).snd')
  let q := fst Take K
  let pick := equationAt_poly.comp (q.fst'.prod (snd Take K))
  let gate := free_poly.comp (q.fst'.fst'.prod (q.snd'.fst'.prod pick))
  exact findWithInput (test := fun (s : Query × Equations × Nat) p => free s.1.1 s.2.1 (equationAt s.1 p)) queue gate

private abbrev Search := encPair Q (encPair Ks N)

attribute [local irreducible] ComputableInPolyTime encPair encList rowsAt takeOne in
private theorem greedy_poly :
    ComputableInPolyTime (fun s : Query × Picks × Nat => greedy s.1 s.2.1 s.2.2) Search O := by
  let q := fst Q (encPair Ks N)
  let ps := (snd Q (encPair Ks N)).fst'
  let index := (snd Q (encPair Ks N)).snd'
  let current := rowsAt_poly.comp (q.prod ps)
  let found := takeOne_poly.comp (q.prod (current.prod index))
  exact optionMapWithInput (f := fun (p : Query × Picks × Nat) x => x :: p.2.1) found
    (cons' (snd Search K) (fst Search K).snd'.fst')

private abbrev Slot := encPair K U
private abbrev Exchange := encPair Search Slot
private abbrev SwapContext := encPair Q (encPair Ks (encPair N N))
private abbrev Trial := encPair SwapContext K

theorem erase_poly : ComputableInPolyTime (fun p : Picks × Nat => p.1.eraseIdx p.2)
    (encPair Ks U) Ks := by
  let ps := fst Ks U
  let i := snd Ks U
  exact (listAppend' (listTakeWithInput ps i) (listDropWithInput ps (unary_add' i (const 1)))).of_enc_eq
    (fun p => congrArg Ks (List.eraseIdx_eq_take_drop_succ ..))

attribute [local irreducible] ComputableInPolyTime encPair encList equationAt rowsAt takeOne free in
private theorem trySwap_poly :
    ComputableInPolyTime
      (fun p : (Query × Picks × Nat × Nat) × Pick => tryOne p.1.1 p.1.2.1 p.1.2.2.2 p.2) Trial O := by
  let prior := fst SwapContext K
  let q := prior.fst'
  let rest := prior.snd'.fst'
  let pick := snd SwapContext K
  let base := rowsAt_poly.comp (q.prod rest)
  let new := equationAt_poly.comp (q.prod pick)
  let ready := free_poly.comp (q.fst'.prod (base.prod new))
  let alter := takeOne_poly.comp (q.prod ((cons' new base).prod prior.snd'.snd'.snd'))
  let r := fst Trial K
  let changed := optionMapWithInput (f := fun (p : (Query × Picks × Nat × Nat) × Pick) x =>
    p.2 :: x :: p.1.2.1) alter (cons' r.snd' (cons' (snd Trial K) r.fst'.snd'.fst'))
  exact ready.ite changed (const none)

attribute [local irreducible] ComputableInPolyTime encPair encList List.eraseIdx tryOne choices in
private theorem replaceOne_poly :
    ComputableInPolyTime (fun p : (Query × Picks × Nat) × (Pick × Nat) =>
      replaceOne p.1.1 p.1.2.1 p.1.2.2 p.2) Exchange O := by
  let left := fst Search Slot
  let right := snd Search Slot
  let rest := erase_poly.comp (left.snd'.fst'.prod right.snd')
  let context := left.fst'.prod (rest.prod (left.snd'.snd'.prod right.fst'.fst'))
  let choices := choices_poly.comp ((fst Q (encPair Ks (encPair N N))).prod
    (snd Q (encPair Ks (encPair N N))).snd'.fst')
  let aim := findSome_poly (offer := fun (p : Query × Picks × Nat × Nat) k =>
    tryOne p.1 p.2.1 p.2.2.2 k) choices trySwap_poly
  exact (aim.comp context).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList greedy replaceOne in
private theorem augment_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => augment p.1 p.2.1 p.2.2) Search O := by
  let slots := (zipIdx K).comp (snd Q (encPair Ks N)).fst'
  let second := findSome_poly (offer := fun (p : Query × Picks × Nat) old => replaceOne p.1 p.2.1 p.2.2 old)
    slots replaceOne_poly
  let routine := optionElimWithInput
    (body := fun (_ : Query × Picks × Nat) out => some out) greedy_poly second ((optionSome Ks).comp (snd Search Ks))
  exact routine.of_enc_eq (fun p => by
    cases prior : greedy p.1 p.2.1 p.2.2 <;> simp [augment,prior])

attribute [local irreducible] ComputableInPolyTime encPair encList encOption augment in
private theorem tick_poly :
    ComputableInPolyTime (fun p : (Query × Option Picks) × Nat => tick p.1.1 p.1.2 p.2)
      (encPair (encPair Q O) U) O := by
  let I := encPair (encPair Q O) U
  let context := fst I Ks
  let r := unary_to_binary.comp context.snd'
  let arg := context.fst'.fst'.prod ((snd I Ks).prod r)
  have run : ComputableInPolyTime (fun (p : (Query × Option Picks) × Nat) =>
      p.1.2.elim none (fun xs => augment p.1.1 xs p.2)) I O :=
    optionElimWithInput (body := fun (p : (Query × Option Picks) × Nat) xs => augment p.1.1 xs p.2)
      (fst (encPair Q O) U).snd' (const none) (augment_poly.comp arg)
  exact run.of_enc_eq (fun p => by cases p.1.2 <;> simp [tick])

private def growth (q : Query) : Nat := 4*(Ks (catalog q)).length+2

private theorem tick_growth (q : Query) (ps : Option Picks) (r : Nat) :
    (O (tick q ps r)).length ≤ (O ps).length + growth q := by
  cases ps with
  | none => exact Nat.le_add_right _ _
  | some old =>
    cases hit : augment q old r with
    | none =>
      simp only [tick,Option.bind_some,hit,encOption_none,encOption_some,List.length_cons,List.length_nil]
      omega
    | some out =>
      have budget (p : Pick) (hp : p ∈ catalog q) : (K p).length ≤ (Ks (catalog q)).length :=
        length_le_encList_of_mem K hp
      simp only [tick,Option.bind_some,hit,encOption_some,List.length_cons]
      rcases augment_shape hit with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,i,rfl⟩
      · have one := budget a ha
        simp only [Ks,encList_cons,List.length_append,length_frame,growth] at *
        omega
      · have one := budget a ha
        have two := budget b hb
        have sub := length_encList_sublist K (List.eraseIdx_sublist old i)
        simp only [Ks,encList_cons,List.length_append,length_frame,growth] at *
        omega

theorem build_poly : ComputableInPolyTime build Q O := by
  let count := (length_list TC).comp (snd encSystem encBank)
  let poolSize := catalog_poly.polyBounded_length
  have size : PolyBounded (fun q : Query => (Q q).length) growth :=
    ((PolyBounded.const 4).mul poolSize).add (.const 2)
  refine foldlWithInput_of_bounded_growth (encA := U) (encL := encList U) (encB := O)
    (list := fun q => List.range q.2.length) (step := tick) (growth := growth) (const (some []))
    ⟨?_,tick_poly,inferInstance,inferInstance⟩ ⟨size,fun q ps i _ => tick_growth q ps i⟩
  exact (unary_range' count).of_enc_eq (fun _ => by simp)

theorem verified_poly : ComputableInPolyTime (fun p : Query × Picks => verified p.1 p.2)
    (encPair Q Ks) B := by
  let q := fst Q Ks
  let a := independent_poly.comp (q.fst'.prod rowsAt_poly)
  let b := covers_poly.comp (q.snd'.prod rowsAt_poly)
  exact bool_and' a b

theorem certificate_poly : ComputableInPolyTime certificate Q B := by
  let body := optionElimWithInput (body := fun q ps => verified q ps) build_poly (const false) verified_poly
  exact (bool_and' (XORSAT.computableInPolyTime_solve.comp (fst encSystem encBank)) body).of_enc_eq
    (fun q => by cases h : build q <;> simp [certificate,h])

theorem attempt_poly : ComputableInPolyTime attempt Q (encOption B) :=
  certificate_poly.ite (const (some true)) Symbolic.attempt_poly

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness
