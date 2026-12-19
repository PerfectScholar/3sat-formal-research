import ResidualPhaseChoiceTernaryDenialDiscover
import ResidualPhaseChoiceMatchingRefutationStoreNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open Ternary (Entry)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev U := encUnary
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev J := encPair V (encPair V V)
private abbrev Js := encList J
private abbrev N := encPair J U
private abbrev Ns := encList N
private abbrev Z := encOption J
private abbrev O := encOption B
private abbrev F := encPair S (encList G)

set_option maxHeartbeats 4200000
attribute [local irreducible] ComputableInPolyTime

private theorem max_list_poly : ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) (encList U) U := by
  let ks := encList U
  let p := encPair ks U
  have update := unary_max' (fst p U).snd' (snd p U)
  refine foldlWithInput_of_bounded_growth (encA := U) (encL := ks) (encB := U)
    (list := id) (step := fun (_ : List Nat) => max) (growth := fun xs => (ks xs).length)
    (const 0) ⟨id',update,inferInstance,inferInstance⟩ ⟨PolyBounded.self,?_⟩
  intro xs n x seen
  have bound : (U x).length ≤ (ks xs).length := length_le_encList_of_mem U seen
  simpa only [encUnary_apply,List.length_replicate] using
    (show max n x ≤ n + (ks xs).length from by
      have small : x ≤ (ks xs).length := by simpa only [encUnary_apply,List.length_replicate] using bound
      omega)

theorem cutoff_poly : ComputableInPolyTime cutoff G U :=
  unary_add' (max_list_poly.comp (map (snd R U))) (const 1)

theorem numbered_poly : ComputableInPolyTime
    (fun p : List Domain × List Entry => numbered p.1 p.2) (encPair G Js) Ns := by
  let k := encPair U Js
  let a := fst k N
  let e := snd k N
  have shifted := mapWithInput (f := fun (p : Nat × List Entry) e => (e.1,p.1+e.2))
    ((zipIdx J).comp (snd U Js)) (e.fst'.prod (unary_add' a.fst' e.snd'))
  apply (shifted.comp ((cutoff_poly.comp (fst G Js)).prod (snd G Js))).of_enc_eq
  intro p
  apply congrArg Ns
  apply List.ext_getElem
  · simp [numbered]
  · intro i hi hj
    simp [numbered,List.getElem_zipIdx,Nat.add_comm]

theorem new_rows_poly : ComputableInPolyTime newRows Ns G :=
  map ((const (encOut := R) selector).prod (snd J U))

theorem lookup_poly :
    ComputableInPolyTime (fun p : Numbered × Nat => lookup p.1 p.2) (encPair Ns U) Z := by
  let k := encPair Ns U
  let a := fst k N
  let e := snd k N
  have found := findWithInput (test := fun (p : Numbered × Nat) t => t.2 == p.2)
    (fst Ns U) (beq e.snd' a.snd')
  exact optionMapWithInput (f := fun (_ : Numbered × Nat) t => t.1) found e.fst'

theorem target_poly : ComputableInPolyTime (fun p : Entry × Lit => target p.1 p.2) (encPair J L) V := by
  let t := fst J L
  let x := (snd J L).fst'
  exact (beq x (const 0)).ite t.fst' ((beq x (const 1)).ite t.snd'.fst' t.snd'.snd')

theorem permits_poly :
    ComputableInPolyTime (fun p : (Relation × Numbered) × Edge => permits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair T Ns) E) B := by
  let data := encPair (encPair T (encPair Z Z)) E
  let inp := fst (encPair T Ns) E
  let edge := snd (encPair T Ns) E
  let left := lookup_poly.comp (inp.snd'.prod edge.fst'.fst')
  let right := lookup_poly.comp (inp.snd'.prod edge.snd'.fst')
  let prepare := (inp.fst'.prod (left.prod right)).prod edge
  let args := fst data J
  let info := fst (encPair T (encPair Z Z)) E
  let choices := snd (encPair T (encPair Z Z)) E
  let t := snd data J
  have plain := allowed_poly.comp (info.fst'.prod choices)
  have testB := bne args.snd'.fst' (target_poly.comp (t.prod args.snd'.snd'.snd'))
  have noneA := optionElimWithInput
    (body := fun (p : (Relation × Option Entry × Option Entry) × Edge) t => p.2.1 != target t p.2.2.2)
    info.snd'.snd' plain testB
  have testA := bne args.snd'.snd' (target_poly.comp (t.prod args.snd'.fst'.snd'))
  have someA := optionElimWithInput
    (body := fun (_ : ((Relation × Option Entry × Option Entry) × Edge) × Entry) (_ : Entry) => true)
    args.fst'.snd'.snd' testA (const true)
  have both := optionElimWithInput
    (body := fun (p : (Relation × Option Entry × Option Entry) × Edge) t =>
      p.1.2.2.elim (p.2.2 != target t p.2.1.2) (fun _ => true))
    info.snd'.fst' noneA someA
  apply (both.comp prepare).of_enc_eq
  intro p
  cases h : lookup p.1.2 p.2.1.1 <;> cases j : lookup p.1.2 p.2.2.1 <;> simp [permits,h,j]

theorem build_poly :
    ComputableInPolyTime (fun p : (Relation × Numbered) × List Domain => build p.1.1 p.1.2 p.2)
      (encPair (encPair T Ns) G) T := by
  let k := encPair (encPair T Ns) (encList V)
  let j := encPair k V
  let a := fst j V
  let b := snd j V
  let first := a.snd'
  let compat := permits_poly.comp (a.fst'.fst'.prod (first.prod b))
  have filtered := filterWithInput (test := fun (p : ((Relation × Numbered) × List Choice) × Choice) b =>
      permits p.1.1.1 p.1.1.2 p.2 b) (fst k V).snd' compat
  have add := mapWithInput (f := fun (p : ((Relation × Numbered) × List Choice) × Choice) b => (p.2,b))
    filtered (first.prod b)
  have product := flatMapWithInput (f := fun (p : (Relation × Numbered) × List Choice) a =>
      (p.2.filter (permits p.1.1 p.1.2 a)).map (a,·)) (snd (encPair T Ns) (encList V)) add
  exact product.comp ((fst (encPair T Ns) G).prod (options_poly.comp (snd (encPair T Ns) G)))

attribute [local irreducible] numbered newRows build in
theorem compile_poly :
    ComputableInPolyTime (fun p : State × List Entry => compile p.1 p.2) (encPair S Js) S := by
  let s := fst S Js
  let ns := numbered_poly.comp (s.fst'.prod (snd S Js))
  let first := (fst S Ns).fst'
  let last := snd S Ns
  let ds := listAppend' first (new_rows_poly.comp last)
  let result := build_poly.comp (((fst S Ns).snd'.prod last).prod ds)
  exact (ds.prod result).comp (s.prod ns)

private theorem outside_poly :
    ComputableInPolyTime (fun p : Entry × Domain => outside p.1 p.2) (encPair J D) B := by
  let t := fst J D
  let d := (snd J D).snd'
  exact bool_and' (bool_and' (bne d t.fst'.fst') (bne d t.snd'.fst'.fst')) (bne d t.snd'.snd'.fst')

private theorem constrain_poly :
    ComputableInPolyTime (fun p : (Relation × Entry) × Domain => constrain p.1.1 p.1.2 p.2)
      (encPair (encPair T J) D) D := by
  let w := encPair (encPair T J) D
  let p := fst w L
  let t := p.fst'.snd'
  let rel := p.fst'.fst'
  let choice := offer_poly.comp (p.snd'.prod (snd w L))
  let a := allowed_poly.comp (rel.prod (t.fst'.prod choice))
  let b := allowed_poly.comp (rel.prod (t.snd'.fst'.prod choice))
  let c := allowed_poly.comp (rel.prod (t.snd'.snd'.prod choice))
  have rest := filterWithInput (test := fun (p : (Relation × Entry) × Domain) x =>
      allowed p.1.1 p.1.2.1 (offer p.2 x) && allowed p.1.1 p.1.2.2.1 (offer p.2 x) &&
        allowed p.1.1 p.1.2.2.2 (offer p.2 x))
    (snd (encPair T J) D).fst' (bool_and' (bool_and' a b) c)
  exact rest.prod (snd (encPair T J) D).snd'

theorem query_poly : ComputableInPolyTime (fun p : State × Entry => query p.1 p.2) (encPair S J) G := by
  let k := encPair S J
  let f := fst k D
  let d := snd k D
  have survivors := filterWithInput (test := fun (p : State × Entry) d => outside p.2 d)
    (fst S J).fst' (outside_poly.comp (f.snd'.prod d))
  exact mapWithInput (f := fun (p : State × Entry) d => constrain p.1.2 p.2 d)
    survivors (constrain_poly.comp ((f.fst'.snd'.prod f.snd').prod d))

private theorem compatible_poly :
    ComputableInPolyTime (fun p : Relation × Entry => compatible p.1 p.2) (encPair T J) B := by
  let rel := fst T J
  let x := (snd T J).fst'
  let y := (snd T J).snd'.fst'
  let z := (snd T J).snd'.snd'
  let order := bool_and' (unary_lt' x.fst' y.fst') (unary_lt' y.fst' z.fst')
  let ab := allowed_poly.comp (rel.prod (x.prod y))
  let ac := allowed_poly.comp (rel.prod (x.prod z))
  let bc := allowed_poly.comp (rel.prod (y.prod z))
  exact bool_and' (bool_and' (bool_and' order ab) ac) bc

theorem candidates_poly : ComputableInPolyTime candidates S Js := by
  let boundary := encPair D (encPair D D)
  let sc := TripleExtension.scopes_poly.comp (fst G T)
  have pool := flatMapWithInput (f := fun (_ : State) b => Ternary.entries b)
    sc (Ternary.entries_poly.comp (snd S boundary))
  exact filterWithInput (test := fun (s : State) t => compatible s.2 t) pool
    (compatible_poly.comp ((fst S J).snd'.prod (snd S J)))

attribute [local irreducible] query MatchingRefutationStore.recalled MatchingRefutationStore.trial in
theorem deny_poly : ComputableInPolyTime (fun p : MatchingRefutationStore.Frame × Entry => deny p.1 p.2) (encPair F J) B := by
  let a := fst F J
  let q := query_poly.comp (a.fst'.prod (snd F J))
  let recalled := MatchingRefutationStore.recalled_poly.comp (a.snd'.prod q)
  let test := MatchingRefutationStore.trial_poly.comp (a.fst'.snd'.prod q)
  exact recalled.ite (const true) test

theorem discover_poly : ComputableInPolyTime discover F Js :=
  filterWithInput (candidates_poly.comp (fst S (encList G))) deny_poly

attribute [local irreducible] discover compile in
theorem augment_poly : ComputableInPolyTime augment F S := by
  have no : ComputableInPolyTime (fun p : State × List Entry => p.2.isEmpty) (encPair S Js) B := by fun_prop
  have branch := no.ite (fst S Js) compile_poly
  exact branch.comp ((fst S (encList G)).prod discover_poly)

theorem prepare_poly : ComputableInPolyTime prepare S S :=
  augment_poly.comp MatchingRefutationStore.sweep_poly

attribute [local irreducible] prepare MatchingRefutationStore.follow in
theorem follow_poly : ComputableInPolyTime follow S O := by
  let k := encPair S S
  have solved := MatchingRefutationStore.follow_poly.comp (snd S S)
  have fallback := MatchingRefutationStore.follow_poly.comp (fst S S)
  have result := optionElimWithInput (body := fun (_ : State × State) b => some b)
    solved fallback ((optionSome B).comp (snd k B))
  apply (result.comp (id'.prod prepare_poly)).of_enc_eq
  intro s
  cases h : MatchingRefutationStore.follow (prepare s) <;> simp [follow,h]

attribute [local irreducible] follow in
theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) O := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  have solver : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => follow (start p.1 p.2))
      (encPair C C) O := follow_poly.comp start_poly
  unfold run
  exact blocked.ite (const (some true)) solver

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial
