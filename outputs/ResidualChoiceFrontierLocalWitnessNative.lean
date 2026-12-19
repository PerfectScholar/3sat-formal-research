import ResidualChoiceFrontierLocalWitnessRun

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticScope (overwrite bucket outside)

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev D := encPair T (encPair T T)
private abbrev X := encPair encNat D
private abbrev H := encPair X W
private abbrev Z := encPair N W
private abbrev K := encPair T (encPair Z (encPair encNat V))
private abbrev S := encPair F encNat

theorem triples_poly : ComputableInPolyTime triples F (encList D) := by
  let i := encPair F T
  let j := encPair i T
  let a := (fst j T).fst'.snd'
  let b := (fst j T).snd'
  let c := snd j T
  have third := mapWithInput (f := fun (p : (Network × Table) × Table) c => (p.1.2,p.2,c))
    (fst i T).fst' (a.prod (b.prod c))
  have second := flatMapWithInput (f := fun (p : Network × Table) b => p.1.map fun c => (p.2,b,c))
    (fst F T) third
  exact flatMapWithInput (f := fun (ts : Network) a => ts.flatMap fun b => ts.map fun c => (a,b,c)) id' second

private theorem picked_poly : ComputableInPolyTime picked D F := by
  let f := fst T (encPair T T)
  let g := snd T (encPair T T)
  exact cons' f (cons' g.fst' (cons' g.snd' (const ([] : Network))))

private theorem visible_poly : ComputableInPolyTime (fun p : Nat × Triple => visible p.1 p.2) X N :=
  filterWithInput (test := fun (p : Nat × Triple) n => n != p.1)
    (names_poly.comp (picked_poly.comp (snd encNat D)))
    (bool_not.comp (beq (snd X encNat) (fst X encNat).fst'))

private theorem evalPinned_poly :
    ComputableInPolyTime (fun p : Table × (List Nat × Word) × Nat × Value =>
      eval p.1 (overwrite (read p.2.1.1 p.2.1.2) p.2.2.1 p.2.2.2)) K encBool := by
  let base := fst K encNat
  let u := snd K encNat
  let val := base.snd'.snd'.snd'
  have lookup := read_poly.comp (base.snd'.fst'.prod u)
  have patched := (beq u base.snd'.snd'.fst').ite val lookup
  have projected := mapWithInput (f := fun (p : Table × (List Nat × Word) × Nat × Value) u =>
    overwrite (read p.2.1.1 p.2.1.2) p.2.2.1 p.2.2.2 u)
    (fst T (encPair Z (encPair encNat V))).fst' patched
  exact contains (fst T (encPair Z (encPair encNat V))).snd' projected

theorem localTest_poly :
    ComputableInPolyTime (fun p : (Nat × Triple) × Word => test p.1.1 p.1.2 (read (visible p.1.1 p.1.2) p.2))
      H encBool := by
  let p := fst X W
  let t := p.snd'
  let ns := (visible_poly.comp p).prod (snd X W)
  have first := evalPinned_poly.comp (t.fst'.prod (ns.prod (p.fst'.prod (const (none : Value)))))
  have second := evalPinned_poly.comp (t.snd'.fst'.prod (ns.prod (p.fst'.prod (const (some false)))))
  have third := evalPinned_poly.comp (t.snd'.snd'.prod (ns.prod (p.fst'.prod (const (some true)))))
  exact bool_or' first (bool_or' second third)

private theorem samples_poly (cap : Nat) : ComputableInPolyTime (samples cap) N (encList W) := by
  have offered := (ConsequenceClosure.shortWords_poly V cap).comp (const (encIn := N) palette)
  have same := beq ((length_list V).comp (snd N W)) ((length_list encNat).comp (fst N W))
  exact filterWithInput (test := fun (ns : List Nat) w => w.length == ns.length) offered same

theorem localTable_poly (carry : Nat) :
    ComputableInPolyTime (fun p : Nat × Triple => localTable carry p.1 p.2) X T := by
  have rows := filterWithInput (test := fun (p : Nat × Triple) w => test p.1 p.2 (read (visible p.1 p.2) w))
    ((samples_poly carry).comp visible_poly) localTest_poly
  exact visible_poly.prod rows

private theorem touches_poly :
    ComputableInPolyTime (fun p : (Network × Nat) × Table => p.2.1.contains p.1.2)
      (encPair S T) encBool :=
  contains (snd S T).fst' (fst S T).snd'

private theorem bucket_poly :
    ComputableInPolyTime (fun p : Network × Nat => bucket p.1 p.2) S F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => t.1.contains p.2)
    (fst F encNat) touches_poly
  exact raw.of_enc_eq (fun _ => rfl)

private theorem outside_poly :
    ComputableInPolyTime (fun p : Network × Nat => outside p.1 p.2) S F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => !t.1.contains p.2)
    (fst F encNat) (bool_not.comp touches_poly)
  exact raw.of_enc_eq (fun _ => rfl)

theorem tryAt_poly (carry : Nat) :
    ComputableInPolyTime (fun p : Network × Nat => tryAt carry p.1 p.2) S (encOption F) := by
  let ctx := fst S D
  let q := snd S D
  have offered := triples_poly.comp bucket_poly
  have test := unary_le' ((length_list encNat).comp (visible_poly.comp (ctx.snd'.prod q))) (const carry)
  have all := allWithInput (test := fun (p : Network × Nat) q => decide ((visible p.2 q).length ≤ carry))
    offered test
  have nonempty := unary_lt' (const 0) ((length_list T).comp bucket_poly)
  have listTest (ts : Network) : (!ts.isEmpty) = decide (0 < ts.length) := by cases ts <;> rfl
  have present : ComputableInPolyTime (fun p : Network × Nat => !(bucket p.1 p.2).isEmpty) S encBool :=
    nonempty.of_enc_eq (fun p => congrArg encBool (listTest (bucket p.1 p.2)))
  have made := mapWithInput (f := fun (p : Network × Nat) q => localTable carry p.2 q)
    offered ((localTable_poly carry).comp (ctx.snd'.prod q))
  have out := (AutarkyProfile.dedup_poly T).comp (listAppend' made outside_poly)
  exact (bool_and' present all).ite ((optionSome F).comp out) (const none)

private theorem find_bind {B C : Type} (xs : List B) (f : B → Option C) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

private theorem select_poly (carry : Nat) : ComputableInPolyTime (select carry) F (encOption F) := by
  have first := findWithInput (test := fun ts v => (tryAt carry ts v).isSome)
    names_poly (optionIsSome (tryAt_poly carry))
  refine (first.optionElimWithInput (body := fun ts v => tryAt carry ts v)
    (const none) (tryAt_poly carry)).of_enc_eq ?_
  intro ts
  rw [select,← find_bind]
  cases (names ts).find? (fun v => (tryAt carry ts v).isSome) <;> rfl

private theorem advance_poly (carry : Nat) : ComputableInPolyTime (advance carry) F F :=
  optionGetDWithInput (select_poly carry) id'

theorem tablePool_poly (carry : Nat) : ComputableInPolyTime (tablePool carry) N F := by
  let B := encList (encList W)
  let L := encPair N N
  let words := ConsequenceClosure.shortWords palette carry
  let rows := ConsequenceClosure.shortWords words words.length
  let candidates : ComputableInPolyTime (fun _ : List Nat × List Nat => rows) L B := const rows
  have label := mapWithInput (f := fun (p : List Nat × List Nat) rs => (p.2,rs))
    candidates ((fst L (encList W)).snd'.prod (snd L (encList W)))
  exact flatMapWithInput (f := fun (_ : List Nat) ns => rows.map fun rs => (ns,rs))
    (ConsequenceClosure.shortWords_poly encNat carry) label

set_option maxHeartbeats 1400000 in
theorem close_poly (carry : Nat) : ComputableInPolyTime (close carry) F F := by
  let envelope (ts : Network) := ts ++ tablePool carry (names ts)
  have pool := listAppend' (id' (encIn := F)) ((tablePool_poly carry).comp names_poly)
  let inv (source : Network) (_ : Nat) (state : Network) := PoolInvariant carry source state
  have bits := pool.polyBounded_length
  have rate : PolyBounded (fun ts => (F ts).length) (fun ts => (F (envelope ts)).length * (2 * (F (envelope ts)).length + 1)) :=
    bits.mul (((PolyBounded.const 2).mul bits).add (PolyBounded.const 1))
  have counted := (length_list encNat).comp names_poly
  refine (iterate_spec counted (AutarkyProfile.dedup_poly T) (advance_poly carry) inv
    (initial_pool carry) (fun _ _ _ _ prev => advance_pool prev) rate ?_).1
  intro source i state _ yes
  have size := (yes.1.length_le_of_subset yes.2.1).trans (length_le_length_encList T (envelope source))
  have elem (f : Table) (used : f ∈ state) : (T f).length ≤ (F (envelope source)).length :=
    SizedListEncoding.length_elem_le (encA := T) (encL := F) _ _ (yes.2.1 used)
  exact (length_encList_le T _ elem).trans (Nat.mul_le_mul_right _ size)

attribute [local irreducible] close RowProjection.decideFactor

set_option maxHeartbeats 1400000 in
theorem decideLocal_poly (carry : Nat) : ComputableInPolyTime (decideLocal carry) F (encOption encBool) := by
  change ComputableInPolyTime (RowProjection.decideFactor (carry+1) carry ∘ close carry) F (encOption encBool)
  exact (RowProjection.decideFactor_poly (carry+1) carry).comp (close_poly carry)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness
