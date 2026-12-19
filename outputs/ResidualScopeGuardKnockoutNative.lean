import ResidualScopeGuardKnockoutEntry
import ResidualScopeGuardKnockoutComplete

/-! Charge ordered deletion pairs, recovery, certification, and solving of the summary. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev P := encPair R R
private abbrev D := encPair P B
private abbrev DS := encList D
private abbrev E := encList C
private abbrev OE := encOption E
private abbrev Q := encPair C (encList N)
private abbrev O := encOption B
private abbrev H := encPair T C
private abbrev K := encPair C DS
private abbrev S := encPair T K

private theorem empty_poly {A : Type} [DecidableEq A] (e : A ↪ List Bool) :
    ComputableInPolyTime (List.isEmpty (α := A)) (encList e) B :=
  (decide_eq' (id' (encIn := encList e)) (const [])).of_enc_eq (fun r => by cases r <;> rfl)

private theorem guards_poly :
    ComputableInPolyTime (fun p : Block × CNF Nat => GuardComponents.guards p.1 p.2) H C := by
  let env := fst H P
  let k := (snd H P).fst'
  have included := bool_or' ((empty_poly L).comp k) (contains env.snd' k)
  have rows := filterWithInput (test := fun (p : Block × CNF Nat) (r : GuardComponents.Row) =>
    r.1.isEmpty || p.2.contains r.1) (fst T C) included
  exact (map (snd R R)).comp rows

private theorem good_poly : ComputableInPolyTime (fun p : Block × CNF Nat => good p.1 p.2) H B :=
  TwoSAT.computableInPolyTime_solve.comp guards_poly

private theorem cut_poly :
    ComputableInPolyTime (fun p : CNF Nat × Pair => cut p.1 p.2.1 p.2.2) (encPair C P) C := by
  let env := fst (encPair C P) R
  let k := snd (encPair C P) R
  have left := bool_not.comp (beq k env.snd'.fst')
  have right := bool_not.comp (beq k env.snd'.snd')
  exact filterWithInput (test := fun (p : CNF Nat × Pair) k => (k != p.2.1) && (k != p.2.2))
    (fst C P) (bool_and' left right)

attribute [local irreducible] good cut

set_option maxHeartbeats 650000 in
private theorem probe_poly : ComputableInPolyTime
    (fun p : (Block × CNF Nat) × Pair => (p.2,good p.1.1 (cut p.1.2 p.2.1 p.2.2))) (encPair H P) D := by
  let p := fst H P
  let ks := snd H P
  have rest := cut_poly.comp (p.snd'.prod ks)
  have source : ComputableInPolyTime (fun p : (Block × CNF Nat) × Pair =>
      (p.1.1,cut p.1.2 p.2.1 p.2.2)) (encPair H P) H := p.fst'.prod rest
  have entry := ks.prod (good_poly.comp source)
  exact entry.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 850000 in
theorem records_poly : ComputableInPolyTime (fun p : Block × CNF Nat => records p.1 p.2) H DS := by
  let env := fst (encPair H R) R
  let i := env.snd'
  let j := snd (encPair H R) R
  have args : ComputableInPolyTime (fun p : ((Block × CNF Nat) × Clause Nat) × Clause Nat =>
      (p.1.1,(p.1.2,p.2))) (encPair (encPair H R) R) (encPair H P) := env.fst'.prod (i.prod j)
  have row := mapWithInput (f := fun (p : (Block × CNF Nat) × Clause Nat) (j : Clause Nat) =>
     ((p.2,j),good p.1.1 (cut p.1.2 p.2 j))) (fst H R).snd' (probe_poly.comp args)
  exact flatMapWithInput (f := fun (p : Block × CNF Nat) (i : Clause Nat) => p.2.map fun j =>
     ((i,j),good p.1 (cut p.2 i j))) (snd T C) row

private theorem hit_poly :
    ComputableInPolyTime (fun p : List Probe × Pair => hit p.1 p.2.1 p.2.2) (encPair DS P) B :=
  contains (fst DS P) ((snd DS P).prod (const (encOut := B) true))

private theorem forced_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Probe => forced p.1 p.2) K C := by
  let k := snd K R
  let rs := (fst K R).snd'
  exact filterWithInput (test := fun (p : CNF Nat × List Probe) k => hit p.2 k k)
    (fst C DS) (hit_poly.comp (rs.prod (k.prod k)))

private theorem around_poly :
    ComputableInPolyTime (fun p : (CNF Nat × List Probe) × Clause Nat => around p.1.1 p.1.2 p.2)
      (encPair K R) C := by
  let env := fst (encPair K R) R
  let a := env.snd'
  let k := snd (encPair K R) R
  let rs := env.fst'.snd'
  have diagonal := hit_poly.comp (rs.prod (k.prod k))
  have side := hit_poly.comp (rs.prod (k.prod a))
  exact filterWithInput (test := fun (p : (CNF Nat × List Probe) × Clause Nat) k =>
    hit p.1.2 k k || hit p.1.2 k p.2) (fst K R).fst' (bool_or' diagonal side)

private theorem crosses_poly :
    ComputableInPolyTime (fun p : List Probe × Probe => crosses p.1 p.2) (encPair DS D) B := by
  let rs := fst DS D
  let r := snd DS D
  let a := r.fst'.fst'
  let c := r.fst'.snd'
  let p := bool_not.comp (hit_poly.comp (rs.prod (a.prod a)))
  let q := bool_not.comp (hit_poly.comp (rs.prod (c.prod c)))
  exact bool_and' (bool_and' r.snd' p) q

private abbrev Sweep := List Probe × (CNF Nat × CNF Nat)
private abbrev WS := encPair DS (encPair C C)
private abbrev WS1 := encPair WS R

private theorem sweep_poly :
    ComputableInPolyTime (fun p : Sweep => p.2.1.all (fun a => p.2.2.all (hit p.1 a))) WS B := by
  let env := fst WS1 R
  let k := env.snd'
  let j := snd WS1 R
  let rs := env.fst'.fst'
  have inner := allWithInput (test := fun (p : Sweep × Clause Nat) j => hit p.1.1 p.2 j)
    (fst WS R).snd'.snd' (hit_poly.comp (rs.prod (k.prod j)))
  exact allWithInput (test := fun (p : Sweep) a => p.2.2.all (hit p.1 a)) (snd DS (encPair C C)).fst' inner

private abbrev Test := (Block × List Probe) × (CNF Nat × CNF Nat)
private abbrev WT := encPair (encPair T DS) (encPair C C)

private theorem checkPair_poly :
    ComputableInPolyTime (fun p : Test => checkPair p.1.1 p.1.2 p.2.1 p.2.2) WT B := by
  let source := fst (encPair T DS) (encPair C C)
  let outputs := snd (encPair T DS) (encPair C C)
  let left := bool_not.comp (good_poly.comp (source.fst'.prod outputs.fst'))
  let right := bool_not.comp (good_poly.comp (source.fst'.prod outputs.snd'))
  let all := sweep_poly.comp (source.snd'.prod outputs)
  exact bool_and' (bool_and' left right) all

set_option maxHeartbeats 650000 in
private theorem recover_poly :
    ComputableInPolyTime (fun p : (Block × (CNF Nat × List Probe)) × Probe => recover p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair S D) OE := by
  let context := fst S D
  let pair := (snd S D).fst'
  have a := around_poly.comp (context.snd'.prod pair.snd')
  have c := around_poly.comp (context.snd'.prod pair.fst')
  have pack := (context.fst'.prod context.snd'.snd').prod (a.prod c)
  let out := snd (encPair T DS) (encPair C C)
  let rows := cons' out.fst' (cons' out.snd' (const (encOut := E) []))
  exact ((checkPair_poly.ite ((optionSome E).comp rows) (const none)).comp pack).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 650000 in
private theorem finish_poly :
    ComputableInPolyTime (fun p : Block × (CNF Nat × List Probe) => finish p.1 p.2.1 p.2.2) S OE := by
  let b := fst T K
  let keysAndTable := snd T K
  let must := forced_poly.comp keysAndTable
  let goodMust := good_poly.comp (b.prod must)
  have graph := findWithInput (test := crosses) (id' (encIn := DS)) crosses_poly
  have found := graph.comp keysAndTable.snd'
  have recovered := optionElimWithInput
    (body := fun (p : Block × (CNF Nat × List Probe)) (r : Probe) => recover p.1 p.2.1 p.2.2 r)
    found (const (encOut := OE) none) recover_poly
  exact goodMust.ite recovered ((optionSome E).comp (cons' must (const [])))

set_option maxHeartbeats 650000 in
theorem classify_poly : ComputableInPolyTime classify T OE := by
  have narrowed := GuardGroups.guardNarrow_poly.comp (map (snd R R))
  let withKeys := (id' (encIn := T)).prod GuardComponents.keys_poly
  let args := (fst T C).prod ((snd T C).prod records_poly)
  let decide := good_poly.ite (const (encOut := OE) (some [])) (finish_poly.comp args)
  exact (narrowed.ite (decide.comp withKeys) (const (encOut := OE) none)).of_enc_eq (fun _ => rfl)

private theorem emit_poly : ComputableInPolyTime emit E C := by
  have flatten : ComputableInPolyTime (List.flatten (α := Literal Nat)) C R :=
    (flatMapWithInput (f := fun (_ : CNF Nat) r => r) id' (snd C R)).of_enc_eq (fun p => by
      simp [List.flatMap_def])
  exact map flatten

theorem compile_poly : ComputableInPolyTime compile Q (encOption C) :=
  optionMapWithInput (f := fun (_ : Query) c => emit c) (classify_poly.comp GuardComponents.splitRows_poly)
    (emit_poly.comp (snd Q E))

private theorem fitsPair_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => fitsPair p.1 p.2) P B := by
  let env := fst (encPair P L) L
  let a := env.snd'
  let c := snd (encPair P L) L
  have check := bool_or' (bool_not.comp (beq a.fst' c.fst')) (beq a.snd' c.snd')
  have inner := anyWithInput (test := fun (p : (Clause Nat × Clause Nat) × Literal Nat) (r : Literal Nat) =>
    (p.2.1 != r.1) || (p.2.2 == r.2)) (fst P L).snd' check
  exact anyWithInput (test := fun (p : Clause Nat × Clause Nat) (l : Literal Nat) =>
    p.2.any fun r => (l.1 != r.1) || (l.2 == r.2)) (fst R R) inner

theorem smallSolve_poly : ComputableInPolyTime smallSolve C B := by
  let first := listGetDWithInput (id' (encIn := C)) (const (encOut := U) 0) []
  let second := listGetDWithInput (id' (encIn := C)) (const (encOut := U) 1) []
  let tailEmpty := (empty_poly R).comp (listTail R)
  let one := bool_not.comp ((empty_poly L).comp first)
  let pair := fitsPair_poly.comp (first.prod second)
  exact (empty_poly R).ite (const true) (tailEmpty.ite one pair)

theorem run_poly : ComputableInPolyTime run Q O := by
  have first : ComputableInPolyTime attempt Q O := optionMapWithInput (f := fun (_ : Query) c => smallSolve c) compile_poly
    (smallSolve_poly.comp (snd Q C))
  have machine := optionElimWithInput (body := fun (_ : Query) b => some b) first GuardComparable.run_poly
    ((optionSome B).comp (snd Q B))
  exact machine.of_enc_eq (fun q => by cases h : attempt q <;> simp [run,h])

theorem records_length (b : Block) (ks : CNF Nat) : (records b ks).length = ks.length ^ 2 := by
  have count (s : CNF Nat) :
      (s.flatMap fun a => ks.map fun c => ((a,c),good b (cut ks a c))).length = s.length * ks.length := by
    induction s with
    | nil => simp
    | cons a s ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [pow_two]
  exact count ks

end CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout
