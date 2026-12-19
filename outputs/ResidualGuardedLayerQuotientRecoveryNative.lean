import ResidualGuardedLayerQuotientRecovery
import ResidualGuardedPrivateBinaryPacketsNative
import ResidualSemanticSupportBinaryQuotientNative
import ResidualNAESelectorMotifNative

namespace CanonicalResidual.GuardedLayerCut.QuotientRecovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport
open CanonicalResidual.LiteralSelector
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow_poly)
open GuardComponents (Block)
open TwoNameComponentQuotient (Names)
open ParallelBinaryPivotPackets (SplitRow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 520000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R R
private abbrev T := encList D
private abbrev E := encPair N (encPair N L)
private abbrev Es := encList E
private abbrev W := encPair Es N
private abbrev Trail := encPair Es (encPair N N)
private abbrev Cut := encPair C K
private abbrev Shape := encPair C C
private abbrev Trace := encPair K Shape
private abbrev Verdict := encOption B

attribute [local irreducible] BinaryQuotient.contract BinaryQuotient.edges in
theorem quotient_poly : ComputableInPolyTime quotient C C := by
  have keep : ComputableInPolyTime aliasRows C C :=
    filter (beq (length_list L) (const 2))
  exact BinaryQuotient.contract_poly.comp (id'.prod (BinaryQuotient.edges_poly.comp keep))

private theorem first_poly : ComputableInPolyTime firstLit R L :=
  headD (encA := L) (encL := R) ((0,false) : Literal Nat)

private theorem second_poly : ComputableInPolyTime secondLit R L := first_poly.comp (listTail L)

private theorem portless_unit_poly (b : Bool) : ComputableInPolyTime (portlessUnit b) D B := by
  let both := bool_and' ((listIsEmpty' L).comp (fst R R))
    (beq ((length_list L).comp (snd R R)) (const 1))
  exact bool_and' both (beq (first_poly.comp (snd R R)).snd' (const b))

theorem terminal_poly (b : Bool) : ComputableInPolyTime (terminal b) T N :=
  let selected := (headD (encA := D) (encL := T) (([],[]) : SplitRow)).comp (filter (portless_unit_poly b))
  (first_poly.comp selected.snd').fst'

private theorem shape_poly : ComputableInPolyTime edgeShape D B := by
  let u := beq ((length_list L).comp (fst R R)) (const 1)
  let v := beq ((length_list L).comp (snd R R)) (const 2)
  let first := first_poly.comp (snd R R)
  let second := second_poly.comp (snd R R)
  exact bool_and' (bool_and' u v) (bool_not.comp (beq first.snd' second.snd'))

private theorem read_poly : ComputableInPolyTime readEdge D E := by
  let a := first_poly.comp (snd R R)
  let b := second_poly.comp (snd R R)
  let guard := first_poly.comp (fst R R)
  exact ite' a.snd' (b.fst'.prod (a.fst'.prod guard)) (a.fst'.prod (b.fst'.prod guard))

theorem edges_poly : ComputableInPolyTime edges T Es :=
  (map read_poly).comp (filter shape_poly)

theorem next_poly :
    ComputableInPolyTime (fun p : Walk × Nat => nextName p.1 p.2) (encPair W N) N := by
  let base := fst W N
  let v := snd W N
  let prior := fst (encPair W N) E
  let candidate := snd (encPair W N) E
  let picks := filterWithInput (test := fun (p : Walk × Nat) (e : Edge) => e.1 == p.2) base.fst'
    (beq candidate.fst' prior.snd')
  let defaultEdge := (const (encOut := N) 0).prod (base.snd'.prod (const (encOut := L) (0,false)))
  let e := listHeadDWithInput picks defaultEdge
  exact ite' (beq v base.snd') base.snd' e.snd'.fst'

theorem step_poly :
    ComputableInPolyTime (fun p : Walk × Names => step p.1 p.2) (encPair W K) K := by
  let base := fst W K
  let seen := snd W K
  let current := listHeadDWithInput seen base.snd'
  exact cons' (next_poly.comp (base.prod current)) seen

private theorem next_length (w : Walk) (v : Nat) : (N (nextName w v)).length ≤ (W w).length := by
  rcases next_name_source w v with stop | ⟨e,used,eq⟩
  · rw [stop,length_encPair]
    omega
  · rw [eq,length_encPair]
    have localBound : (E e).length ≤ (Es w.1).length := length_le_encList_of_mem E used
    rw [length_encPair,length_encPair] at localBound
    omega

private theorem step_growth (w : Walk) (seen : Names) :
    (K (step w seen)).length ≤ (K seen).length + (2*(W w).length+1) := by
  have hit := next_length w (seen.headD w.2)
  simp only [step,length_encList,List.map_cons,List.sum_cons]
  omega

attribute [local irreducible] step in
theorem order_poly :
    ComputableInPolyTime (fun p : List Edge × (Nat × Nat) => order p.1 p.2.1 p.2.2) Trail K := by
  let par := (fst Es (encPair N N)).prod (snd Es (encPair N N)).snd'
  let fuel := (length_list E).comp (fst Es (encPair N N))
  let seed := cons' (snd Es (encPair N N)).fst' (const (encOut := K) [])
  have bound : PolyBounded (fun p => (Trail p).length) (fun p => 2*(W (p.1,p.2.2)).length+1) :=
    ((PolyBounded.const 2).mul par.polyBounded_length).add (.const 1)
  let walk := iterateWith_of_bounded_growth (step := step) par fuel seed step_poly bound
    (fun p seen => step_growth (p.1,p.2.2) seen)
  exact ((AutarkyProfile.dedup_poly N).comp (listReverse N)).comp walk

theorem guard_list_poly :
    ComputableInPolyTime (fun p : List Edge × Nat => guardList p.1 p.2) (encPair Es N) R := by
  let env := fst (encPair Es N) E
  let pick := filterWithInput (test := fun (p : List Edge × Nat) (e : Edge) => e.1 == p.2)
    (fst Es N) (beq (snd (encPair Es N) E).fst' env.snd')
  exact (map (snd N (encPair N L)).snd').comp pick

attribute [local irreducible] edges terminal order guardList in
theorem trace_poly : ComputableInPolyTime trace Cut Trace := by
  let traceOut := encPair Es K
  let pack := edges_poly.prod ((terminal_poly true).prod (terminal_poly false))
  let chain := edges_poly.prod (order_poly.comp pack)
  let names := snd Es K
  let beforeLast := listTakeWithInput names (unary_sub' ((length_list N).comp names) (const 1))
  let plan := mapWithInput (f := fun (p : List Edge × Names) v => guardList p.1 v) beforeLast
    (guard_list_poly.comp ((fst traceOut N).fst'.prod (snd traceOut N)))
  let context := (map (fst R R)).comp (filter ((listIsEmpty' L).comp (snd R R)))
  exact ((names.comp chain).prod ((plan.comp chain).prod context)).comp GuardComponents.splitRows_poly

theorem renamed_poly : ComputableInPolyTime (fun p : Names × Nat => renamed p.1 p.2) (encPair K N) N := by
  let scope := fst K N
  let v := snd K N
  let index := unary_to_binary.comp (idxOfWithInput scope v)
  let odd := binary_add' (binary_mul' (const 2) index) (const 1)
  let even := binary_mul' (const 2) v
  exact ite' (contains scope v) odd even

attribute [local irreducible] renamed in
theorem relabel_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => p.1.relabel (renamed p.2)) Cut C := by
  let Read := encPair K R
  let l := snd Read L
  let renamedLit := (renamed_poly.comp ((fst Read L).fst'.prod l.fst')).prod l.snd'
  let row := mapWithInput (f := fun (p : Names × Clause Nat) (l : Literal Nat) =>
    (renamed p.1 l.1,l.2)) (snd K R) renamedLit
  exact mapWithInput (f := fun (p : CNF Nat × Names) (r : Clause Nat) => r.relabel (renamed p.2))
    (fst C K) (row.comp ((fst Cut R).snd'.prod (snd Cut R)))

theorem contains_row_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => containsRow p.1 p.2) (encPair C R) B := by
  let env := fst (encPair C R) R
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) (s : Clause Nat) => NAEMotif.sameRow p.2 s)
    (fst C R) (sameRow_poly.comp (env.snd'.prod (snd (encPair C R) R)))

attribute [local irreducible] containsRow in
theorem same_formula_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => sameFormula p.1 p.2) Shape B := by
  let env := fst Shape R
  let r := snd Shape R
  let first := allWithInput (test := fun (p : CNF Nat × CNF Nat) (r : Clause Nat) => containsRow p.2 r)
    (fst C C) (contains_row_poly.comp (env.snd'.prod r))
  let second := allWithInput (test := fun (p : CNF Nat × CNF Nat) (r : Clause Nat) => containsRow p.1 r)
    (snd C C) (contains_row_poly.comp (env.fst'.prod r))
  exact bool_and' first second

attribute [local irreducible] renamed sameFormula source GuardedLayerCut.solve in
theorem check_trace_poly :
    ComputableInPolyTime (fun p : Input × (Names × Query) => checkTrace p.1 p.2)
      (encPair Cut Trace) Verdict := by
  let path := (snd Cut Trace).snd'
  let actual := relabel_poly.comp ((fst Cut Trace).fst'.prod (snd Cut Trace).fst')
  let expected := source_poly.comp path
  exact ite' (same_formula_poly.comp (actual.prod expected)) (solve_poly.comp path) (const none)

attribute [local irreducible] trace checkTrace in
theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict :=
  check_trace_poly.comp (id'.prod trace_poly)

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate quotient in
theorem route_poly : ComputableInPolyTime route C Verdict := by
  let fallback := locate_poly.comp quotient_poly
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) locate_poly fallback
    ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by cases h : locate f <;> simp [route,h,Function.comp_apply])

attribute [local irreducible] route GuardedPrivateBinaryPackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) (encPair encUnary C) Verdict := by
  let run := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (route_poly.comp (snd encUnary C)) GuardedPrivateBinaryPackets.solve_with_poly
    ((optionSome B).comp (snd (encPair encUnary C) B))
  exact run.of_enc_eq (fun p => by cases h : route p.2 <;> simp [solveWith,h,Function.comp_apply])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict :=
  solve_with_poly.comp (CheckedBinaryInterface.budget_poly.prod id')

end CanonicalResidual.GuardedLayerCut.QuotientRecovery
