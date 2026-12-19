import ResidualRelativeBinaryClosurePackets
import ResidualAffinePairClosurePacketsObstruction

namespace CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source)
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open AffinePairClosurePackets.Obstruction (edge cycle equalityBoard)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (advance advance_exact advance_monotone)

set_option maxHeartbeats 9500000
set_option maxRecDepth 24000

def guarded (i : Fin 3) (s : Bool) : Clause Nat := edge i ++ [(3,s)]

def packet : CNF Nat := (List.ofFn (fun i : Fin 3 => [guarded i false,guarded i true])).flatten

def block : Block := (blocks (packet,[])).headD []

def source : Source := (AffineCoordinatePackets.board (raw block),raw block)

theorem source_member (r : Clause Nat) : r ∈ source.2 ↔ ∃ (i : Fin 3) (s : Bool),r = guarded i s := by
  have forward : source.2.all packet.contains = true := by decide +kernel
  have backward : packet.all source.2.contains = true := by decide +kernel
  have transfer : r ∈ source.2 ↔ r ∈ packet :=
    ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward r h),
      fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward r h)⟩
  rw [transfer]
  constructor
  · intro used
    obtain ⟨ls,where_,seen⟩ := List.mem_flatten.mp used
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp where_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    exact seen.elim (fun h => ⟨i,false,h⟩) (fun h => ⟨i,true,h⟩)
  · rintro ⟨i,b,rfl⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases b <;> simp⟩

private theorem source_empty : source.1 = AffineCoordinatePackets.board [] := by decide +kernel

private theorem source_board (a : Assignment) : source.1.Holds a := by
  rw [source_empty]
  exact AffineCoordinatePackets.board_sound (f := []) (by rfl)

private theorem guarded_eval (i : Fin 3) (s : Bool) (a : Assignment) :
    (guarded i s).eval a = ((edge i).eval a || (a 3 == s)) := by
  simp [guarded,edge,Clause.eval,Literal.eval,Bool.or_assoc]

theorem guard_eliminates (i : Fin 3) : PairForces source.1 (guarded i false,guarded i true) (edge i) := by
  exact eliminate_guard source.1 (edge i) 3

private theorem edge_pool (i : Fin 3) : edge i ∈ pool source := by
  have all : ∀ j : Fin 3, (pool source).contains (edge j) = true := by decide +kernel
  exact List.contains_iff_mem.mp (all i)

theorem cycle_edges_first_round (i : Fin 3) : edge i ∈ rounds source 1 := by
  apply guarded_binary_family_in_first_round (g := cycle.2) _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro r used
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp used
    simp [edge]
  · intro r used
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp used
    exact ⟨3,(source_member _).mpr ⟨j,false,rfl⟩,(source_member _).mpr ⟨j,true,rfl⟩⟩

theorem cycle_in_close (i : Fin 3) : edge i ∈ close source :=
  close_adds (edge_pool i) (List.mem_append_left _ ((source_member _).mpr ⟨i,false,rfl⟩))
    (List.mem_append_left _ ((source_member _).mpr ⟨i,true,rfl⟩)) (guard_eliminates i)

private theorem cycle_frame (i : Fin 3) : edge i ∈ AffineImplicationPackets.shortFrame (enrich source) :=
  (AffineImplicationPackets.short_frame_exact ..).mpr
    ⟨by simp [edge],edge i,List.mem_append_right _ (cycle_in_close i),fun _ h => h,fun _ _ => rfl⟩

private theorem equality_scope {e : AffineEquation Nat} (used : e ∈ equalityBoard) :
    e.vars ⊆ (AffineImplicationPackets.shortFrame (enrich source)).vars := by
  intro v hv
  have index : v < 3 := by
    simp only [equalityBoard,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp at hv <;> omega
  exact CNF.mem_vars.mpr ⟨_,cycle_frame ⟨v,index⟩,false,List.mem_cons_self⟩

theorem closure_learns_cycle {a : Assignment} (on : (AffineImplicationPackets.close (enrich source)).Holds a) :
    equalityBoard.Holds a := by
  intro e he
  apply AffineImplicationPackets.close_forces_graph (equality_scope he) _ on
  intro b model
  have meets : cycle.2.eval b = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact (CNF.eval_eq_true_iff ..).mp model _ (cycle_frame i)
  exact (AffinePairClosurePackets.Obstruction.cycle_is_affine _).mp meets e he

theorem guarded_cycle_certifies : (certify source).isSome = true := by
  apply (AffineImplicationPackets.certify_recognizes (enrich source)).mpr
  intro a on
  have yes := (AffinePairClosurePackets.Obstruction.cycle_is_affine a).mpr (closure_learns_cycle on)
  have original : source.2.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c seen
    obtain ⟨i,b,rfl⟩ := (source_member c).mp seen
    have rule := (CNF.eval_eq_true_iff ..).mp yes (edge i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simp [guarded_eval,rule]
  exact ((enrich_exact source a).mpr ⟨source_board a,original⟩).2

private def patch (a : Assignment) (m : Fin 16) (v : Nat) : Bool :=
  if v < 4 then m.val.testBit v else a v

private def mask (a : Assignment) : Fin 16 :=
  ⟨(if a 0 then 1 else 0) + (if a 1 then 2 else 0) + (if a 2 then 4 else 0) + (if a 3 then 8 else 0),by
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide⟩

private theorem mask_exact (a : Assignment) {v : Nat} (within : v < 4) :
    (mask a).val.testBit v = a v := by
  have slots : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  simp only [mask]
  rcases slots with rfl | rfl | rfl | rfl <;>
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide

private theorem patch_guard (i : Fin 3) (s : Bool) (a : Assignment) (m : Fin 16) :
    (guarded i s).eval (patch a m) = (guarded i s).eval (patch (fun _ => false) m) := by
  have left : i.val < 4 := by have := i.isLt; omega
  have right3 : (i.val+1)%3 < 3 := Nat.mod_lt _ (by decide)
  have right : (i.val+1)%3 < 4 := by omega
  simp [guarded,edge,Clause.eval,Literal.eval,patch,left,right]

private def other (m x y : Fin 16) : Fin 16 :=
  ⟨(x.val ^^^ y.val) ^^^ m.val,by
    have lt (a : Fin 16) : a.val < 2^4 := a.isLt
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (lt x) (lt y)) (lt m)⟩

private def works (i j : Fin 3) (s t : Bool) (m : Fin 16) : Bool :=
  (guarded i s).eval (patch (fun _ => false) m) && (guarded j t).eval (patch (fun _ => false) m)

private theorem span_masks :
    ∀ (i j : Fin 3) (s t : Bool) (m : Fin 16),∃ x y : Fin 16,
      (works i j s t x && works i j s t y && works i j s t (other m x y)) = true := by decide +kernel

private theorem combine_patch (a : Assignment) (x y : Fin 16) :
    (fun v => patch a x v + patch a y v + patch a (other (mask a) x y) v) = a := by
  funext v
  by_cases h : v < 4
  · have shape : (x.val ^^^ y.val) ^^^ (other (mask a) x y).val = (mask a).val := by
      change (x.val ^^^ y.val) ^^^ ((x.val ^^^ y.val) ^^^ (mask a).val) = (mask a).val
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    have bit := congrArg (fun w : Nat => w.testBit v) shape
    rw [Nat.testBit_xor,Nat.testBit_xor,mask_exact a h] at bit
    simpa only [patch,h,ite_true,Bool.add_eq_xor] using bit
  · simp only [patch,h,ite_false]
    cases a v <;> rfl

theorem pairs_span : AffinePairClosurePackets.PairSpans source := by
  intro r hr t ht a _
  obtain ⟨i,b,rfl⟩ := (source_member r).mp hr
  obtain ⟨j,c,rfl⟩ := (source_member t).mp ht
  obtain ⟨x,y,valid⟩ := span_masks i j b c (mask a)
  let z := other (mask a) x y
  refine ⟨patch a x,patch a y,patch a z,?_,combine_patch a x y⟩
  have ruled (m : Fin 16) (h : works i j b c m = true) :
      source.1.Holds (patch a m) ∧ (guarded i b).eval (patch a m) = true ∧ (guarded j c).eval (patch a m) = true := by
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨source_board _,(patch_guard i b a m).trans left,(patch_guard j c a m).trans right⟩
  obtain ⟨xy,wz⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨wx,wy⟩ := Bool.and_eq_true_iff.mp xy
  intro v listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ruled x wx
  · exact ruled y wy
  · exact ruled z wz

theorem before_no_short_frame : AffineImplicationPackets.shortFrame source = [] := by decide +kernel

theorem previous_implication_compiler_declines : AffineImplicationPackets.certify source = none := by
  have stable : AffineImplicationPackets.Stable source source.1 := by
    intro a on
    constructor
    · apply (AffineImplicationPackets.graph_exact ..).mpr
      exact AffineFrameConsequences.hull_holds (AffineImplicationPackets.short_frame_width source)
        (by simp [before_no_short_frame])
    · let old := CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.close source
      let p := CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.plan source
      have oldOn : old.Holds a := (AffinePairClosurePackets.closed_eq_of_pair_spans pairs_span a).mpr on
      have fixed : advance p old = old :=
        CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.close_fixed source
      have onStep : (advance p old).Holds a := fixed.symm ▸ oldOn
      have refines (b : Assignment) (valid : old.Holds b) : source.1.Holds b :=
        (AffinePairClosurePackets.closed_eq_of_pair_spans pairs_span b).mp valid
      exact ((advance_exact p source.1 a).mp (advance_monotone p refines onStep)).2
  cases h : AffineImplicationPackets.certify source with
  | none => rfl
  | some G =>
    let a : Assignment := fun v => v == 0
    have board := AffineImplicationPackets.close_greatest source source.1 (fun _ => id) stable a (source_board a)
    have yes : (AffineImplicationPackets.certify source).isSome = true := by simp [h]
    have res := (AffineImplicationPackets.certify_recognizes source).mp yes a board
    have bad : source.2.eval a = false := by decide +kernel
    exact Bool.noConfusion (bad.symm.trans res)

theorem guarded_cycle_verdict : solveWith 0 packet = some true := by
  obtain ⟨F,hit⟩ := Option.isSome_iff_exists.mp guarded_cycle_certifies
  let projected := AffineConditionedPackets.projectTo (BinaryComponentInterface.inside block) F
  have built : affine block = some projected := by
    change (certify source).map _ = _
    simp [hit,projected]
  have split : blocks (packet,[]) = [block] := by decide +kernel
  have h : prepare (packet,[]) = some (projected.dedup,[]) := by
    simp [prepare,split,report,built,AffinePairPackets.merge]
  have outcome : decideCut (packet,[]) = some (XORSAT.solve projected.dedup) := by
    simp [decideCut,h,AffinePairPackets.finish]
  have candidate : [] ∈ CoveredPairClosure.candidates packet := by decide +kernel
  have sat : packet.Satisfiable := ⟨fun _ => false,by decide +kernel⟩
  exact (solve_with_admits candidate outcome).trans (congrArg some ((cut_exact outcome).mpr sat))

def first : Clause Nat := [(0,true),(1,true),(3,true)]
def second : Clause Nat := [(0,true),(1,true),(3,false)]
def third : Clause Nat := [(1,false),(0,true),(2,true)]
def middle : Clause Nat := [(0,true),(1,true)]
def conclusion : Clause Nat := [(0,true),(2,true)]
def chain : Source := ([],[first,second,third])

theorem reuse_in_second_round : conclusion ∉ rounds chain 1 ∧ conclusion ∈ rounds chain 2 := by
  refine ⟨by decide +kernel,?_⟩
  change conclusion ∈ step (RelativeBinaryClosurePackets.plan chain) (rounds chain 1)
  apply step_spec.mpr
  have ready : conclusion ∈ pool chain := by decide +kernel
  have known : middle ∈ rounds chain 1 := by decide +kernel
  have premise : third ∈ chain.2 := by decide +kernel
  refine ⟨ready,.inr (.inr ⟨middle,List.mem_append_right _ known,third,List.mem_append_left _ premise,?_⟩)⟩
  intro a _ left right
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [middle,third,conclusion,Clause.eval,Literal.eval,h0,h1,h2] at left right ⊢

end CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets.Controls
