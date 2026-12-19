import ResidualScopeConsistencyNative
import ResidualChoiceAffinePairNAEBarrierFano

namespace CanonicalResidual.ScopeConsistency

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock ProjectionWidth.ChoiceBipartite.SideProjection
open Cslib.Complexity

def parityRows (x y z : Nat) (charge : Bool) : CNF Nat :=
  ScopeInterface.graph x y z (fun a b => (a ^^ b) ^^ charge)

theorem parityRows_exact (a : Nat → Bool) (x y z : Nat) (charge : Bool) :
    (parityRows x y z charge).eval a = true ↔ a z = (a x ^^ a y) ^^ charge := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> cases charge <;>
    simp [parityRows,ScopeInterface.graph,ScopeInterface.phases,CNF.eval_cons,Clause.eval_cons,
      Literal.eval,hx,hy,hz]

def star (charge : Bool) : CNF Nat :=
  [[(3,false)],[(4,false)],[(5,false)],[(6,false)],[(7,false)],[(8,false)]] ++
    parityRows 3 4 0 false ++ parityRows 5 6 1 false ++ parityRows 7 8 2 charge ++
    parityRows 0 1 2 false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem star_two_passes : emptyTable (step (tables (star true))) = false ∧
    emptyTable ((step^[2]) (tables (star true))) = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 15000 in
theorem star_no_pair_merge (charge : Bool) : ScopeInterface.edges (star charge) = [] := by
  cases charge <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem star_answer (charge : Bool) : attempt (star charge) = some (!charge) := by
  have gate : NAE.SharedSelectors.widthCheck (star charge) = true := by cases charge <;> decide +kernel
  have width : ∀ r ∈ star charge, r.length ≤ 3 := by
    simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using gate
  simp only [attempt,gate,ite_true]
  cases charge
  · have ordered : checkOrder ((tables (star false)).map Prod.fst) = true := by decide +kernel
    have model : (star false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩
    have shape := (checkOrder_exact ((tables (star false)).map Prod.fst)).mp ordered
    have live : emptyTable (close (tables (star false))) = false :=
      (decide_on_order (f := star false) width shape).mpr model
    simp only [test,live,Bool.false_eq_true,ite_false,ordered,ite_true,Bool.not_false]
  · have fuel : 2 ≤ mass (tables (star true)) := by decide +kernel
    have dead := empty_close_of_prefix (ts := tables (star true)) (n := 2) fuel star_two_passes.2
    simp only [test,dead,ite_true,Bool.not_true]

theorem solves_star (charge : Bool) : run (star charge) = some (!charge) := by
  simp only [run,star_answer,Option.orElse_some]

private def pins : CNF Nat := [[(3,false)],[(4,false)],[(5,false)],[(6,false)],
  [(7,false)],[(8,false)]]

private def wideRow : Clause Nat := [(0,true),(1,true),(2,false)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem cached_star (b : Bool) : SameScopeTrim.cachedLowered (star b) = star b := by
  cases b <;> decide +kernel

private theorem binary_star (b : Bool) : PairReadback.binary (star b) = pins := by
  cases b <;> decide +kernel

private theorem terminal_declines_star (b : Bool) : PairReadback.terminal (star b) = none := by
  have present : wideRow ∈ star b := by cases b <;> decide +kernel
  have small : ∀ r ∈ PairReadback.binary (star b), r.length ≤ 2 :=
    fun _ used => of_decide_eq_true (List.mem_filter.mp used).2
  have counter : JointPivot.implies (PairReadback.binary (star b),[wideRow]) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    let a : Nat → Bool := fun v => v == 2
    let single : CNF Nat := [wideRow]
    have onPins : pins.eval a = true := by decide +kernel
    have fails : single.eval a = false := by decide +kernel
    have fits : (PairReadback.binary (star b)).eval a = true := by rwa [binary_star]
    exact Bool.false_ne_true (fails.symm.trans ((JointPivot.implies_spec _ _ small).mp h a fits))
  have survives : wideRow ∈ PairReadback.uncheckedRows (star b) :=
    List.mem_filter.mpr ⟨present,by simp [counter]⟩
  have literals : wideRow.filter (PairReadback.liveLits (star b)).contains = wideRow := by
    apply List.filter_eq_self.mpr
    intro l used
    apply List.contains_iff_mem.mpr
    have appeared := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨wideRow,present,used⟩)
    refine List.mem_filter.mpr ⟨appeared,?_⟩
    rw [PairReadback.feasible,binary_star,TwoSAT.solve_eq_true_iff]
    have short : ∀ r ∈ pins, r.length ≤ 2 := by decide +kernel
    refine ⟨fun r hr => (List.mem_append.mp hr).elim (short r) (fun h => by
      rw [List.mem_singleton.mp h]
      change 1 ≤ 2
      decide),?_⟩
    let a : Nat → Bool := fun v => (v == l.1) && l.2
    refine ⟨a,?_⟩
    simp only [wideRow,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> decide +kernel
  have inPrune : wideRow ∈ PairReadback.prune (star b) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨wideRow,survives,literals⟩)
  have wide : narrow (PairReadback.prune (star b)) = false := by
    apply Bool.eq_false_iff.mpr
    intro fit
    have short := of_decide_eq_true (List.all_eq_true.mp fit wideRow inPrune)
    simp [wideRow] at short
  simp only [PairReadback.terminal,wide,Bool.false_eq_true,ite_false]

set_option maxRecDepth 15000 in
private theorem no_center_orientation (m : Nat → Bool) :
    (Orientation.checks (parityRows 0 1 2 false)).eval m = false := by
  let a : Nat → Bool := fun v => if v = 0 then m 0 else if v = 1 then m 1 else m 2
  have labels : (Orientation.checks (parityRows 0 1 2 false)).vars ⊆ [0,1,2] := by decide +kernel
  have reads : ∀ v ∈ (Orientation.checks (parityRows 0 1 2 false)).vars, m v = a v := by
    intro v used
    have here := labels used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl <;> simp [a]
  rw [CNF.eval_congr reads]
  cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
    simp only [a,h0,h1,h2] <;> decide +kernel

private theorem horn_declines_star (b : Bool) : Orientation.decideHorn (star b) = none := by
  have impossible : ¬ Orientation.Renamable (star b) := by
    rintro ⟨a,yes⟩
    have model := (Orientation.checks_exact ..).mpr yes
    have center : (Orientation.checks (parityRows 0 1 2 false)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨t,ht,clause⟩ := List.mem_flatMap.mp used
      have member : t ∈ star b := List.mem_append_right _ ht
      exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_flatMap.mpr ⟨t,member,clause⟩)
    exact Bool.false_ne_true ((no_center_orientation a).symm.trans center)
  have no : TwoSAT.solve (Orientation.checks (star b)) = false :=
    Bool.eq_false_iff.mpr (fun yes => impossible ((Orientation.solve_checks _).mp yes))
  simp only [Orientation.decideHorn,no,Bool.false_eq_true,ite_false]

set_option maxHeartbeats 3000000 in
theorem star_preceding_solver_declines (b : Bool) : ScopeInterface.solve (star b) = none := by
  have gate : NAE.SharedSelectors.widthCheck (star b) = true := by cases b <;> decide +kernel
  have old : SameScopeTrim.run (star b) = none := by
    simp only [SameScopeTrim.run,gate,ite_true,cached_star,SameScopeTrim.endStage,
      terminal_declines_star,Option.orElse_none,horn_declines_star]
  have edges := star_no_pair_merge b
  have pass (n : Nat) (done : Bool) :
      ((HornPair.nextWith ScopeInterface.edges)^[n] (star b,done)).1 = star b := by
    induction n generalizing done with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,HornPair.nextWith_of_empty edges done]
      exact ih true
  have unchanged : ScopeInterface.saturate (star b) = star b := pass _ false
  simp only [ScopeInterface.solve,ScopeInterface.run,ScopeInterface.merged,old,List.isEmpty_nil,
    edges,ite_true,Option.orElse_none,unchanged]

def tetrahedron (charge : Bool) : CNF Nat :=
  parityRows 0 1 2 charge ++ parityRows 0 3 4 false ++ parityRows 1 3 5 false ++ parityRows 2 4 5 false

theorem tetrahedron_unsat : ¬ (tetrahedron true).Satisfiable := by
  rintro ⟨a,model⟩
  simp only [tetrahedron,CNF.eval_append,Bool.and_eq_true,parityRows_exact] at model
  obtain ⟨⟨⟨first,second⟩,third⟩,fourth⟩ := model
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h3 : a 3 <;>
    simp [h0,h1,h3] at first second third <;> simp [first,second,third] at fourth

theorem tetrahedron_sat : (tetrahedron false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem tetrahedron_fixed (charge : Bool) : step (tables (tetrahedron charge)) = tables (tetrahedron charge) := by
  cases charge <;> decide +kernel

set_option maxRecDepth 16000 in
theorem tetrahedron_declines (charge : Bool) : attempt (tetrahedron charge) = none := by
  have gate : NAE.SharedSelectors.widthCheck (tetrahedron charge) = true := by cases charge <;> decide +kernel
  have live : emptyTable (tables (tetrahedron charge)) = false := by cases charge <;> decide +kernel
  have noOrder : checkOrder ((tables (tetrahedron charge)).map Prod.fst) = false := by
    cases charge <;> decide +kernel
  simp only [attempt,gate,ite_true,test,close_of_fixed (tetrahedron_fixed charge),live,noOrder,
    Bool.false_eq_true,ite_false]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem fano_fixed : step (tables NAE.fano) = tables NAE.fano := by decide +kernel

set_option maxRecDepth 18000 in
theorem fano_declines : attempt NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have gate : NAE.SharedSelectors.widthCheck NAE.fano = true := by decide +kernel
  have live : emptyTable (tables NAE.fano) = false := by decide +kernel
  have noOrder : checkOrder ((tables NAE.fano).map Prod.fst) = false := by decide +kernel
  refine ⟨?_,ProjectionWidth.AffinePairSaturation.NAEBarrier.fano_exposes_incompleteness.2.1⟩
  simp only [attempt,gate,ite_true,test,close_of_fixed fano_fixed,live,noOrder,Bool.false_eq_true,ite_false]

end CanonicalResidual.ScopeConsistency
