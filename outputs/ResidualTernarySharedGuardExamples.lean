import ResidualTernarySharedGuardEntry
import ResidualTernaryBoundaryGridPortfolio
import ResidualTernaryPairFeedbackFano

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open CanonicalResidual.NAE (fano)

private theorem accepts_of_ready {f : Form} {v : Nat} (seen : v ∈ guards (prepare f))
    (all : ∀ p : Bool, ∀ b ∈ (prepare f).2, (inspect ((prepare f,[]),v) p b).isSome = true)
    (sat : f ∈ ThreeSAT) : attempt f = some true := by
  obtain ⟨b,ok⟩ := Option.isSome_iff_exists.mp (pick_ready seen all)
  have picked : attempt f = some (solveBlock b) := by simp only [attempt,ok,Option.map_some]
  have yes := (attempt_exact f picked).mpr sat
  simpa only [yes] using picked

private theorem grid_checks (m : Nat) (p : Bool) {s : State} (valid : CheckedInput s)
    {b : Block} (inState : b ∈ s.2) (inGrid : b ∈ Batch.Grid.bank m) :
    (inspect ((s,[]),0) p b).isSome = true := by
  obtain ⟨⟨i,j,z⟩,_,rfl⟩ := List.mem_map.mp inGrid
  apply inspect_guard_literal (q := ((s,[]),0)) valid inState
    (r := literals (Batch.Grid.triple (i,j,z))) (by simp [literals]) (by simp [literals,Batch.Grid.triple]) _ p
  exact Batch.DistinctPrefix.single_model _

theorem grid_accepts (m : Nat) (pos : 0 < m) : attempt (Batch.Grid.raw m) = some true := by
  let f := Batch.Grid.raw m
  let s := prepare f
  have mapped : Batch.Grid.block (0,0,true) ∈ s.2 := by
    rw [show s = ([],Batch.Grid.bank m) from Batch.Grid.start m]
    exact List.mem_map.mpr ⟨(0,0,true),(Batch.Grid.coordinates_mem m 0 0 true).mpr ⟨pos,pos⟩,rfl⟩
  have seen : 0 ∈ guards s := List.mem_dedup.mpr (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,mapped,(Batch.Grid.block_names 0 0 true 0).mpr (.inr (.inr rfl))⟩))
  apply accepts_of_ready (v := 0) seen _ (Batch.Grid.satisfiable m)
  intro p b hb
  have valid : CheckedInput (prepare f) := load_checked _
  apply grid_checks m p valid hb
  simpa only [f,Batch.Grid.start] using hb

theorem grid_repairs_fixed_caps (k cap : Nat) :
    ∃ f : Form, Batch.decideCNF k cap f = none ∧ attempt f = some true := by
  let m := k+cap+2
  have large : 2 ≤ m := by dsimp [m]; omega
  have short : k < 2*m := by dsimp [m]; omega
  have bound : 2*m ≤ 2*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*m) (show 1 ≤ m by omega)
  exact ⟨Batch.Grid.raw m,Batch.Grid.portfolio_none large short
    ((show cap < 2*m by dsimp [m]; omega).trans_le bound),grid_accepts m (by omega)⟩

namespace Attachment

private def leaf : Triple := ((Batch.Grid.leftName 0,true),(9,true),(10,true))

def raw : Form := Batch.Grid.raw 2 ++ [literals leaf]

set_option maxRecDepth 8000 in
private theorem start : prepare raw = ([],Batch.Grid.bank 2 ++ [Batch.DistinctPrefix.single leaf]) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem privateLeaf : 9 ∉ held ((prepare raw,[]),0) (Batch.DistinctPrefix.single leaf) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem seen : 0 ∈ guards (prepare raw) := by decide +kernel

private theorem satisfiable : raw ∈ ThreeSAT := by
  obtain ⟨a,left,_,each⟩ := Batch.Grid.pins 2 (Batch.Grid.leftName 0) 0 (fun _ => true)
  have grid : (Batch.Grid.raw 2).eval a = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨cell,inGrid,rfl⟩ := List.mem_map.mp ht
    exact (Batch.DistinctPrefix.single_model _ a).mp
      (each _ (List.mem_map.mpr ⟨cell,inGrid,rfl⟩))
  have last : (literals leaf).eval a = true := by
    simpa [leaf,literals,Clause.eval_cons] using Or.inl (b := a 9 = true ∨ a 10 = true) left
  have sizes : raw.all (fun c => decide (c.length = 3)) = true := by decide +kernel
  exact ⟨fun c hc => (of_decide_eq_true (List.all_eq_true.mp sizes c hc)).le,
    a,by simp [raw,CNF.eval_append,CNF.eval_cons,grid,last]⟩

set_option maxRecDepth 8000 in
theorem no_single_cover : ¬ ∃ v : Nat, ∀ c ∈ raw, v ∈ c.map Prod.fst := by
  have table : raw.distinctVars.all (fun v => raw.any (fun c => !(c.map Prod.fst).contains v)) = true := by
    decide +kernel
  rintro ⟨v,all⟩
  have first : literals leaf ∈ raw := List.mem_append_right _ List.mem_cons_self
  have inVars : v ∈ raw.distinctVars := by
    apply CNF.mem_distinctVars.mpr
    obtain ⟨⟨w,p⟩,present,eq⟩ := List.mem_map.mp (all _ first)
    change w = v at eq
    subst w
    exact CNF.mem_vars.mpr ⟨_,first,p,present⟩
  obtain ⟨c,hc,miss⟩ := List.any_eq_true.mp (List.all_eq_true.mp table v inVars)
  have no : v ∉ c.map Prod.fst := by simpa using miss
  exact no (all c hc)

theorem accepted : attempt raw = some true := by
  apply accepts_of_ready seen _ satisfiable
  intro p b hb
  have valid : CheckedInput (prepare raw) := load_checked _
  have groups : b ∈ Batch.Grid.bank 2 ++ [Batch.DistinctPrefix.single leaf] := by
    simpa only [start] using hb
  rcases List.mem_append.mp groups with grid | attached
  · exact grid_checks 2 p valid hb grid
  · rw [List.mem_singleton.mp attached] at hb ⊢
    apply inspect_private_literal (q := ((prepare raw,[]),0)) valid hb
      (r := literals leaf) (l := (9,true)) (by simp [literals,leaf]) privateLeaf _ p
    exact Batch.DistinctPrefix.single_model _

end Attachment

theorem unconditioned_clause_stays_ternary {q : Query} (valid : CheckedInput q.1.1)
    (empty : q.1.1.1 = []) {b : Block} (hb : b ∈ q.1.1.2) (absent : q.2 ∉ names b)
    (visible : names b ⊆ border q b) {r : Row} (single : b = blockFor [r] r.2.1)
    (distinct : Feedback.ThreeDistinct r) (p : Bool) : inspect q p b = none := by
  cases h : inspect q p b with
  | none => rfl
  | some g =>
    exfalso
    let d := Wide.projectPhase g (names b)
    have short : Binary d := fun _ hr => (Wide.projectPhase_row hr).1
    have emptyShort : Binary ([] : Form) := by simp [Binary]
    have supports {a t : Assignment} (same : ∀ v ∈ names b, t v = a v) : Model b t ↔ Model b a :=
      block_agrees (List.mem_cons_self : b ∈ [b]) (by simpa [bankNames] using same)
    have exact' (a : Assignment) : d.eval a = true ↔ CNF.eval a ([] : Form) = true ∧ Model b a := by
      rw [Wide.projectPhase_exact (inspect_binary h)]
      constructor
      · rintro ⟨t,holds,same⟩
        obtain ⟨w,_,bw,match'⟩ := (inspect_exact valid hb h t).mp holds
        exact ⟨rfl,(supports (fun v hv => (match' v (visible hv)).trans (same v hv))).mp bw⟩
      · rintro ⟨_,holds⟩
        let t := Function.update a q.2 p
        have same (v : Nat) (hv : v ∈ names b) : t v = a v := by
          apply Function.update_of_ne
          intro eq
          exact absent (eq ▸ hv)
        have base : (seed q p).eval t = true := (seed_exact q p t).mpr ⟨by simp [t],by rw [empty]; rfl⟩
        have model := (inspect_exact valid hb h t).mpr ⟨t,base,(supports same).mpr holds,fun _ _ => rfl⟩
        exact ⟨t,model,same⟩
    have widths := valid.2 b hb
    have can := summary_complete emptyShort widths.1 widths.2 short exact'
    rw [single,distinct_singleton_declines r distinct.1 distinct.2.1 distinct.2.2] at can
    exact Bool.noConfusion can

namespace Fano

private def obstruction (s : State) (v : Nat) (b : Block) : Bool :=
  !(names b).contains v && (names b).all (border ((s,[]),v) b).contains

set_option maxRecDepth 8000 in
private theorem table :
    (guards (prepare fano)).all (fun v => (prepare fano).2.any (obstruction (prepare fano) v)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem frame_empty : (prepare fano).1 = [] := by decide +kernel

theorem all_guards_decline (v : Nat) (seen : v ∈ guards (prepare fano)) :
    forGuard (prepare fano) v = none := by
  let s := prepare fano
  let q : Query := ((s,[]),v)
  obtain ⟨b,hb,has⟩ := List.any_eq_true.mp (List.all_eq_true.mp table v seen)
  rw [obstruction,Bool.and_eq_true] at has
  have fact := has
  have absent : v ∉ names b := by simpa using fact.1
  have visible : names b ⊆ border q b := by
    intro w hw
    exact List.contains_iff_mem.mp ((List.all_eq_true.mp fact.2) w hw)
  obtain ⟨r,only,distinct⟩ := Feedback.Pairwise.Fano.singleton b hb
  have valid : CheckedInput s := load_checked _
  have no := unconditioned_clause_stays_ternary (q := q) valid frame_empty hb absent visible only distinct false
  cases choice : forGuard s v with
  | none => rfl
  | some g =>
    have hit : merge q = some g := choice
    have yes : (merge q).isSome = true := by simp only [hit,Option.isSome_some]
    have bad := (merge_ready q).mp yes false b hb
    simp only [no,Option.isSome_none,Bool.false_eq_true] at bad

theorem remains : attempt fano = none ∧ ¬ fano.Satisfiable := by
  have declined : pick (prepare fano) = none := List.findSome?_eq_none_iff.mpr all_guards_decline
  exact ⟨by simp only [attempt,declined,Option.map_none],Feedback.Pairwise.Fano.unsat_stalled.1⟩

end Fano
end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard
