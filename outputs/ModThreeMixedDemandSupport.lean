import ModThreeMixedExclusiveRows
import ResidualProjectedPinsSharedOracle

/-! Filter demands by joint feasibility of two positive pins before
attempting a binary reduction of the surviving demands. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands Hits)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

def compatible (o : Oracle) (i j : Nat) : Bool := !clauseCheck o [(i,false),(j,false)]

theorem compatible_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (i j : Nat) :
    compatible (GuardImplicationTable.build g) i j = true ↔
      ∃ a : Nat → Bool,g.eval a = true ∧ a i = true ∧ a j = true := by
  classical
  have query := clauseCheck_exact thin [(i,false),(j,false)] (by simp)
  rw [compatible,Bool.not_eq_true']
  constructor
  · intro notEntailed
    by_contra no
    have entailed := query.mpr (fun a ha => by
      cases x : a i <;> cases y : a j <;> simp [Clause.eval_cons,Literal.eval,x,y]
      exact (no ⟨a,ha,x,y⟩).elim)
    simp [entailed] at notEntailed
  · rintro ⟨a,ha,x,y⟩
    apply Bool.eq_false_iff.mpr
    intro entailed
    have violated := query.mp entailed a ha
    simp [Clause.eval_cons,Literal.eval,x,y] at violated

theorem chosen_pins_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (xs : Scope) :
    (∃ a : Nat → Bool,g.eval a = true ∧ ∀ i ∈ xs,a i = true) ↔
      g.Satisfiable ∧ ∀ i ∈ xs,∀ j ∈ xs,compatible (GuardImplicationTable.build g) i j = true := by
  constructor
  · rintro ⟨a,ha,hs⟩
    exact ⟨⟨a,ha⟩,fun i hi j hj => (compatible_exact thin i j).mpr ⟨a,ha,hs i hi,hs j hj⟩⟩
  · rintro ⟨live,pairs⟩
    let ps : List (Literal Nat) := xs.map (fun i => (i,true))
    have dead : (GuardImplicationTable.build g).1 = false :=
      Bool.eq_false_iff.mpr (fun no => (GuardImplicationTable.conflict_exact thin).mp no live)
    have checked : ProjectedPins.Shared.check (GuardImplicationTable.build g) ps = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨by simp [dead],List.all_eq_true.mpr ?_⟩
      intro l hl
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      obtain ⟨a,ha,ai,aj⟩ := (compatible_exact thin i j).mp (pairs i hi j hj)
      have pairViable : ProjectedPins.viable g [(i,true),(j,true)] = true :=
        (ProjectedPins.viable_exact thin _).mpr ⟨a,ha,fun lit used => by
          rcases List.mem_pair.mp used with rfl | rfl
          · exact ai
          · exact aj⟩
      rw [← ProjectedPins.Shared.pairwise_extend thin] at pairViable
      have all := (Bool.and_eq_true_iff.mp pairViable).2
      exact List.all_eq_true.mp (List.all_eq_true.mp all _ List.mem_cons_self) _ (by simp)
    rw [ProjectedPins.Shared.pairwise_extend thin] at checked
    obtain ⟨a,ha,hp⟩ := (ProjectedPins.viable_exact thin ps).mp checked
    exact ⟨a,ha,fun i hi => hp (i,true) (List.mem_map_of_mem hi)⟩

theorem joint_demands_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (ds : Demands) :
    (∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a) ↔
      g.Satisfiable ∧ ∃ chosen : Scope,
        (∀ xs ∈ ds,∃ i ∈ xs,i ∈ chosen) ∧
        (∀ i ∈ chosen,∀ j ∈ chosen,compatible (GuardImplicationTable.build g) i j = true) := by
  constructor
  · rintro ⟨a,model,meet⟩
    let chosen := ds.flatten.filter a
    have pins : ∀ i ∈ chosen,a i = true := fun _ hi => (List.mem_filter.mp hi).2
    have exactChoice := (chosen_pins_exact thin chosen).mp ⟨a,model,pins⟩
    refine ⟨exactChoice.1,chosen,?_,exactChoice.2⟩
    intro xs hx
    obtain ⟨i,hi,on⟩ := meet xs hx
    exact ⟨i,hi,List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨xs,hx,hi⟩,on⟩⟩
  · rintro ⟨live,chosen,covers,pairs⟩
    obtain ⟨a,ha,on⟩ := (chosen_pins_exact thin chosen).mpr ⟨live,pairs⟩
    refine ⟨a,ha,?_⟩
    intro xs hx
    obtain ⟨i,hi,pin⟩ := covers xs hx
    exact ⟨i,hi,on i pin⟩

def supported (o : Oracle) (ds : Demands) (i : Nat) : Bool :=
  ds.all fun xs => xs.any (compatible o i)

def step (o : Oracle) (ds : Demands) : Demands :=
  ds.map fun xs => xs.filter (supported o ds)

theorem step_fixed_iff (o : Oracle) (ds : Demands) :
    step o ds = ds ↔ ∀ xs ∈ ds,∀ i ∈ xs,∀ ys ∈ ds,∃ j ∈ ys,compatible o i j = true := by
  have localRule (xs : Scope) : xs.filter (supported o ds) = xs ↔
      ∀ i ∈ xs,∀ ys ∈ ds,∃ j ∈ ys,compatible o i j = true := by
    simp only [List.filter_eq_self,supported,List.all_eq_true,List.any_eq_true]
  have rows (current : Demands) : current.map (List.filter (supported o ds)) = current ↔
      ∀ xs ∈ current,∀ i ∈ xs,∀ ys ∈ ds,∃ j ∈ ys,compatible o i j = true := by
    induction current with
    | nil => simp
    | cons xs tail ih => simp only [List.map_cons,List.cons.injEq,localRule,ih,List.forall_mem_cons]
  exact rows ds

theorem step_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (ds : Demands)
    (a : Nat → Bool) (ha : g.eval a = true) :
    (∀ xs ∈ step (GuardImplicationTable.build g) ds,Hits xs a) ↔ ∀ xs ∈ ds,Hits xs a := by
  constructor
  · intro fromStep xs used
    obtain ⟨i,hi,on⟩ := fromStep _ (List.mem_map_of_mem used)
    exact ⟨i,(List.mem_filter.mp hi).1,on⟩
  · intro full zs used
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp used
    obtain ⟨i,hi,on⟩ := full xs hxs
    refine ⟨i,List.mem_filter.mpr ⟨hi,List.all_eq_true.mpr ?_⟩,on⟩
    intro ys hy
    obtain ⟨j,hj,yes⟩ := full ys hy
    exact List.any_eq_true.mpr ⟨j,hj,(compatible_exact thin i j).mpr ⟨a,ha,on,yes⟩⟩

def mass (ds : Demands) : Nat := ds.flatten.length

private theorem filtered_mass (test : Nat → Bool) (ds : Demands) :
    mass (ds.map (List.filter test)) ≤ mass ds ∧
      (mass (ds.map (List.filter test)) = mass ds → ds.map (List.filter test) = ds) := by
  induction ds with
  | nil => simp [mass]
  | cons xs ds ih =>
    simp only [mass,List.map_cons,List.flatten_cons,List.length_append] at *
    have sub : (xs.filter test).Sublist xs := List.filter_sublist
    refine ⟨Nat.add_le_add sub.length_le ih.1,fun eq => ?_⟩
    have first := sub.length_le
    have rest := ih.1
    exact congrArg₂ List.cons (sub.eq_of_length (by omega)) (ih.2 (by omega))

theorem step_mass (o : Oracle) (ds : Demands) : mass (step o ds) ≤ mass ds :=
  (filtered_mass (supported o ds) ds).1

theorem step_decreases {o : Oracle} {ds : Demands} (move : step o ds ≠ ds) :
    mass (step o ds) < mass ds :=
  lt_of_le_of_ne (step_mass o ds) (fun equal => move ((filtered_mass (supported o ds) ds).2 equal))

theorem fixed_after (o : Oracle) (n : Nat) (ds : Demands) (bound : mass ds ≤ n) :
    step o ((step o)^[n] ds) = (step o)^[n] ds := by
  induction n generalizing ds with
  | zero =>
    change step o ds = ds
    by_contra different
    have smaller := step_decreases different
    omega
  | succ n ih =>
    by_cases quiet : step o ds = ds
    · rw [Function.iterate_fixed quiet]
      exact quiet
    · have smaller := step_decreases quiet
      rw [Function.iterate_succ_apply]
      exact ih (step o ds) (by omega)

def close (o : Oracle) (ds : Demands) : Demands := (step o)^[mass ds] ds

theorem close_fixed (o : Oracle) (ds : Demands) : step o (close o ds) = close o ds :=
  fixed_after o (mass ds) ds le_rfl

theorem close_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (ds : Demands)
    (a : Nat → Bool) (ha : g.eval a = true) :
    (∀ xs ∈ close (GuardImplicationTable.build g) ds,Hits xs a) ↔ ∀ xs ∈ ds,Hits xs a := by
  let o := GuardImplicationTable.build g
  have rounds (n : Nat) :
      (∀ xs ∈ (step o)^[n] ds,Hits xs a) ↔ ∀ xs ∈ ds,Hits xs a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact thin _ a ha).trans ih
  exact rounds (mass ds)

def shortScope (xs : Scope) : Bool := Decidable.decide (xs.length ≤ 2)

def terminal (g : CNF Nat) (ds : Demands) : Option Bool :=
  if ds.all shortScope then some (TwoSAT.solve (g ++ ds.map ExclusiveRows.positive))
  else ExclusiveRows.settle g ds

theorem positive_exact (xs : Scope) (a : Nat → Bool) :
    (ExclusiveRows.positive xs).eval a = true ↔ Hits xs a := by
  simp [ExclusiveRows.positive,Hits,Clause.eval_eq_true_iff,List.mem_map]

theorem terminal_exact {g : CNF Nat} {ds : Demands} {b : Bool}
    (thin : ∀ d ∈ g,d.length ≤ 2) (hit : terminal g ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a := by
  unfold terminal at hit
  split at hit
  · rename_i small
    have width (d : Clause Nat) (hd : d ∈ g ++ ds.map ExclusiveRows.positive) : d.length ≤ 2 := by
      rcases List.mem_append.mp hd with old | added
      · exact thin d old
      · obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp added
        simpa [ExclusiveRows.positive] using
          (of_decide_eq_true (List.all_eq_true.mp small xs hxs) : xs.length ≤ 2)
    rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
    unfold CNF.Satisfiable
    apply exists_congr
    intro a
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_map_eq_true_iff]
    exact and_congr_right (fun _ => forall₂_congr fun xs _ => positive_exact xs a)
  · exact ExclusiveRows.settle_exact thin hit

def settle (g : CNF Nat) (ds : Demands) : Option Bool :=
  terminal g (close (GuardImplicationTable.build g) ds)

theorem settle_exact {g : CNF Nat} {ds : Demands} {b : Bool}
    (thin : ∀ d ∈ g,d.length ≤ 2) (hit : settle g ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a :=
  (terminal_exact thin hit).trans (exists_congr fun a =>
    and_congr_right fun ha => close_exact thin ds a ha)

def finish (g : CNF Nat) (rs : System) : Option Bool := ExclusiveRows.finishWith settle g rs

def run (rs : System) : Option Bool := ExclusiveRows.runWith settle rs

open Signatures (Trace trace)
open PairMasks (seed)

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (run (MixedMasks.forms n ps f)).orElse fun _ => ExclusiveRows.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ MixedMasks.forms n (trace n sys) f,value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases settled : run (MixedMasks.forms n (trace n sys) f) with
  | none => exact ExclusiveRows.verdict_exact (by simpa only [settled,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [settled,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact ExclusiveRows.runWith_exact (ending := settle) (fun {_ _ _} => settle_exact)
      (MixedMasks.forms_width n sys f) settled

def solve : Problem → Option Bool := ExclusiveRows.solveWith verdict

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q :=
  ExclusiveRows.solveWith_exact (ending := verdict) (fun {_ _ _ _} => verdict_exact) hit

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSupport
