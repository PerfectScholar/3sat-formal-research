import ResidualGuardedLayerBankBranchPortTable
import ResidualGuardedLayerBankBranchSeparatorSolve

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000

def interfaces (p : Request) : List Request := (pieces p).map (fun q => (q,ports (q,p.2)))
def eligible (qs : List Request) : Bool := qs.all (fun q => decide (q.2.length ≤ 2))

def bounds (k : Nat) (qs : List Request) : CNF Nat × CNF Nat :=
  let ts := qs.map (table k)
  (ts.flatMap lower,ts.flatMap upper)

def decideBounds (p : CNF Nat × CNF Nat) : Option Bool :=
  if TwoSAT.solve p.1 then some true else if TwoSAT.solve p.2 then none else some false

def run (k : Nat) (p : Request) : Option Bool :=
  let qs := interfaces p
  if eligible qs then decideBounds (bounds k qs) else none

def solve (k : Nat) (p : Request) : Option Bool :=
  let q := normalize p.1
  (Separator.run k q).orElse (fun _ => run k (q,p.2))

def checked (k : Nat) (p : CNF Nat × Request) : Option Bool :=
  if p.1 == source p.2.1 then solve k p.2 else none

theorem eligible_exact (qs : List Request) :
    eligible qs = true ↔ ∀ q ∈ qs,q.2.length ≤ 2 := by simp [eligible,List.all_eq_true]

theorem lower_bound_exact {k : Nat} {p : Request} {a : Assignment} (fits : eligible (interfaces p) = true)
    (yes : (bounds k (interfaces p)).1.eval a = true) : Extends p.1 p.2 a := by
  apply (extends_exact p a).mpr
  intro q used
  let info := (q,ports (q,p.2))
  have picked : info ∈ interfaces p := List.mem_map_of_mem used
  have checked : (lower (table k info)).eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r row =>
    (CNF.eval_eq_true_iff ..).mp yes r (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem picked,row⟩))
  exact lower_sound ((eligible_exact _).mp fits _ picked) checked

theorem upper_bound_exact {k : Nat} {p : Request} {a : Assignment} (yes : Extends p.1 p.2 a) :
    (bounds k (interfaces p)).2.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨ts,inTables,row⟩ := List.mem_flatMap.mp used
  obtain ⟨q,inQueries,rfl⟩ := List.mem_map.mp inTables
  obtain ⟨orig,inPieces,rfl⟩ := List.mem_map.mp inQueries
  exact (CNF.eval_eq_true_iff ..).mp (upper_sound ((extends_exact p a).mp yes orig inPieces)) r row

theorem bound_widths (k : Nat) {qs : List Request} (fits : eligible qs = true) :
    Binary (bounds k qs).1 ∧ Binary (bounds k qs).2 := by
  constructor
  · intro r used
    obtain ⟨t,atTable,hit⟩ := List.mem_flatMap.mp used
    obtain ⟨q,listed,rfl⟩ := List.mem_map.mp atTable
    exact summaries_binary ((eligible_exact qs).mp fits q listed) (.inl hit)
  · intro r used
    obtain ⟨t,atTable,hit⟩ := List.mem_flatMap.mp used
    obtain ⟨q,listed,rfl⟩ := List.mem_map.mp atTable
    exact summaries_binary ((eligible_exact qs).mp fits q listed) (.inr hit)

attribute [local irreducible] TwoSAT.solve bounds interfaces eligible in
theorem run_exact {k : Nat} {p : Request} {b : Bool} (hit : run k p = some b) :
    b = true ↔ ∃ a,Holds p.1 a := by
  let f := bounds k (interfaces p)
  by_cases fits : eligible (interfaces p) = true
  · have out : decideBounds f = some b := by simpa only [run,fits,ite_true] using hit
    by_cases yes : TwoSAT.solve f.1 = true
    · have eq : true = b := Option.some.inj (by simpa only [decideBounds,yes,ite_true] using out)
      subst b
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      obtain ⟨a,checked⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
      obtain ⟨w,_,sat⟩ := lower_bound_exact fits checked
      exact ⟨w,sat⟩
    · by_cases maybe : TwoSAT.solve f.2 = true
      · have absent : (none : Option Bool) = some b := by
          rw [decideBounds,ite_eq_right yes,ite_eq_left maybe] at out
          exact out
        cases absent
      · have eq : false = b := Option.some.inj (by
          rw [decideBounds,ite_eq_right yes,ite_eq_right maybe] at out
          exact out)
        subst b
        refine ⟨fun wrong => (Bool.false_ne_true wrong).elim,fun ⟨a,model⟩ => ?_⟩
        have available := upper_bound_exact (k := k) (p := p) ⟨a,fun _ _ => rfl,model⟩
        exact (maybe ((TwoSAT.solve_eq_true_iff _).mpr ⟨(bound_widths k fits).2,a,available⟩)).elim
  · have absent : (none : Option Bool) = some b := by
      change (if eligible (interfaces p) then decideBounds f else none) = some b at hit
      rwa [ite_eq_right fits] at hit
    cases absent

theorem run_total {k : Nat} {p : Request} (fits : eligible (interfaces p) = true)
    (decided : ∀ q ∈ interfaces p,∀ w ∈ ClosedComponentSqueeze.assignments 2 q.2,
      (probe k q w).isSome = true) : ∃ b,run k p = some b := by
  have same : (bounds k (interfaces p)).1 = (bounds k (interfaces p)).2 := by
    apply List.flatMap_congr
    intro t used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    exact exact_tables (decided q hq)
  cases h : TwoSAT.solve (bounds k (interfaces p)).1
  · exact ⟨false,by simp [run,fits,decideBounds,← same,h]⟩
  · exact ⟨true,by simp [run,fits,decideBounds,h]⟩

theorem table_budget (k : Nat) {qs : List Request} (fits : eligible qs = true) :
    ((qs.map (table k)).map List.length).sum ≤ 4 * qs.length := by
  have each (rs : List Request) (sub : rs ⊆ qs) :
      ((rs.map (table k)).map List.length).sum ≤ 4 * rs.length := by
    induction rs with
    | nil => simp
    | cons q rest ih =>
      have h := (eligible_exact _).mp fits q (sub List.mem_cons_self)
      have small : (table k q).length ≤ 4 := by
        rw [table_count h]
        exact Nat.pow_le_pow_right (by decide) h
      have step := Nat.add_le_add small (ih (fun _ seen => sub (List.mem_cons_of_mem _ seen)))
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm] using step
  exact each qs (fun _ h => h)

theorem solve_exact {k : Nat} {p : Request} {b : Bool} (hit : solve k p = some b) :
    b = true ↔ (source p.1).Satisfiable := by
  have out : b = true ↔ ∃ a,Holds (normalize p.1) a := by
    cases prior : Separator.run k (normalize p.1) with
    | none => exact run_exact (p := (normalize p.1,p.2)) (by simpa [solve,prior] using hit)
    | some ans =>
      have eq : ans = b := Option.some.inj (by simpa only [solve,prior,Option.orElse_some] using hit)
      exact eq ▸ Separator.run_exact prior
  exact out.trans ((exists_congr (normalize_exact p.1)).trans (source_sat _).symm)

theorem prior_preserved {k : Nat} {p : Request} {b : Bool} (hit : Separator.solve k p.1 = some b) :
    solve k p = some b := by
  have prior : Separator.run k (normalize p.1) = some b := hit
  simp [solve,prior]

theorem use_bounds {k : Nat} {p : Request} {b : Bool} (hit : run k (normalize p.1,p.2) = some b) :
    solve k p = some b := by
  cases prior : Separator.run k (normalize p.1) with
  | none => simpa [solve,prior] using hit
  | some ans =>
    have eq := (Separator.run_exact prior).trans (run_exact hit).symm
    have same : ans = b := Bool.eq_iff_iff.mpr eq
    simp [solve,prior,same]

theorem checked_exact {k : Nat} {p : CNF Nat × Request} {b : Bool} (hit : checked k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at hit
  split at hit
  · rename_i layoutOK
    rw [beq_iff_eq.mp layoutOK]
    exact solve_exact hit
  · contradiction

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor
