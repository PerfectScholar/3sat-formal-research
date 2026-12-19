import ResidualNAEQuadraticCliqueFiveSelectEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Cslib.Logic.PL
open Iteration (Feasible)
open FourBoundary.Closure (Preserved)

set_option maxHeartbeats 5600000
attribute [local irreducible] profile

namespace Select

def selectedScale (cap clauses : Nat) (e : Energy) (p : Names) : Int :=
  scale (pooled (restrict (selectedRecords cap clauses p e.2) (records clauses p e.2)))

theorem selected_scale_of_uniform (cap clauses : Nat) (e : Energy) {p : Names}
    (ordered : Ordered p) (uniform : UniformModFour e.2) : selectedScale cap clauses e p = 1 := by
  obtain ⟨offer,align,valid,zero⟩ := selected_layout cap clauses p e.2
  rw [← align] at zero
  have one := ((offered_dilation ordered e valid zero).1 uniform).1
  change scale (pooled (recordsWith p e.2 offer)) = 1 at one
  rw [align] at one
  exact one

theorem rewrite_resources {clauses : Nat} {e r : Energy} {p : Names} (seen : p ∈ candidates e.2)
    (hit : rewriteAt clauses e p = some r) :
    let d := selectedScale (128*clauses) clauses e p
    (d = 2 → UniformModFour r.2) ∧ r.2.length < e.2.length ∧ Preserved e r := by
  let d := selectedScale (128*clauses) clauses e p
  let raw := selectedRaw (128*clauses) clauses e p
  have ordered := candidate_ordered seen
  obtain ⟨eq,short⟩ := rewrite_read hit
  change r = Budget.normalize raw at eq
  obtain ⟨offer,align,valid,zero⟩ := selected_layout (128*clauses) clauses p e.2
  rw [← align] at zero
  have rawEq : raw = assemble p e.1 (recordsWith p e.2 offer) := by rw [align]; rfl
  have dEq : d = scale (pooled (recordsWith p e.2 offer)) := by rw [align]; rfl
  have rules := offered_dilation ordered e valid zero
  have prior (uniform : UniformModFour e.2) : d = 1 ∧ UniformModFour r.2 := by
    obtain ⟨one,same⟩ := rules.1 uniform
    refine ⟨dEq.trans one,?_⟩
    rw [eq,rawEq]
    exact normalize_uniform_mod_four same
  have scaled (two : d = 2) : UniformModFour r.2 := by
    rw [eq,rawEq]
    exact normalize_uniform_mod_four (rules.2 (dEq.symm.trans two))
  have bound : Budget.mass r ≤ d.natAbs * Budget.mass e := by
    rw [eq,dEq]
    exact (Budget.transport_mass [] raw).trans (by rw [rawEq]; exact offered_assembly_mass ordered e valid zero)
  have names : liveNames r.2 ⊆ liveNames e.2 := by
    rw [eq,rawEq]
    exact fun _ hv => offered_names seen offer (Budget.normalize_names _ hv)
  have choices : d = 1 ∨ d = 2 := by rw [dEq]; exact scale_cases _
  exact ⟨scaled,short,.of_dilation (rewrite_exact ordered hit) short.le names choices prior scaled bound⟩

theorem next_properties {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    r.2.length < e.2.length ∧ Preserved e r := by
  obtain ⟨_,p,_,split,rewrite,_⟩ := List.findSome?_eq_some_iff.mp hit
  have seen : p ∈ candidates e.2 := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  exact (rewrite_resources seen rewrite).2

end Select

namespace Closure

open FourBoundary.Closure (ScanState advanceWith intermediateWith closeWith)

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (FourBoundary.Closure.next clauses e).orElse (fun _ => Select.next clauses e)

theorem next_properties {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    r.2.length < e.2.length ∧ Preserved e r := by
  cases small : FourBoundary.Closure.next clauses e with
  | some r₀ => exact FourBoundary.Closure.next_properties (show FourBoundary.Closure.next clauses e = some r by
      simpa [next,small] using hit)
  | none => exact Select.next_properties (show Select.next clauses e = some r by simpa [next,small] using hit)

def intermediate (clauses : Nat) : Energy → Nat → ScanState := intermediateWith (next clauses)

def close (clauses : Nat) : Energy → Energy := closeWith (next clauses)

theorem intermediate_properties (clauses : Nat) (e : Energy) (i : Nat) : Preserved e (intermediate clauses e i).1 :=
  FourBoundary.Closure.intermediate_with_properties (fun hit => (next_properties hit).2) e i

theorem close_properties (clauses : Nat) (e : Energy) : Preserved e (close clauses e) :=
  intermediate_properties clauses e e.2.length

theorem later_five_unscaled {clauses : Nat} {e r : Energy} {i : Nat} {p q : Names}
    (seen : p ∈ candidates (intermediate clauses e i).1.2) (qOrdered : Ordered q)
    (step : advanceWith (next clauses) (intermediate clauses e i) = (r,true))
    (chosen : Select.rewriteAt clauses (intermediate clauses e i).1 p = some r)
    (two : Select.selectedScale (128*clauses) clauses (intermediate clauses e i).1 p = 2) (k : Nat) :
    Select.selectedScale (128*clauses) clauses (intermediate clauses e (i+1+k)).1 q = 1 := by
  have raised := (Select.rewrite_resources seen chosen).1 two
  have landed : intermediate clauses e (i+1) = (r,true) := by
    simpa only [intermediate,intermediateWith,Function.iterate_succ_apply'] using step
  have now : UniformModFour (intermediate clauses e (i+1)).1.2 := by simpa only [landed] using raised
  have later := FourBoundary.Closure.uniform_with_from (search := next clauses)
    (fun hit => (next_properties hit).2) e (i+1) now k
  exact Select.selected_scale_of_uniform _ _ _ qOrdered later

theorem close_joint_fixed (clauses : Nat) (e : Energy) :
    BoundaryClosure.next clauses (close clauses e) = none ∧
      FourBoundary.Select.next clauses (close clauses e) = none ∧ Select.next clauses (close clauses e) = none := by
  have fixed : next clauses (close clauses e) = none :=
    FourBoundary.Closure.close_with_fixed (fun hit => (next_properties hit).1) e
  cases smaller : FourBoundary.Closure.next clauses (close clauses e) with
  | some r => simp [next,smaller] at fixed
  | none =>
    have low : BoundaryClosure.next clauses (close clauses e) = none := by
      cases h : BoundaryClosure.next clauses (close clauses e) with
      | none => rfl
      | some r => simp [FourBoundary.Closure.next,h] at smaller
    exact ⟨low,by simpa [FourBoundary.Closure.next,low] using smaller,by simpa [next,smaller] using fixed⟩

theorem compiled_charge_cap {f : CNF Nat} {e : Energy} (compiled : compile f = some e) (i : Nat) :
    16*Budget.edgeMass (intermediate f.length e i).1.2 ≤ 128*f.length := by
  have initial := FourBoundary.Select.compiled_mass compiled
  have bound := (intermediate_properties f.length e i).mass_le
  have edges : Budget.edgeMass (intermediate f.length e i).1.2 ≤ Budget.mass (intermediate f.length e i).1 :=
    Nat.le_add_left ..
  omega

theorem fixed_no_large_cancellation {f : CNF Nat} {e : Energy} {p : Names} {ws : List Record}
    (compiled : compile f = some e) (cut : p ∈ candidates (close f.length e).2)
    (sub : ws.Sublist (records f.length p (close f.length e).2)) (zero : vanishes (pooled ws) = true) :
    (ws.map Select.covered).sum ≤ 10 := by
  have fixed := (close_joint_fixed f.length e).2.2
  change (candidates (close f.length e).2).findSome? _ = none at fixed
  have none := List.findSome?_eq_none_iff.mp fixed p cut
  by_contra! more
  have cap : 16*Budget.edgeMass (close f.length e).2 ≤ 128*f.length := compiled_charge_cap compiled e.2.length
  obtain ⟨r,hit⟩ := Select.rewrite_of_cancellation cap (candidate_ordered cut) sub zero more
  rw [hit] at none
  contradiction

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => PairBoundary.run clauses (close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : run clauses e = some ans) : ans = true ↔ Feasible e := by
  cases base : TripleBoundary.run clauses e with
  | some b => exact TripleBoundary.run_exact (show TripleBoundary.run clauses e = some ans by simpa [run,base] using hit)
  | none =>
    have after : PairBoundary.run clauses (close clauses e) = some ans := by simpa [run,base] using hit
    have wrapped : PairBoundary.Summary.run clauses (close clauses e) = some ans := by simp [PairBoundary.Summary.run,after]
    exact (PairBoundary.Summary.run_exact wrapped).trans (close_properties clauses e).feasible

theorem solve_exact {f : CNF Nat} {ans : Bool} (hit : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at hit
  | some e =>
    have output : run f.length e = some ans := by simpa [solve,source] using hit
    exact (run_exact output).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms Select.selected_scale_of_uniform
#print axioms Select.rewrite_resources
#print axioms Select.next_properties
#print axioms next_properties
#print axioms intermediate_properties
#print axioms later_five_unscaled
#print axioms close_joint_fixed
#print axioms compiled_charge_cap
#print axioms fixed_no_large_cancellation
#print axioms solve_exact

end Closure
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
