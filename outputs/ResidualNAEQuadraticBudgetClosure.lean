import ResidualNAEQuadraticBudgetMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget

open Cslib.Logic.PL Cslib.Complexity
open Iteration (Feasible live_hit live_nodup fuel)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins Table equations pins_hold graph table data lookup table_read
    expand expand_model expand_satisfies rep rep_linked rep_eq_of_linked candidates)

set_option maxHeartbeats 1750000

def quotientTable (e : Energy) (ps : Pins) : Table := table (liveNames e.2) ps

def contract (e : Energy) (ps : Pins) : Energy := transport (quotientTable e ps) e

def step (e : Energy) : Option Energy :=
  if e.1 < floor e.2 then none
  else
    let ps := pins e
    if ps.isEmpty then some e
    else if XORSAT.solve (equations ps) then some (contract e ps) else none

def sweep (s : Option Energy) : Option Energy := s.bind step

def rounds (e : Energy) : Nat := fuel e + 1

def close (e : Energy) : Option Energy := sweep^[rounds e] (some (normalize e))

def OptionFeasible : Option Energy → Prop
  | none => False
  | some e => Feasible e

def rank : Option Energy → Nat
  | none => 0
  | some e => rounds e

private theorem pins_cover {e : Energy} {p : (Nat × Nat) × Bool} (h : p ∈ pins e) :
    p.1.1 ∈ liveNames e.2 ∧ p.1.2 ∈ liveNames e.2 := by
  obtain ⟨r,hr,_,rfl⟩ := pin_source h
  exact ⟨live_hit.mpr ⟨r,hr,Or.inl rfl⟩,live_hit.mpr ⟨r,hr,Or.inr rfl⟩⟩

private theorem rep_inside {ns : List Nat} {es : List (Nat × Nat)} {v : Nat} (h : v ∈ ns) :
    rep ns es v ∈ ns := by
  unfold rep
  cases eq : candidates ns es v with
  | nil => exact h
  | cons w rest =>
    have used : w ∈ candidates ns es v := by rw [eq]; exact List.mem_cons_self
    exact (List.mem_filter.mp used).1

theorem pin_restore {e : Energy} {b : Nat → Bool} (fit : (equations (pins e)).Holds b)
    (a : Nat → Bool) : (equations (pins e)).Holds (expand (quotientTable e (pins e)) a) :=
  expand_satisfies fit (fun _ he => pins_cover he) a

private theorem agree_on_live (es : List Coupling) (a b : Nat → Bool)
    (h : ∀ v ∈ liveNames es, a v = b v) : energyCost a es = energyCost b es := by
  unfold energyCost
  congr 1
  apply List.map_congr_left
  intro r hr
  unfold couplingCost product
  rw [h _ (live_hit.mpr ⟨r,hr,Or.inl rfl⟩),h _ (live_hit.mpr ⟨r,hr,Or.inr rfl⟩)]

theorem contract_exact_of_fit {e : Energy} {ps : Pins}
    (fit : ∀ a, energyCost a e.2 ≤ (e.1 : ℚ) → (equations ps).Holds a) :
    Feasible (contract e ps) ↔ Feasible e := by
  simp only [Feasible,contract,transport_exact]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,h⟩
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    have same := agree_on_live e.2 (expand (quotientTable e ps) a) a
      (fun _ hv => expand_model (fit a h) hv)
    rwa [same]

theorem contract_exact (e : Energy) : Feasible (contract e (pins e)) ↔ Feasible e :=
  contract_exact_of_fit (fun _ h => pins_fit h)

theorem normalize_feasible (e : Energy) : Feasible (normalize e) ↔ Feasible e := by
  simp only [Feasible,normalize_exact]

theorem step_exact (e : Energy) : OptionFeasible (step e) ↔ Feasible e := by
  by_cases low : e.1 < floor e.2
  · simp only [step,ite_eq_left low,OptionFeasible,false_iff]
    exact floor_rejects low
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simp only [step,ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,OptionFeasible,false_iff]
        exact inconsistent_rejects ready
      · simpa only [step,ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,ite_true,OptionFeasible]
          using contract_exact e
    · simp [step,low,empty,OptionFeasible]

theorem sweep_exact (s : Option Energy) : OptionFeasible (sweep s) ↔ OptionFeasible s := by
  cases s with
  | none => rfl
  | some e => exact step_exact e

theorem sweep_iterate_exact (s : Option Energy) (k : Nat) :
    OptionFeasible (sweep^[k] s) ↔ OptionFeasible s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',sweep_exact,ih]

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  rw [close,sweep_iterate_exact]
  exact normalize_feasible e

private theorem lookup_root {e : Energy} {ps : Pins} {v : Nat} (used : v ∈ liveNames e.2) :
    (lookup (quotientTable e ps) v).1 = rep (liveNames e.2) (graph ps) v := by
  rw [quotientTable,table_read used]
  rfl

theorem contract_names {e : Energy} {ps : Pins} {v : Nat} (used : v ∈ liveNames (contract e ps).2) :
    v ∈ liveNames e.2 ∧ rep (liveNames e.2) (graph ps) v = v := by
  obtain ⟨r,hr,endpoint⟩ := live_transport used
  have hasImage (u : Nat) (hu : u ∈ liveNames e.2) (eq : v = (lookup (quotientTable e ps) u).1) :
      v ∈ liveNames e.2 ∧ rep (liveNames e.2) (graph ps) v = v := by
    rw [lookup_root hu] at eq
    subst v
    exact ⟨rep_inside hu,(rep_eq_of_linked hu (rep_linked (liveNames e.2) (graph ps) u)).symm⟩
  rcases endpoint with eq | eq
  · exact hasImage _ (live_hit.mpr ⟨r,hr,Or.inl rfl⟩) eq
  · exact hasImage _ (live_hit.mpr ⟨r,hr,Or.inr rfl⟩) eq

theorem normalize_names (e : Energy) : liveNames (normalize e).2 ⊆ liveNames e.2 := by
  intro v hv
  obtain ⟨r,hr,loc⟩ := live_transport hv
  exact live_hit.mpr ⟨r,hr,by simpa [lookup] using loc⟩

theorem contract_strict_of_edge {e : Energy} {ps : Pins} {x : Coupling} {b : Bool}
    (hp : (x.1,b) ∈ ps) (hx : x ∈ e.2) (distinct : x.1.1 ≠ x.1.2) :
    fuel (contract e ps) < fuel e := by
  have one : x.1.1 ∈ liveNames e.2 := live_hit.mpr ⟨x,hx,Or.inl rfl⟩
  have two : x.1.2 ∈ liveNames e.2 := live_hit.mpr ⟨x,hx,Or.inr rfl⟩
  have joined : Linked (graph ps) x.1.1 x.1.2 :=
    Relation.EqvGen.rel _ _ (List.mem_map_of_mem hp)
  have common := rep_eq_of_linked one joined
  have proper : (liveNames (contract e ps).2).toFinset ⊂ (liveNames e.2).toFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun v hv => List.mem_toFinset.mpr (contract_names (List.mem_toFinset.mp hv)).1,?_⟩
    intro eq
    have keep (u : Nat) (hu : u ∈ liveNames e.2) : u ∈ liveNames (contract e ps).2 := by
      apply List.mem_toFinset.mp
      rw [eq]
      exact List.mem_toFinset.mpr hu
    rw [(contract_names (keep _ one)).2,(contract_names (keep _ two)).2] at common
    exact distinct common
  have short := Finset.card_lt_card proper
  simpa only [fuel,List.toFinset_card_of_nodup (live_nodup _)] using short

theorem contract_strict (e : Energy) (h : pins e ≠ []) :
    fuel (contract e (pins e)) < fuel e := by
  obtain ⟨p,r,hit⟩ := List.exists_cons_of_ne_nil h
  have hp : p ∈ pins e := by rw [hit]; exact List.mem_cons_self
  obtain ⟨x,hx,tightX,rfl⟩ := pin_source hp
  exact contract_strict_of_edge hp hx (bne_iff_ne.mp (Bool.and_eq_true_iff.mp tightX).1)

theorem sweep_progress (s : Option Energy) : sweep s = s ∨ rank (sweep s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    change step e = some e ∨ rank (step e) < rank (some e)
    by_cases low : e.1 < floor e.2
    · right
      simp [step,low,rank,rounds]
    · cases empty : (pins e).isEmpty
      · cases ready : XORSAT.solve (equations (pins e))
        · right
          simp [step,low,empty,ready,rank,rounds]
        · have nonempty : pins e ≠ [] := by intro eq; simp [eq] at empty
          have short := contract_strict e nonempty
          right
          simpa [step,low,empty,ready,rank,rounds] using short
      · left
        simp [step,low,empty]

theorem bounded_fixed (s : Option Energy) (n : Nat) (h : rank s ≤ n) :
    sweep (sweep^[n] s) = sweep^[n] s := by
  induction n generalizing s with
  | zero =>
    rcases sweep_progress s with stable | shorter
    · exact stable
    · omega
  | succ n ih =>
    rcases sweep_progress s with stable | shorter
    · simpa only [Function.iterate_fixed stable] using stable
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (e : Energy) : sweep (close e) = close e := by
  unfold close
  apply bounded_fixed
  have sub : (liveNames (normalize e).2).toFinset ⊆ (liveNames e.2).toFinset := fun _ hv =>
    List.mem_toFinset.mpr (normalize_names e (List.mem_toFinset.mp hv))
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (live_nodup _),List.toFinset_card_of_nodup (live_nodup _)] at le
  exact Nat.add_le_add_right le 1

theorem step_resources {e r : Energy} (h : step e = some r) :
    mass r ≤ mass e ∧ r.2.length ≤ e.2.length ∧ liveNames r.2 ⊆ liveNames e.2 := by
  by_cases low : e.1 < floor e.2
  · simp [step,low] at h
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simp [step,low,empty,ready] at h
      · have replace : contract e (pins e) = r := by simpa [step,low,empty,ready] using h
        subst r
        exact ⟨transport_mass ..,transport_count ..,fun _ hv => (contract_names hv).1⟩
    · have same : e = r := by simpa [step,low,empty] using h
      subst r
      exact ⟨le_rfl,le_rfl,List.Subset.refl _⟩

theorem step_slack {e r : Energy} (normal : NoLoops e) (h : step e = some r) :
    r.1 - floor r.2 ≤ e.1 - floor e.2 := by
  by_cases low : e.1 < floor e.2
  · simp [step,low] at h
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simp [step,low,empty,ready] at h
      · have replace : contract e (pins e) = r := by simpa [step,low,empty,ready] using h
        subst r
        exact transport_slack _ _ normal
    · have same : e = r := by simpa [step,low,empty] using h
      subst r
      exact le_rfl

theorem sweep_resources (e : Energy) (i : Nat) {r : Energy}
    (h : sweep^[i] (some (normalize e)) = some r) :
    mass r ≤ mass e ∧ r.2.length ≤ e.2.length ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero =>
    change some (normalize e) = some r at h
    rw [← Option.some.inj h]
    exact ⟨transport_mass ..,transport_count ..,normalize_names e⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases eq : sweep^[i] (some (normalize e)) with
    | none => simp [eq,sweep] at h
    | some state =>
      have current : step state = some r := by simpa [eq,sweep] using h
      obtain ⟨hm,hl,hn⟩ := ih eq
      obtain ⟨rm,rl,rn⟩ := step_resources current
      exact ⟨rm.trans hm,rl.trans hl,fun _ hv => hn (rn hv)⟩

def finish : Option Energy → Option Bool
  | none => some false
  | some e => Iteration.solveEnergy e

def solve (f : CNF Nat) : Option Bool := (compile f).bind (fun e => finish (close e))

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases decoded : compile f with
  | none => simp [solve,decoded] at h
  | some e =>
    have exit : finish (close e) = some ans := by simpa [solve,decoded] using h
    have good : ans = true ↔ OptionFeasible (close e) := by
      cases residual : close e with
      | none =>
        have eq : false = ans := by simpa [finish,residual] using exit
        simp [← eq,OptionFeasible]
      | some r =>
        have stop : Iteration.terminal (Iteration.close r) = some ans := by
          simpa [finish,Iteration.solveEnergy,residual] using exit
        exact (Iteration.terminal_exact stop).trans (Iteration.iterate_exact _ _)
    rw [good,close_exact]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a decoded).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a decoded).2.mpr ha⟩⟩

#print axioms pin_restore
#print axioms contract_exact_of_fit
#print axioms step_exact
#print axioms contract_strict_of_edge
#print axioms contract_strict
#print axioms close_fixed
#print axioms step_slack
#print axioms sweep_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget
