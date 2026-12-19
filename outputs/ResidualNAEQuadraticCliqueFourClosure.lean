import ResidualNAEQuadraticCliqueFourClosureResources

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure

open Cslib.Logic.PL
open Iteration (Feasible)
open Budget (mass edgeMass)

set_option maxHeartbeats 3600000

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (BoundaryClosure.next clauses e).orElse (fun _ => Select.next clauses e)

structure Preserved (source current : Energy) : Prop where
  feasible : Feasible current ↔ Feasible source
  count : current.2.length ≤ source.2.length
  names : liveNames current.2 ⊆ liveNames source.2
  mass_le : mass current ≤ 2*mass source
  from_uniform : UniformModFour source.2 → UniformModFour current.2 ∧ mass current ≤ mass source
  before_uniform : ¬ UniformModFour current.2 → mass current ≤ mass source

theorem Preserved.refl (e : Energy) : Preserved e e :=
  ⟨Iff.rfl,le_rfl,fun _ h => h,by omega,fun h => ⟨h,le_rfl⟩,fun _ => le_rfl⟩

theorem Preserved.trans {a b c : Energy} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  refine ⟨bc.feasible.trans ab.feasible,bc.count.trans ab.count,fun _ h => ab.names (bc.names h),?_,?_,?_⟩
  · by_cases uniform : UniformModFour b.2
    · exact (bc.from_uniform uniform).2.trans ab.mass_le
    · exact bc.mass_le.trans (Nat.mul_le_mul_left 2 (ab.before_uniform uniform))
  · intro uniform
    obtain ⟨same,hb⟩ := ab.from_uniform uniform
    obtain ⟨later,hc⟩ := bc.from_uniform same
    exact ⟨later,hc.trans hb⟩
  · intro no
    exact (bc.before_uniform no).trans (ab.before_uniform (fun uniform => no (bc.from_uniform uniform).1))

theorem Preserved.of_dilation {e r : Energy} {d : Int}
    (sound : Feasible r ↔ Feasible e) (count : r.2.length ≤ e.2.length)
    (names : liveNames r.2 ⊆ liveNames e.2) (choice : d = 1 ∨ d = 2)
    (prior : UniformModFour e.2 → d = 1 ∧ UniformModFour r.2) (scaled : d = 2 → UniformModFour r.2)
    (bound : mass r ≤ d.natAbs * mass e) : Preserved e r := by
  refine ⟨sound,count,names,?_,?_,?_⟩
  · rcases choice with one | two
    · simp [one] at bound
      omega
    · simpa [two] using bound
  · intro uniform
    obtain ⟨eq,now⟩ := prior uniform
    exact ⟨now,by simpa [eq] using bound⟩
  · intro no
    rcases choice with one | two
    · simpa [one] using bound
    · exact (no (scaled two)).elim

theorem next_properties {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    r.2.length < e.2.length ∧ Preserved e r := by
  cases small : BoundaryClosure.next clauses e with
  | some r₀ =>
    have ok : BoundaryClosure.next clauses e = some r := by simpa [next,small] using hit
    obtain ⟨sound,short,bound,names⟩ := BoundaryClosure.next_properties ok
    obtain ⟨later,earlier⟩ := BoundaryClosure.next_congruence ok
    exact ⟨short,⟨sound,short.le,names,bound,later,earlier⟩⟩
  | none =>
    have ok : Select.next clauses e = some r := by simpa [next,small] using hit
    obtain ⟨sound,short,names,d,choice,prior,scaled,bound⟩ := Select.next_properties ok
    exact ⟨short,.of_dilation sound short.le names choice prior scaled bound⟩

abbrev ScanState := Energy × Bool

def advanceWith (search : Energy → Option Energy) (s : ScanState) : ScanState :=
  if s.2 then (search s.1).elim (s.1,false) (·,true) else s

def start (e : Energy) : ScanState := (Budget.normalize e,true)

def intermediateWith (search : Energy → Option Energy) (e : Energy) (i : Nat) : ScanState :=
  (advanceWith search)^[i] (start e)

def closeWith (search : Energy → Option Energy) (e : Energy) : Energy :=
  (intermediateWith search e e.2.length).1

private theorem advance_with_properties {search : Energy → Option Energy}
    (sound : ∀ {e r}, search e = some r → Preserved e r) (s : ScanState) :
    Preserved s.1 (advanceWith search s).1 := by
  cases active : s.2 with
  | false =>
    have stay : (advanceWith search s).1 = s.1 := by simp [advanceWith,active]
    simpa only [stay] using Preserved.refl s.1
  | true =>
    cases hit : search s.1 with
    | none =>
      have stay : (advanceWith search s).1 = s.1 := by simp [advanceWith,active,hit]
      simpa only [stay] using Preserved.refl s.1
    | some out =>
      have moved : (advanceWith search s).1 = out := by simp [advanceWith,active,hit]
      simpa only [moved] using sound hit

theorem intermediate_with_properties {search : Energy → Option Energy}
    (sound : ∀ {e r}, search e = some r → Preserved e r) (e : Energy) (i : Nat) :
    Preserved e (intermediateWith search e i).1 := by
  induction i with
  | zero =>
    have resource := Budget.transport_mass [] e
    exact ⟨Budget.normalize_feasible e,Budget.transport_count [] e,Budget.normalize_names e,
      resource.trans (by omega),fun uniform => ⟨normalize_uniform_mod_four uniform,resource⟩,fun _ => resource⟩
  | succ i ih =>
    rw [intermediateWith,Function.iterate_succ_apply']
    exact ih.trans (advance_with_properties sound (intermediateWith search e i))

theorem uniform_with_from {search : Energy → Option Energy}
    (sound : ∀ {e r}, search e = some r → Preserved e r) (e : Energy) (i : Nat)
    (h : UniformModFour (intermediateWith search e i).1.2) (k : Nat) :
    UniformModFour (intermediateWith search e (i+k)).1.2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,intermediateWith,Function.iterate_succ_apply']
    exact ((advance_with_properties sound (intermediateWith search e (i+k))).from_uniform ih).1

def advance (clauses : Nat) : ScanState → ScanState := advanceWith (next clauses)

def intermediate (clauses : Nat) : Energy → Nat → ScanState := intermediateWith (next clauses)

def close (clauses : Nat) : Energy → Energy := closeWith (next clauses)

theorem intermediate_properties (clauses : Nat) (e : Energy) (i : Nat) : Preserved e (intermediate clauses e i).1 :=
  intermediate_with_properties (fun hit => (next_properties hit).2) e i

theorem close_properties (clauses : Nat) (e : Energy) : Preserved e (close clauses e) :=
  intermediate_properties clauses e e.2.length

theorem uniform_from (clauses : Nat) (e : Energy) (i : Nat)
    (h : UniformModFour (intermediate clauses e i).1.2) (k : Nat) :
    UniformModFour (intermediate clauses e (i+k)).1.2 :=
  uniform_with_from (fun hit => (next_properties hit).2) e i h k

theorem later_four_unscaled {clauses : Nat} {e r : Energy} {i : Nat} {p q : Ports}
    (pOrdered : Ordered p) (qOrdered : Ordered q)
    (step : advance clauses (intermediate clauses e i) = (r,true))
    (chosen : Select.rewriteAt clauses (intermediate clauses e i).1 p = some r)
    (doubled : Select.selectedScale (64*clauses) clauses (intermediate clauses e i).1 p = 2) (k : Nat) :
    Select.selectedScale (64*clauses) clauses (intermediate clauses e (i+1+k)).1 q = 1 := by
  have raised := Select.rewrite_doubled_uniform pOrdered chosen doubled
  have landed : intermediate clauses e (i+1) = (r,true) := by
    simpa only [intermediate,intermediateWith,advance,Function.iterate_succ_apply'] using step
  have current : UniformModFour (intermediate clauses e (i+1)).1.2 := by simpa only [landed] using raised
  exact Select.selected_scale_of_uniform _ _ _ qOrdered (uniform_from clauses e (i+1) current k)

private theorem fixed_from {search : Energy → Option Energy} {measure : Energy → Nat}
    (shortens : ∀ {e r}, search e = some r → measure r < measure e)
    (s : ScanState) (i : Nat) (budget : measure s.1 ≤ i)
    (quiet : s.2 = false → search s.1 = none) : search ((advanceWith search)^[i] s).1 = none := by
  induction i generalizing s with
  | zero =>
    change search s.1 = none
    cases chosen : search s.1 with
    | none => rfl
    | some r => have short := shortens chosen; omega
  | succ i ih =>
    cases active : s.2 with
    | false =>
      have fixed : advanceWith search s = s := by simp [advanceWith,active]
      simpa only [Function.iterate_fixed fixed] using quiet active
    | true =>
      cases chosen : search s.1 with
      | none =>
        have stop : advanceWith search s = (s.1,false) := by simp [advanceWith,active,chosen]
        have fixed : advanceWith search (s.1,false) = (s.1,false) := rfl
        rwa [Function.iterate_succ_apply,stop,Function.iterate_fixed fixed]
      | some r =>
        have move : advanceWith search s = (r,true) := by simp [advanceWith,active,chosen]
        have short := shortens chosen
        rw [Function.iterate_succ_apply,move]
        exact ih (r,true) (show measure r ≤ i by omega) (by simp)

theorem measured_fixed {search : Energy → Option Energy} {measure : Energy → Nat}
    (shortens : ∀ {e r}, search e = some r → measure r < measure e)
    (e : Energy) (budget : measure (Budget.normalize e) ≤ measure e) :
    search (intermediateWith search e (measure e)).1 = none :=
  fixed_from shortens (start e) (measure e) budget (by simp [start])

theorem close_with_fixed {search : Energy → Option Energy}
    (shortens : ∀ {e r}, search e = some r → r.2.length < e.2.length) (e : Energy) :
    search (closeWith search e) = none :=
  measured_fixed shortens e (Budget.transport_count [] e)

theorem close_joint_fixed (clauses : Nat) (e : Energy) :
    BoundaryClosure.next clauses (close clauses e) = none ∧ Select.next clauses (close clauses e) = none := by
  have exhausted : next clauses (close clauses e) = none :=
    close_with_fixed (fun hit => (next_properties hit).1) e
  cases old : BoundaryClosure.next clauses (close clauses e) with
  | none => exact ⟨rfl,by simpa [next,old] using exhausted⟩
  | some r => simp [next,old] at exhausted

theorem compiled_charge_cap {f : CNF Nat} {e : Energy} (compiled : compile f = some e) (i : Nat) :
    8*edgeMass (intermediate f.length e i).1.2 ≤ 64*f.length := by
  have initial := Select.compiled_mass compiled
  have bound := (intermediate_properties f.length e i).mass_le
  have edges : edgeMass (intermediate f.length e i).1.2 ≤ mass (intermediate f.length e i).1 := Nat.le_add_left ..
  omega

theorem fixed_no_large_cancellation {f : CNF Nat} {e : Energy} {p : Ports} {rs : List Record}
    (compiled : compile f = some e) (cut : p ∈ candidates (close f.length e).2)
    (sub : rs.Sublist (records f.length p (close f.length e).2))
    (zero : (Select.total Select.price rs).1 = 0) : (Select.total Select.price rs).2 ≤ 6 := by
  have fixed := (close_joint_fixed f.length e).2
  change (candidates (close f.length e).2).findSome? _ = none at fixed
  have impossible := List.findSome?_eq_none_iff.mp fixed p cut
  by_contra! large
  have cap := compiled_charge_cap compiled e.2.length
  have max := Select.selected_maximal (candidate_ordered cut) cap sub zero
  obtain ⟨r,got⟩ := Select.rewrite_at_total_of_reward (large.trans_le max)
  have bad : some r = none := got.symm.trans impossible
  cases bad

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

#print axioms next_properties
#print axioms Preserved.of_dilation
#print axioms intermediate_with_properties
#print axioms measured_fixed
#print axioms close_with_fixed
#print axioms intermediate_properties
#print axioms later_four_unscaled
#print axioms close_joint_fixed
#print axioms compiled_charge_cap
#print axioms fixed_no_large_cancellation
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure
