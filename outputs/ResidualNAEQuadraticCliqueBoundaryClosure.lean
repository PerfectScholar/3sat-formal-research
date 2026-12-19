import ResidualNAEQuadraticCliqueBoundaryCongruence
import ResidualNAEQuadraticCliqueTripleRewriteEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure

open Cslib.Logic.PL
open Iteration (Feasible)
open Budget (mass)

set_option maxHeartbeats 2400000

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (PairBoundary.Summary.next clauses e).orElse (fun _ => TripleBoundary.next clauses e)

theorem next_properties {clauses : Nat} {e r : Energy} (h : next clauses e = some r) :
    (Feasible r ↔ Feasible e) ∧ r.2.length < e.2.length ∧ mass r ≤ 2*mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  cases pair : PairBoundary.Summary.next clauses e with
  | some r₁ =>
    have hit : PairBoundary.Summary.next clauses e = some r := by simpa [next,pair] using h
    obtain ⟨sound,short,small,names⟩ := PairBoundary.Summary.next_exact hit
    exact ⟨sound,short,small.trans (by omega),names⟩
  | none =>
    have hit : TripleBoundary.next clauses e = some r := by simpa [next,pair] using h
    exact ⟨TripleBoundary.next_exact hit,TripleBoundary.next_resources hit⟩

abbrev ScanState := Energy × Bool

def advance (clauses : Nat) (s : ScanState) : ScanState :=
  if s.2 then (next clauses s.1).elim (s.1,false) (·,true) else s

def start (e : Energy) : ScanState := (Budget.normalize e,true)

def intermediate (clauses : Nat) (e : Energy) (n : Nat) : ScanState := (advance clauses)^[n] (start e)

def close (clauses : Nat) (e : Energy) : Energy := (intermediate clauses e e.2.length).1

private theorem advance_properties (clauses : Nat) (s : ScanState) :
    let r := (advance clauses s).1
    (Feasible r ↔ Feasible s.1) ∧ r.2.length ≤ s.1.2.length ∧ mass r ≤ 2*mass s.1 ∧ liveNames r.2 ⊆ liveNames s.1.2 := by
  cases active : s.2 with
  | false =>
    have stay : advance clauses s = s := by simp [advance,active]
    simp only [stay]
    exact ⟨trivial,le_rfl,by omega,fun _ h => h⟩
  | true =>
    cases h : next clauses s.1 with
    | none =>
      have same : (advance clauses s).1 = s.1 := by simp [advance,active,h]
      simp only [same]
      exact ⟨trivial,le_rfl,by omega,fun _ h => h⟩
    | some out =>
      have landed : (advance clauses s).1 = out := by simp [advance,active,h]
      obtain ⟨sound,short,bound,names⟩ := next_properties h
      simpa only [landed] using (show (Feasible out ↔ Feasible s.1) ∧ out.2.length ≤ s.1.2.length ∧
        mass out ≤ 2*mass s.1 ∧ liveNames out.2 ⊆ liveNames s.1.2 from ⟨sound,short.le,bound,names⟩)

theorem intermediate_properties (clauses : Nat) (e : Energy) (i : Nat) :
    let r := (intermediate clauses e i).1
    (Feasible r ↔ Feasible e) ∧ r.2.length ≤ e.2.length ∧ mass r ≤ 2^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i with
  | zero =>
    simp only [intermediate,Function.iterate_zero_apply,start,pow_zero,one_mul]
    exact ⟨Budget.normalize_feasible e,Budget.transport_count [] e,Budget.transport_mass [] e,Budget.normalize_names e⟩
  | succ i ih =>
    let s := intermediate clauses e i
    obtain ⟨old,oldCount,oldMass,oldNames⟩ := ih
    obtain ⟨same,count,bound,names⟩ := advance_properties clauses s
    simp only [intermediate,Function.iterate_succ_apply']
    change (Feasible (advance clauses s).1 ↔ Feasible e) ∧ (advance clauses s).1.2.length ≤ e.2.length ∧
      mass (advance clauses s).1 ≤ 2^(i+1)*mass e ∧ liveNames (advance clauses s).1.2 ⊆ liveNames e.2
    refine ⟨same.trans old,count.trans oldCount,?_,fun _ h => oldNames (names h)⟩
    exact bound.trans ((Nat.mul_le_mul_left 2 oldMass).trans_eq (by rw [pow_succ',Nat.mul_assoc]))

theorem next_congruence {clauses : Nat} {e r : Energy} (h : next clauses e = some r) :
    (UniformModFour e.2 → UniformModFour r.2 ∧ mass r ≤ mass e) ∧
      (¬ UniformModFour r.2 → mass r ≤ mass e) := by
  cases pair : PairBoundary.Summary.next clauses e with
  | some r₁ =>
    have hit : PairBoundary.Summary.next clauses e = some r := by simpa [next,pair] using h
    have bound := (PairBoundary.Summary.next_exact hit).2.2.1
    exact ⟨fun old => ⟨PairBoundary.Summary.next_uniform hit old,bound⟩,fun _ => bound⟩
  | none =>
    have hit : TripleBoundary.next clauses e = some r := by simpa [next,pair] using h
    obtain ⟨d,casesD,fromOld,fromScale,bound⟩ := TripleBoundary.next_dilation hit
    constructor
    · intro old
      obtain ⟨one,uniform⟩ := fromOld old
      exact ⟨uniform,by simpa [one] using bound⟩
    · intro notUniform
      rcases casesD with one | two
      · simpa [one] using bound
      · exact (notUniform (fromScale two)).elim

private theorem advance_congruence (clauses : Nat) (s : ScanState) :
    let r := (advance clauses s).1
    (UniformModFour s.1.2 → UniformModFour r.2 ∧ mass r ≤ mass s.1) ∧
      (¬ UniformModFour r.2 → mass r ≤ mass s.1) := by
  cases active : s.2 with
  | false => simp [advance,active]
  | true =>
    cases hit : next clauses s.1 with
    | none => simp [advance,active,hit]
    | some r => simpa [advance,active,hit] using next_congruence hit

theorem intermediate_sharp_mass (clauses : Nat) (e : Energy) (i : Nat) :
    let r := (intermediate clauses e i).1
    (UniformModFour e.2 → UniformModFour r.2 ∧ mass r ≤ mass e) ∧
      (¬ UniformModFour r.2 → mass r ≤ mass e) ∧ mass r ≤ 2 * mass e := by
  induction i with
  | zero =>
    have norm := Budget.transport_mass [] e
    exact ⟨fun h => ⟨normalize_uniform_mod_four h,norm⟩,fun _ => norm,norm.trans (by omega)⟩
  | succ i ih =>
    let s := intermediate clauses e i
    let r := (advance clauses s).1
    obtain ⟨fromStart,beforeSmall,beforeBound⟩ := ih
    obtain ⟨fromLast,afterSmall⟩ := advance_congruence clauses s
    have advanceMass : mass r ≤ 2*mass s.1 := (advance_properties clauses s).2.2.1
    simp only [intermediate,Function.iterate_succ_apply']
    change (UniformModFour e.2 → UniformModFour r.2 ∧ mass r ≤ mass e) ∧
      (¬ UniformModFour r.2 → mass r ≤ mass e) ∧ mass r ≤ 2 * mass e
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨old,cap⟩ := fromStart h
      obtain ⟨new,le⟩ := fromLast old
      exact ⟨new,le.trans cap⟩
    · intro hn
      have beforeNot : ¬ UniformModFour s.1.2 := fun old => hn (fromLast old).1
      exact (afterSmall hn).trans (beforeSmall beforeNot)
    · by_cases old : UniformModFour s.1.2
      · exact (fromLast old).2.trans beforeBound
      · exact advanceMass.trans (Nat.mul_le_mul_left 2 (beforeSmall old))

theorem uniform_from (clauses : Nat) (e : Energy) (i : Nat) (h : UniformModFour (intermediate clauses e i).1.2) (k : Nat) :
    UniformModFour (intermediate clauses e (i+k)).1.2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [intermediate,Function.iterate_succ_apply']
    exact ((advance_congruence clauses (intermediate clauses e (i+k))).1 ih).1

theorem later_triple_unscaled {clauses : Nat} {e r : Energy} {i : Nat} {p q : TripleBoundary.Ports}
    (pOrdered : TripleBoundary.Ordered p) (qOrdered : TripleBoundary.Ordered q)
    (step : advance clauses (intermediate clauses e i) = (r,true))
    (chosen : TripleBoundary.rewriteAt clauses (intermediate clauses e i).1 p = some r)
    (doubled : TripleBoundary.scale (TripleBoundary.pooledProfile clauses p (intermediate clauses e i).1.2) = 2) (k : Nat) :
    TripleBoundary.scale (TripleBoundary.pooledProfile clauses q (intermediate clauses e (i+1+k)).1.2) = 1 := by
  have raised := TripleBoundary.rewrite_uniform pOrdered chosen (Or.inr doubled)
  have landed : intermediate clauses e (i+1) = (r,true) := by
    simpa only [intermediate,Function.iterate_succ_apply'] using step
  have startUniform : UniformModFour (intermediate clauses e (i+1)).1.2 := by simpa only [landed] using raised
  exact TripleBoundary.scale_of_uniform qOrdered clauses (uniform_from clauses e (i+1) startUniform k)

private theorem fixed_from (clauses : Nat) (s : ScanState) (i : Nat) (budget : s.1.2.length ≤ i)
    (quiet : s.2 = false → next clauses s.1 = none) : next clauses ((advance clauses)^[i] s).1 = none := by
  induction i generalizing s with
  | zero =>
    change next clauses s.1 = none
    cases chosen : next clauses s.1 with
    | none => rfl
    | some r => have short := (next_properties chosen).2.1; omega
  | succ i ih =>
    cases active : s.2 with
    | false =>
      have fixed : advance clauses s = s := by simp [advance,active]
      simpa only [Function.iterate_fixed fixed] using quiet active
    | true =>
      cases chosen : next clauses s.1 with
      | none =>
        have stop : advance clauses s = (s.1,false) := by simp [advance,active,chosen]
        have fixed : advance clauses (s.1,false) = (s.1,false) := rfl
        rwa [Function.iterate_succ_apply,stop,Function.iterate_fixed fixed]
      | some r =>
        have move : advance clauses s = (r,true) := by simp [advance,active,chosen]
        have short := (next_properties chosen).2.1
        rw [Function.iterate_succ_apply,move]
        exact ih (r,true) (show r.2.length ≤ i by omega) (by simp)

theorem close_exact (clauses : Nat) (e : Energy) : Feasible (close clauses e) ↔ Feasible e :=
  (intermediate_properties clauses e e.2.length).1

theorem close_joint_fixed (clauses : Nat) (e : Energy) :
    PairBoundary.Summary.next clauses (close clauses e) = none ∧ TripleBoundary.next clauses (close clauses e) = none := by
  have exhausted : next clauses (close clauses e) = none :=
    fixed_from clauses (start e) e.2.length (Budget.transport_count [] e) (by simp [start])
  cases old : PairBoundary.Summary.next clauses (close clauses e) with
  | none => exact ⟨rfl,by simpa [next,old] using exhausted⟩
  | some r => simp [next,old] at exhausted

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => PairBoundary.run clauses (close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : run clauses e = some ans) : ans = true ↔ Feasible e := by
  cases base : TripleBoundary.run clauses e with
  | some b => exact TripleBoundary.run_exact (show TripleBoundary.run clauses e = some ans by simpa [run,base] using hit)
  | none =>
    have after : PairBoundary.run clauses (close clauses e) = some ans := by simpa [run,base] using hit
    have wrapped : PairBoundary.Summary.run clauses (close clauses e) = some ans := by simp [PairBoundary.Summary.run,after]
    exact (PairBoundary.Summary.run_exact wrapped).trans (close_exact clauses e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (hit : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at hit
  | some e =>
    have output : run f.length e = some ans := by simpa [solve,source] using hit
    exact (run_exact output).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms next_properties
#print axioms intermediate_properties
#print axioms intermediate_sharp_mass
#print axioms later_triple_unscaled
#print axioms close_joint_fixed
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure
