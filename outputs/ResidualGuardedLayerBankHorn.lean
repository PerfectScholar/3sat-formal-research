import ResidualGuardedLayerBank
import ResidualHornOrientationNative
import ResidualBinaryFramePolynomialNative

/-! Keep the factored cuts and evaluate them at one common least Horn model. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (tautology signedValue)

def candidates (p : Plan) : Plan := (p.map List.dedup).filter fun r => !tautology r

def contained (s r : Clause Nat) : Bool := s.all r.contains

def dominates (s r : Clause Nat) : Bool := decide (s.length < r.length) && contained s r

def prune (p : Plan) : Plan :=
  let ready := candidates p
  ready.filter fun r => !(ready.any (fun s => dominates s r))

def normalize (q : Query) : Query := (q.1,q.2.map prune)

private theorem all_consistent (r : Clause Nat) (a : Assignment) (all : ∀ l ∈ r, l.eval a = true) :
    tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,here,opposite⟩ := List.any_eq_true.mp yes
  have pos := all l here
  have neg := all _ (List.contains_iff_mem.mp opposite)
  obtain ⟨v,b⟩ := l
  cases b <;> simp [PropagationRepair.opposite,Literal.eval] at pos neg <;> simp_all

private theorem candidates_exact (p : Plan) (a : Assignment) : Cut (candidates p) a ↔ Cut p a := by
  constructor
  · rintro ⟨r,used,all⟩
    obtain ⟨raw,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact ⟨raw,here,fun l hit => all l (List.mem_dedup.mpr hit)⟩
  · rintro ⟨r,used,all⟩
    have good : ∀ l ∈ r.dedup, l.eval a = true := fun l hit => all l (List.mem_dedup.mp hit)
    exact ⟨r.dedup,List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simp [all_consistent _ _ good]⟩,good⟩

theorem prune_exact (p : Plan) (a : Assignment) : Cut (prune p) a ↔ Cut p a := by
  rw [← candidates_exact p a]
  constructor
  · rintro ⟨r,used,all⟩
    exact ⟨r,(List.mem_filter.mp used).1,all⟩
  · rintro ⟨r,used,all⟩
    classical
    let viable (n : Nat) : Prop := ∃ s ∈ candidates p, (∀ l ∈ s,l.eval a = true) ∧ s.length = n
    have witness : ∃ n, viable n := ⟨r.length,r,used,all,rfl⟩
    obtain ⟨s,hs,sound,smallest⟩ := Nat.find_spec witness
    have notDominated : ((candidates p).any (fun t => dominates t s)) = false := by
      apply Bool.eq_false_iff.mpr
      intro found
      obtain ⟨t,ht,cover⟩ := List.any_eq_true.mp found
      obtain ⟨fewer,sub⟩ := Bool.and_eq_true_iff.mp cover
      have holds : ∀ l ∈ t, l.eval a = true := fun l hl =>
        sound l (List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl))
      exact Nat.not_lt_of_ge (Nat.find_min' witness ⟨t,ht,holds,rfl⟩)
        (smallest ▸ of_decide_eq_true fewer)
    exact ⟨s,List.mem_filter.mpr ⟨hs,by simp [notDominated]⟩,sound⟩

theorem normalize_exact (q : Query) (a : Assignment) : Holds (normalize q) a ↔ Holds q a := by
  simp only [normalize,Holds,List.forall_mem_map,prune_exact]

def guardList (ps : Plans) : Clause Nat := ps.flatMap List.flatten

def board (q : Query) : CNF Nat :=
  PhaseJoin.Cofactor.HornBlock.Orientation.checks q.1 ++ unitRows (guardList q.2)

def Compatible (q : Query) (m : Assignment) : Prop :=
  (PolarityChange.formula m q.1).IsHorn ∧ ∀ l ∈ guardList q.2, l.eval m = true

theorem board_exact (q : Query) (m : Assignment) : (board q).eval m = true ↔ Compatible q m := by
  simp only [board,CNF.eval_append,Bool.and_eq_true,PhaseJoin.Cofactor.HornBlock.Orientation.checks_exact,
    unitRows_exact,Compatible]

theorem board_width (q : Query) : ∀ c ∈ board q,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with check | unit
  · exact PhaseJoin.Cofactor.HornBlock.Orientation.checks_width _ _ check
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    exact Nat.le_succ 1

private theorem guard_down {m a b : Assignment} {l : Literal Nat} (sign : l.eval m = true)
    (order : a l.1 ≤ b l.1) (used : l.eval (PolarityChange.assignment m b) = true) :
    l.eval (PolarityChange.assignment m a) = true := by
  obtain ⟨v,p⟩ := l
  cases p <;> cases hm : m v <;> cases ha : a v <;> cases hb : b v <;>
    simp_all [Literal.eval,PolarityChange.assignment,signedValue,show ¬ (true ≤ false) from by decide]

theorem cuts_down {q : Query} {m a b : Assignment} (ready : Compatible q m)
    (order : ∀ v,a v ≤ b v) (holds : ∀ p ∈ q.2, Cut p (PolarityChange.assignment m b)) :
    ∀ p ∈ q.2, Cut p (PolarityChange.assignment m a) := by
  intro p hp
  obtain ⟨r,used,all⟩ := holds p hp
  refine ⟨r,used,?_⟩
  intro l hit
  have occurs : l ∈ guardList q.2 :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_flatten.mpr ⟨r,used,hit⟩⟩
  exact guard_down (ready.2 l occurs) (order l.1) (all l hit)

def forcedNames (f : CNF Nat) : List Nat := HornSAT.forced f (f.numVars + 1)

def test (q : Query) (mask : List Nat) : Bool :=
  let painted := PolarityChange.formula mask.contains q.1
  let forced := forcedNames painted
  painted.eval forced.contains && q.2.all (fun p => checkedCut p (PolarityChange.assignment mask.contains forced.contains))

theorem test_exact {q : Query} {mask : List Nat} (ok : Compatible q mask.contains) :
    test q mask = true ↔ ∃ a, Holds q a := by
  let m := mask.contains
  let f := PolarityChange.formula m q.1
  let a := HornSAT.assignment f
  change (f.eval a && q.2.all (fun p => checkedCut p (PolarityChange.assignment m a))) = true ↔ _
  rw [Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨valid,all⟩
    exact ⟨PolarityChange.assignment m a,(PolarityChange.formula_eval m a q.1) ▸ valid,
      fun p used => (checkedCut_exact ..).mp (all p used)⟩
  · rintro ⟨w,valid,all⟩
    let b := PolarityChange.assignment m w
    have yes : f.eval b = true := by
      rw [show f = PolarityChange.formula m q.1 from rfl,PolarityChange.formula_eval,show b = PolarityChange.assignment m w from rfl,
        PolarityChange.assignment_inverse]
      exact valid
    have below := HornSAT.isLeast_assignment ok.1 ⟨b,yes⟩
    have edits : ∀ p ∈ q.2, Cut p (PolarityChange.assignment m b) := by
      simpa only [b,PolarityChange.assignment_inverse] using all
    exact ⟨below.1,fun p hp => (checkedCut_exact ..).mpr (cuts_down ok (below.2 yes) edits p hp)⟩

def orientedTest (q : Query) (mask : List Nat) : Option Bool :=
  if (board q).eval mask.contains then some (test q mask) else none

def solve (q : Query) : Option Bool :=
  let p := normalize q
  orientedTest p (BinaryFrameMonomials.center (board p))

def checked (p : CNF Nat × Query) : Option Bool :=
  if p.1 == source p.2 then solve p.2 else none

theorem solve_exact {q : Query} {b : Bool} (out : solve q = some b) : b = true ↔ (source q).Satisfiable := by
  unfold solve orientedTest at out
  dsimp only at out
  split at out
  next good =>
    obtain rfl := Option.some.inj out
    exact (test_exact ((board_exact ..).mp good)).trans
      ((exists_congr (normalize_exact q)).trans (source_sat q).symm)
  next => contradiction

theorem solve_total {q : Query} {m : Assignment} (possible : Compatible (normalize q) m) :
    ∃ b, solve q = some b := by
  let p := normalize q
  have found := TwoSAT.eval_assignment_of_satisfiable (board_width p) ⟨m,(board_exact ..).mpr possible⟩
  have check : (board p).eval (BinaryFrameMonomials.center (board p)).contains = true := by
    simpa only [BinaryFrameMonomials.center_reads] using found
  refine ⟨test p (BinaryFrameMonomials.center (board p)),?_⟩
  change orientedTest p (BinaryFrameMonomials.center (board p)) = _
  simp [orientedTest,check]

theorem checked_exact {p : CNF Nat × Query} {b : Bool} (out : checked p = some b) : b = true ↔ p.1.Satisfiable := by
  unfold checked at out
  split at out
  next shape => rw [beq_iff_eq.mp shape]; exact solve_exact out
  next => contradiction

end CanonicalResidual.GuardedLayerCut.Bank.Horn
