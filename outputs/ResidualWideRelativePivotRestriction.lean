import ResidualWideRelativeSharedPivotNative

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Entry.Exterior (Batch Ready Report Model stamp)
open AffineAbsorption (State)
open PhaseJoin
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1200000

def pivotReport (batch : Batch) (n : Nat) (b : Bool) (r : Report) : Report :=
  Condition.trimmed (Condition.condition batch.1 [(n,b)]) [n] r

theorem pivot_reports_are_mapped {batch : Batch} (ready : Ready batch) (n : Nat) (b : Bool) :
    (phase batch n b).2 = batch.2.map (pivotReport batch n b) := by
  rw [phase_to_restriction ready]
  rfl

def pinEquation (n : Nat) (b : Bool) (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.filter (· != n),e.rhs + ((e.vars.filter (· == n)).map (fun _ => b)).sum⟩

def pinState (n : Nat) (b : Bool) (s : State) : State :=
  (s.1.map (pinEquation n b),s.2.restrictList [(n,b)])

private theorem sum_update (n : Nat) (b : Bool) (a : Nat → Bool) (ns : List Nat) :
    (ns.map (Function.update a n b)).sum =
      ((ns.filter (· != n)).map a).sum + ((ns.filter (· == n)).map (fun _ => b)).sum := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    by_cases eq : v = n
    · subst v
      simp only [List.map_cons,List.sum_cons,Function.update_self,ih,List.filter_cons,beq_self_eq_true,
        bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
      ac_rfl
    · have ne : (v == n) = false := by simpa using eq
      have keep : (v != n) = true := by simpa using eq
      simp only [List.map_cons,List.sum_cons,Function.update_of_ne eq,ih,List.filter_cons,ne,keep,
        Bool.false_eq_true,ite_false,ite_true]
      ac_rfl

theorem pin_equation_exact (n : Nat) (b : Bool) (e : AffineEquation Nat) (a : Nat → Bool) :
    (pinEquation n b e).Holds a ↔ e.Holds (Function.update a n b) := by
  simp only [AffineEquation.Holds,pinEquation]
  rw [sum_update]
  generalize ((e.vars.filter (· != n)).map a).sum = x
  generalize ((e.vars.filter (· == n)).map (fun _ => b)).sum = y
  cases x <;> cases y <;> cases e.rhs <;> decide

theorem pin_state_exact (n : Nat) (b : Bool) (s : State) (a : Nat → Bool) :
    Entry.Holds (pinState n b s) a ↔ Entry.Holds s (Function.update a n b) := by
  simp only [Entry.Holds,pinState,AffineSystem.Holds,List.forall_mem_map,pin_equation_exact,
    CNF.eval_restrictList,CNF.applyAssignList_cons,CNF.applyAssignList_nil]

private theorem pin_scoped {ns : List Nat} {s : State} (h : Scoped ns s) (n : Nat) (b : Bool) :
    Scoped (ns.filter (fun v => !(v == n))) (pinState n b s) := by
  constructor
  · intro e he v hv
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp he
    obtain ⟨before,still⟩ := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨h.1 old used before,by simpa using still⟩
  · intro row hr
    change row ∈ s.2.restrict n b at hr
    obtain ⟨old,used,_,rfl⟩ := CNF.mem_restrict.mp hr
    refine ⟨List.filter_sublist.length_le.trans (h.2 old used).1,?_⟩
    intro l hl
    obtain ⟨before,still⟩ := List.mem_filter.mp hl
    refine List.mem_filter.mpr ⟨(h.2 old used).2 l before,?_⟩
    have live : l.1 ≠ n := CNF.fst_ne_of_mem_restrict hr hl
    simpa using live

theorem pivot_report_exact {batch : Batch} (ready : Ready batch) {r : Report} (used : r ∈ batch.2)
    (n : Nat) (b : Bool) (a : Nat → Bool) (outside : (phase batch n b).1.eval a = true) :
    stamp (pivotReport batch n b r).1 a ∈ (pivotReport batch n b r).2.2 ↔
      stamp r.1 (Function.update a n b) ∈ r.2.2 := by
  have small : Ready (batch.1,[r]) := by
    refine ⟨ready.1,?_⟩
    intro q hq
    have eq := List.mem_singleton.mp hq
    subst q
    exact ready.2 r used
  have safe : SemanticSupport.FloodClosure.collision [(n,b)] = false := by
    cases b <;> simp [SemanticSupport.FloodClosure.collision]
  have base : (batch.1.restrictList [(n,b)]).eval a = true := by
    rw [phase_to_restriction ready] at outside
    exact outside
  have lifted : batch.1.eval (Function.update a n b) = true := (CNF.eval_restrictList ..).symm.trans base
  have exact_ := Condition.restrict_model small safe a
  simpa only [Model,Condition.restrict,List.map_cons,List.map_nil,List.forall_mem_singleton,
    CNF.applyAssignList_cons,CNF.applyAssignList_nil,base,lifted,true_and,pivotReport] using exact_

theorem assemble_phase_total {batch : Batch} (ready : Ready batch) (assembled : (Entry.assemble batch).isSome = true)
    (n : Nat) (b : Bool) : (Entry.assemble (phase batch n b)).isSome = true := by
  apply (Entry.assemble_domain _ (phase_ready ready n b)).mpr
  intro t used
  rw [pivot_reports_are_mapped ready] at used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨s,shape,valid⟩ := (Entry.assemble_domain batch ready).mp assembled r hr
  refine ⟨pinState n b s,?_,?_⟩
  · simpa only [pivotReport,Condition.trimmed,List.contains_cons,List.contains_nil,Bool.or_false]
      using pin_scoped shape n b
  · intro a outside
    have lifted : batch.1.eval (Function.update a n b) = true := by
      rw [phase_to_restriction ready] at outside
      exact (CNF.eval_restrictList ..).symm.trans outside
    rw [pin_state_exact,valid _ lifted,pivot_report_exact ready hr n b a outside]

theorem all_pivots_total {batch : Batch} (ready : Ready batch) (assembled : (Entry.assemble batch).isSome = true)
    (n : Nat) : (forPivot batch n).isSome = true :=
  (forPivot_domain batch n).mpr (assemble_phase_total ready assembled n)

theorem pin_assembled_exact {batch : Batch} {s : State} (ready : Ready batch) (found : Entry.assemble batch = some s)
    (n : Nat) (b : Bool) (a : Nat → Bool) : Entry.Holds (pinState n b s) a ↔ Model (phase batch n b) a := by
  rw [pin_state_exact,Entry.assemble_exact ready found,phase_to_restriction ready]
  have safe : SemanticSupport.FloodClosure.collision [(n,b)] = false := by
    cases b <;> simp [SemanticSupport.FloodClosure.collision]
  exact (Condition.restrict_model ready safe a).symm

def pickFirst (batch : Batch) : Option Pair :=
  ((names batch).take 1).findSome? (forPivot batch)

theorem pick_first_exact {batch : Batch} (ready : Ready batch) (assembled : (Entry.assemble batch).isSome = true) :
    pick batch = pickFirst batch := by
  unfold pick pickFirst
  cases ns : names batch with
  | nil => rfl
  | cons n tail =>
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (all_pivots_total ready assembled n)
    simp [found]

private abbrev EncBatch := encPair encCNF
  (encList (encPair (encList encNat) (encPair (encList BatchBinary.encRow) (encList BatchBinary.encRow))))

private abbrev EncAnswer := encOption (encPair (encPair XORSAT.encoding encCNF) (encPair XORSAT.encoding encCNF))

theorem pick_first_poly : ComputableInPolyTime pickFirst EncBatch EncAnswer := by
  have first : ComputableInPolyTime (fun batch => (names batch).take 1) EncBatch (encList encNat) :=
    (takeUnary encNat).comp (names_poly.prod (const (encOut := encUnary) 1))
  exact findSome_poly first forPivot_poly

end CanonicalResidual.WideRelativeCompletion.SharedPivot
