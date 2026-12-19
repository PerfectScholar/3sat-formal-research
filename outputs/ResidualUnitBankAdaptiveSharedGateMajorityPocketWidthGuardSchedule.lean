import ResidualUnitBankAdaptiveSharedGateMajorityPocketWidthGuard

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard
namespace Schedule

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows)
open OneTerminalBatch (Free)
open MajorityPocket (Trial pocket)
open Conflict (Shape feasible feasible_exact prepared_shape budget)

set_option maxHeartbeats 750000

def wantsGuard (s next : Plan) : Bool := BinaryCells.binary (trim s) && !BinaryCells.binary (trim next)

def advance (s : Plan) : Plan :=
  let next := Conflict.advance s
  if wantsGuard s next then (pick (s,Conflict.released s)).getD next else next

theorem advance_cases (s : Plan) :
    advance s = Conflict.advance s ∨ pick (s,Conflict.released s) = some (advance s) := by
  by_cases trigger : wantsGuard s (Conflict.advance s) = true
  · cases answer : pick (s,Conflict.released s) with
    | none => left; simp [advance,trigger,answer]
    | some a => right; simp [advance,trigger,answer]
  · left; simp [advance,trigger]

theorem binary_step_agrees {s : Plan} (small : BinaryCells.binary (trim (Conflict.advance s)) = true) :
    advance s = Conflict.advance s := by simp [advance,wantsGuard,small]

private theorem possible_names (s : Plan) {v : Nat} (h : v ∈ Conflict.released s) :
    v ∈ s.1.distinctVars ∧ v ∉ s.2.2 := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  exact ⟨(frontier_literal hl).1,(frontier_literal hl).2.1⟩

theorem advance_same (s : Plan) : (advance s).1 = s.1 ∧ (advance s).2.1 = s.2.1 := by
  rcases advance_cases s with old | found
  · rw [old]; exact Conflict.advance_same s
  · rw [(pick_result found).1]
    exact ⟨rfl,rfl⟩

theorem advance_extensive (s : Plan) : s.2.2 ⊆ (advance s).2.2 := by
  rcases advance_cases s with old | found
  · rw [old]; exact Conflict.advance_extensive s
  · rw [(pick_result found).1]
    exact fun _ h => List.mem_append_left _ h

theorem advance_shape {s : Plan} (valid : Shape s) : Shape (advance s) := by
  rcases advance_cases s with old | found
  · rw [old]; exact Conflict.advance_shape valid
  · rw [(pick_result found).1]
    have extra : (changed s.2.1 (Conflict.released s) (model (s,Conflict.released s)).contains).Nodup :=
      (List.nodup_dedup _).sublist List.filter_sublist
    refine ⟨List.nodup_append.mpr ⟨valid.1,extra,?_⟩,?_⟩
    · exact fun x hx y hy eq => (possible_names s (List.mem_filter.mp hy).1).2 (eq ▸ hx)
    · intro v hv
      exact (List.mem_append.mp hv).elim (fun old => valid.2 old)
        (fun new => (possible_names s (List.mem_filter.mp new).1).1)

theorem advance_strict {s : Plan} (new : advance s ≠ s) : s.2.2.length < (advance s).2.2.length := by
  rcases advance_cases s with old | found
  · rw [old]; exact Conflict.advance_strict (fun same => new (old.trans same))
  · have result := (pick_result found).1
    let extra := changed s.2.1 (Conflict.released s) (model (s,Conflict.released s)).contains
    have someName : extra ≠ [] := by
      intro none
      apply new
      rw [result]
      change (s.1,s.2.1,s.2.2 ++ extra) = s
      simp [none]
    have grows := List.length_pos_iff.mpr someName
    rw [result]
    change s.2.2.length < (s.2.2 ++ extra).length
    rw [List.length_append]
    omega

def close (s : Plan) : Plan := advance^[budget s] s

theorem rounds_shape {s : Plan} (valid : Shape s) (k : Nat) :
    let next := advance^[k] s
    next.1 = s.1 ∧ next.2.1 = s.2.1 ∧ Shape next := by
  induction k with
  | zero => exact ⟨rfl,rfl,valid⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(advance_same _).1.trans ih.1,(advance_same _).2.trans ih.2.1,advance_shape ih.2.2⟩

theorem rounds_extensive (s : Plan) (k : Nat) : s.2.2 ⊆ (advance^[k] s).2.2 := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => advance_extensive _ (ih h)

private theorem fixed_after (n : Nat) (s : Plan) (valid : Shape s)
    (room : s.1.distinctVars.length ≤ s.2.2.length + n) :
    advance (advance^[n] s) = advance^[n] s := by
  induction n generalizing s with
  | zero =>
    change advance s = s
    by_contra changeState
    have more := advance_strict changeState
    have next := advance_shape valid
    have count := next.1.length_le_of_subset next.2
    rw [(advance_same s).1] at count
    omega
  | succ n ih =>
    by_cases settled : advance s = s
    · rwa [Function.iterate_fixed settled]
    · have grow := advance_strict settled
      rw [Function.iterate_succ_apply]
      apply ih _ (advance_shape valid)
      rw [(advance_same s).1]
      omega

theorem close_fixed {s : Plan} (valid : Shape s) : advance (close s) = close s := by
  apply fixed_after _ s valid
  have bound := valid.1.length_le_of_subset valid.2
  unfold budget
  omega

def check (f : CNF Nat) (area : Names) : Bool := feasible (close (prepare f area))

theorem successful_rounds_agree {s : Plan} {n : Nat} (success : feasible (Conflict.advance^[n] s) = true) :
    advance^[n] s = Conflict.advance^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at success
    have small : BinaryCells.binary (trim (Conflict.advance s)) = true := by
      by_contra bad
      have fixed : Conflict.advance (Conflict.advance s) = Conflict.advance s := by
        change (if BinaryCells.binary (trim (Conflict.advance s)) then
          if TwoSAT.solve (trim (Conflict.advance s)) then Conflict.advance s
          else widen (Conflict.advance s) else Conflict.advance s) = Conflict.advance s
        rw [ite_eq_right bad]
      have impossible : feasible (Conflict.advance s) = true := by
        simpa only [Function.iterate_fixed fixed] using success
      simp [feasible,bad] at impossible
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,binary_step_agrees small]
    exact ih success

theorem retains_check {f : CNF Nat} {area : Names} (good : Conflict.check f area = true) : check f area = true := by
  let s := prepare f area
  have prior : feasible (Conflict.advance^[budget s] s) = true := good
  change feasible (advance^[budget s] s) = true
  rwa [successful_rounds_agree prior]

def witness (f : CNF Nat) (area : Names) : Names :=
  let s := close (prepare f area)
  let model := BinaryFrameMonomials.center (trim s)
  area.filter (compose s.2.1 s.2.2 model.contains)

theorem witness_certified {f : CNF Nat} {area : Names} (good : check f area = true) :
    (localRows f area).all (MajorityPocket.covers area (witness f area)) = true := by
  let s := close (prepare f area)
  obtain ⟨width,possible⟩ := (feasible_exact s).mp good
  let a := (BinaryFrameMonomials.center (trim s)).contains
  have works : (trim s).eval a = true := by
    change (trim s).eval ((BinaryFrameMonomials.center (trim s)).contains) = true
    rw [BinaryFrameMonomials.center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable width possible
  have body := (trim_exact s a).mp works
  have same : s.1 = (prepare f area).1 := (rounds_shape (prepared_shape f area) _).1
  apply List.all_eq_true.mpr
  intro c hc
  have listed : project area c ∈ s.1 := same.symm ▸ List.mem_map_of_mem hc
  obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp body _ listed)
  obtain ⟨atC,atArea⟩ := List.mem_filter.mp hl
  have verified : (witness f area).contains l.1 = l.2 := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem]
    change l.1 ∈ area.filter (compose s.2.1 s.2.2 a) ↔ l.2 = true
    rw [List.mem_filter]
    change compose s.2.1 s.2.2 a l.1 = l.2 at bit
    simp [List.contains_iff_mem.mp atArea,bit]
  exact List.any_eq_true.mpr ⟨l,atC,Bool.and_eq_true_iff.mpr ⟨atArea,beq_iff_eq.mpr verified⟩⟩

theorem check_free {f : CNF Nat} {area : Names} (checked : check f area = true) : Free f area := by
  let votes := witness f area
  intro a
  let b (v : Nat) := if area.contains v then votes.contains v else a v
  refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (witness_certified checked) c hc)
  obtain ⟨inside,sign⟩ := Bool.and_eq_true_iff.mp yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  change (if area.contains l.1 = true then votes.contains l.1 else a l.1) = l.2
  rw [ite_eq_left inside]
  exact beq_iff_eq.mp sign

def offer (q : MajorityPocket.Query) (seed : Nat) : List Names :=
  let s := pocket (q,seed)
  if check q.1 s then [s] else []

def atPort (q : MajorityPocket.Query) : List Names := q.1.distinctVars.flatMap (offer q)
def areas (f : CNF Nat) : List Names := f.distinctVars.flatMap (fun root => atPort (f,root))
def contract (f : CNF Nat) : CNF Nat := outsideRows f (areas f).flatten

theorem area_free {f : CNF Nat} {s : Names} (used : s ∈ areas f) : Free f s := by
  obtain ⟨v,_,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨w,_,seen⟩ := List.mem_flatMap.mp listed
  by_cases ok : check f (pocket ((f,v),w)) = true
  · have same : s = pocket ((f,v),w) := by simpa [offer,ok] using seen
    exact same ▸ check_free ok
  · simp [offer,ok] at seen

theorem pocket_listed {f : CNF Nat} {root seed : Nat} (rootLive : root ∈ f.distinctVars)
    (seedLive : seed ∈ f.distinctVars) (yes : check f (pocket ((f,root),seed)) = true) :
    pocket ((f,root),seed) ∈ areas f := by
  refine List.mem_flatMap.mpr ⟨root,rootLive,List.mem_flatMap.mpr ⟨seed,seedLive,?_⟩⟩
  simp [offer,yes]

theorem contract_exact (f : CNF Nat) (a : Nat → Bool) :
    (contract f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ (areas f).flatten,b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ => area_free) a

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,works⟩ := (contract_exact f a).mp ok
    exact ⟨b,works⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(contract_exact f a).mpr ⟨a,fun _ _ => rfl,ok⟩⟩

def run (f : CNF Nat) : Option Bool := (RelaxationClosure.run (contract f)).orElse (fun _ => Conflict.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ a => (RelaxationClosure.run_exact a).trans (contract_sat f))
    (fun _ a => Conflict.run_exact a) hit

end Schedule
end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard
