import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairNative
import ResidualGuardedLayerBankBranchConflictNative

/-! Reopen only frozen names appearing in source clauses of a binary conflict.
A source row for each member of the core gives a clause that every witness
must satisfy by changing a frozen literal. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows)
open OneTerminalBatch (Free)
open MajorityPocket (Trial Query pocket)
open GuardedLayerCut.Bank.Horn.Branch.Board (core core_sublist core_unsat)

set_option maxHeartbeats 750000

abbrev Plan := Repair.Plan

def matchesOrigin (s : Plan) (c r : Clause Nat) : Bool :=
  !(r.any (fixedTrue s.2.1 s.2.2)) && (project s.2.2 r == c)

def origin (s : Plan) (c : Clause Nat) : Option (Clause Nat) := (s.1.filter (matchesOrigin s c)).head?

def origins (s : Plan) (c : CNF Nat) : CNF Nat := c.filterMap (origin s)

def frontier (s : Plan) (c : CNF Nat) : Clause Nat :=
  ((origins s c).flatten.filter fun l => !s.2.2.contains l.1).dedup

private theorem origin_facts {s : Plan} {c r : Clause Nat} (hit : origin s c = some r) :
    r ∈ s.1 ∧ r.any (fixedTrue s.2.1 s.2.2) = false ∧ project s.2.2 r = c := by
  have linked : r ∈ s.1.filter (matchesOrigin s c) := by
    unfold origin at hit
    cases enum : s.1.filter (matchesOrigin s c) with
    | nil => simp [enum] at hit
    | cons first rest =>
      have same : first = r := by simpa [enum] using hit
      rw [← same]
      exact List.mem_cons_self
  obtain ⟨listed,correct⟩ := List.mem_filter.mp linked
  obtain ⟨no,same⟩ := Bool.and_eq_true_iff.mp correct
  refine ⟨listed,?_,beq_iff_eq.mp same⟩
  cases h : r.any (fixedTrue s.2.1 s.2.2) <;> simp [h] at no ⊢

private theorem origin_exists {s : Plan} {c : Clause Nat} (there : c ∈ trim s) :
    ∃ r,origin s c = some r := by
  obtain ⟨r,present,equal⟩ := List.mem_map.mp there
  obtain ⟨listed,keep⟩ := List.mem_filter.mp present
  have h : r ∈ s.1.filter (matchesOrigin s c) :=
    List.mem_filter.mpr ⟨listed,Bool.and_eq_true_iff.mpr ⟨keep,beq_iff_eq.mpr equal⟩⟩
  cases enum : s.1.filter (matchesOrigin s c) with
  | nil => exact (List.not_mem_nil (enum ▸ h)).elim
  | cons first _ => exact ⟨first,by simp [origin,enum]⟩

theorem frontier_literal {s : Plan} {c : CNF Nat} {l : Literal Nat} (used : l ∈ frontier s c) :
    l.1 ∈ s.1.distinctVars ∧ l.1 ∉ s.2.2 ∧ s.2.1.contains l.1 ≠ l.2 := by
  obtain ⟨present,stays⟩ := List.mem_filter.mp (List.mem_dedup.mp used)
  obtain ⟨r,listed,lit⟩ := List.mem_flatten.mp present
  obtain ⟨row,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨source,notSat,_⟩ := origin_facts hit
  have off : l.1 ∉ s.2.2 := by simpa using stays
  refine ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,source,l.2,lit⟩),off,?_⟩
  intro conflicting
  have satRow : r.any (fixedTrue s.2.1 s.2.2) = true := List.any_eq_true.mpr
    ⟨l,lit,Bool.and_eq_true_iff.mpr ⟨stays,beq_iff_eq.mpr conflicting⟩⟩
  exact Bool.false_ne_true (notSat.symm.trans satRow)

theorem conflict_demands_flip {s : Plan} {c : CNF Nat}
    (sub : c ⊆ trim s) (unsat : ¬ c.Satisfiable) {a : Nat → Bool} (model : s.1.eval a = true) :
    ∃ l ∈ frontier s c,a l.1 = l.2 := by
  by_contra! none
  apply unsat
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨source,hit⟩ := origin_exists (sub hr)
  obtain ⟨before,_,same⟩ := origin_facts hit
  have known : source ∈ origins s c := List.mem_filterMap.mpr ⟨r,hr,hit⟩
  obtain ⟨l,hl,works⟩ := (Clause.eval_eq_true_iff a source).mp ((CNF.eval_eq_true_iff ..).mp model source before)
  have movable : s.2.2.contains l.1 = true := by
    by_contra off
    have apart : l.1 ∉ s.2.2 := fun h => off (List.contains_iff_mem.mpr h)
    have existsFront : l ∈ frontier s c := List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_flatten.mpr ⟨source,known,hl⟩,by simp [apart]⟩)
    exact none l existsFront works
  rw [← same]
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,movable⟩,works⟩

def conflict (s : Plan) : Clause Nat := frontier s (core (trim s))

private theorem failed_unsat {s : Plan} (small : BinaryCells.binary (trim s) = true)
    (failed : TwoSAT.solve (trim s) ≠ true) : ¬ (trim s).Satisfiable :=
  fun model => failed ((TwoSAT.solve_eq_true_iff ..).mpr ⟨(BinaryCells.binary_iff _).mp small,model⟩)

theorem conflict_required {s : Plan} (small : BinaryCells.binary (trim s) = true)
    (failed : TwoSAT.solve (trim s) ≠ true) {a : Nat → Bool} (model : s.1.eval a = true) :
    ∃ l ∈ conflict s,a l.1 = l.2 :=
  conflict_demands_flip (core_sublist _).subset (core_unsat ((BinaryCells.binary_iff _).mp small)
    (failed_unsat small failed)) model

theorem empty_conflict_unsat {s : Plan} (small : BinaryCells.binary (trim s) = true)
    (failed : TwoSAT.solve (trim s) ≠ true) (empty : conflict s = []) : ¬ s.1.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨l,seen,_⟩ := conflict_required small failed model
  exact List.not_mem_nil (empty ▸ seen)

def released (s : Plan) : Names := ((conflict s).map Prod.fst).dedup

def widen (s : Plan) : Plan := (s.1,s.2.1,s.2.2 ++ released s)

def advance (s : Plan) : Plan :=
  let r := trim s
  if BinaryCells.binary r then if TwoSAT.solve r then s else widen s else s

def budget (s : Plan) : Nat := s.1.distinctVars.length - s.2.2.length

def close (s : Plan) : Plan := advance^[budget s] s

def Shape (s : Plan) : Prop := s.2.2.Nodup ∧ s.2.2 ⊆ s.1.distinctVars

theorem prepared_shape (f : CNF Nat) (area : Names) : Shape (prepare f area) := by
  refine ⟨CNF.nodup_distinctVars _,?_⟩
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hb⟩)

private theorem released_subset (s : Plan) :
    ∀ v ∈ released s,v ∈ s.1.distinctVars ∧ v ∉ s.2.2 := by
  intro v hv
  obtain ⟨l,hit,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
  have facts := frontier_literal hit
  exact ⟨facts.1,facts.2.1⟩

theorem advance_same (s : Plan) : (advance s).1 = s.1 ∧ (advance s).2.1 = s.2.1 := by
  by_cases isBinary : BinaryCells.binary (trim s) = true <;> by_cases passed : TwoSAT.solve (trim s) = true <;>
    simp [advance,isBinary,passed,widen]

theorem advance_extensive (s : Plan) : s.2.2 ⊆ (advance s).2.2 := by
  intro x inOld
  by_cases isBinary : BinaryCells.binary (trim s) = true <;> by_cases passed : TwoSAT.solve (trim s) = true <;>
    simp [advance,isBinary,passed,widen,inOld]

theorem advance_shape {s : Plan} (before : Shape s) : Shape (advance s) := by
  by_cases isBinary : BinaryCells.binary (trim s) = true
  · by_cases passed : TwoSAT.solve (trim s) = true
    · simpa [advance,isBinary,passed] using before
    · rw [advance,ite_eq_left isBinary,ite_eq_right passed]
      refine ⟨List.nodup_append.mpr ⟨before.1,List.nodup_dedup _,?_⟩,?_⟩
      · exact fun x hx y hy eq => (released_subset s y hy).2 (eq ▸ hx)
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun old => before.2 old) (fun fresh => (released_subset s x fresh).1)
  · simpa [advance,isBinary] using before

theorem advance_strict {s : Plan} (changeState : advance s ≠ s) : s.2.2.length < (advance s).2.2.length := by
  by_cases isBinary : BinaryCells.binary (trim s) = true
  · by_cases passed : TwoSAT.solve (trim s) = true
    · exact (changeState (by simp [advance,isBinary,passed])).elim
    · have notEmpty : released s ≠ [] := by
        intro none
        exact changeState (by simp [advance,isBinary,passed,widen,none])
      have positive := List.length_pos_iff.mpr notEmpty
      rw [advance,ite_eq_left isBinary,ite_eq_right passed]
      change s.2.2.length < (s.2.2 ++ released s).length
      rw [List.length_append]
      omega
  · exact (changeState (by simp [advance,isBinary])).elim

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

def feasible (s : Plan) : Bool :=
  let r := trim s
  if BinaryCells.binary r then TwoSAT.solve r else false

theorem feasible_exact (s : Plan) :
    feasible s = true ↔ (∀ c ∈ trim s,c.length ≤ 2) ∧ (trim s).Satisfiable := by
  by_cases small : BinaryCells.binary (trim s) = true
  · simp only [feasible,small,ite_true,TwoSAT.solve_eq_true_iff]
  · simp [feasible,small,← BinaryCells.binary_iff]

def check (f : CNF Nat) (area : Names) : Bool := feasible (close (prepare f area))

theorem retains_check {f : CNF Nat} {s : Names} (before : Repair.check f s = true) : check f s = true := by
  have previous : feasible (prepare f s) = true := before
  obtain ⟨width,model⟩ := (feasible_exact _).mp previous
  have small := (BinaryCells.binary_iff _).mpr width
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨width,model⟩
  have stable : advance (prepare f s) = prepare f s := by simp [advance,small,yes]
  simpa [check,close,Function.iterate_fixed stable] using previous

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

def offer (q : Query) (seed : Nat) : List Names :=
  let s := pocket (q,seed)
  if check q.1 s then [s] else []

def atPort (q : Query) : List Names := q.1.distinctVars.flatMap (offer q)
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

def run (f : CNF Nat) : Option Bool := (RelaxationClosure.run (contract f)).orElse (fun _ => Repair.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ a => (RelaxationClosure.run_exact a).trans (contract_sat f))
    (fun _ a => Repair.run_exact a) hit

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict
