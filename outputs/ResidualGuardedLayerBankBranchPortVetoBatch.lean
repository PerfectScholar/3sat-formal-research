import ResidualGuardedLayerBankBranchPortVetoPair
import ResidualGuardedLayerBankBranchPortTernaryBridge
import ResidualBinarySaturationNative

/-! Freeze one binary frame while discovering all exact pair replacements.
Accepted pairs may overlap: emit all of their consequences and remove their sources once. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)

set_option maxHeartbeats 1700000

abbrev State := LocalBinary.State

def pairs (w : CNF Nat) : List Pair := w.flatMap (fun r => w.map (fun s => (r,s)))
def reports (p : Oracle × CNF Nat) : List Rule := ((pairs p.2).map (inspect p.1)).filter ripe
def covered (rs : List Rule) (r : Clause Nat) : Bool := rs.any (fun v => v.1.1 == r || v.1.2 == r)
def rows (r : Rule) : CNF Nat := r.2.1 ++ r.2.2

def replace (p : State × List Rule) : State :=
  (p.1.1 ++ p.2.flatMap rows,p.1.2.filter (fun r => !covered p.2 r))

def batch (s : State) : State := replace (s,reports (build s.1,s.2))

def finish (s : State) : Option Bool :=
  if TwoSAT.solve s.1 then (if s.2.isEmpty then some true else none) else some false

def run (f : CNF Nat) : Option Bool := finish (batch (LocalBinary.start f))
def combine (p : CNF Nat × List Table) : Option Bool := run (p.1 ++ vetoRows p.2)

theorem mem_pairs {w : CNF Nat} {p : Pair} : p ∈ pairs w ↔ p.1 ∈ w ∧ p.2 ∈ w := by
  rcases p with ⟨r,s⟩
  simp [pairs,List.mem_flatMap]

theorem mem_reports {o : Oracle} {w : CNF Nat} {r : Rule} :
    r ∈ reports (o,w) ↔ ∃ p,p.1 ∈ w ∧ p.2 ∈ w ∧ inspect o p = r ∧ ripe r = true := by
  simp [reports,List.mem_filter,List.mem_map,mem_pairs]; aesop

theorem covered_exact {rs : List Rule} {r : Clause Nat} :
    covered rs r = true ↔ ∃ v ∈ rs,v.1.1 = r ∨ v.1.2 = r := by
  simp [covered,List.any_eq_true,Bool.or_eq_true,beq_iff_eq]

theorem batch_binary {s : State} (width : Binary s.1) : Binary (batch s).1 := by
  intro r used
  rcases List.mem_append.mp used with core | learned
  · exact width r core
  · obtain ⟨rule,inRules,atRow⟩ := List.mem_flatMap.mp learned
    obtain ⟨p,_,_,eq,_⟩ := mem_reports.mp inRules
    subst rule
    exact (List.mem_append.mp atRow).elim
      (fun hit => ((kept_exact width p p.1 r).mp hit).1)
      (fun hit => ((kept_exact width p p.2 r).mp hit).1)

theorem batch_eval {s : State} (width : Binary s.1) (a : Assignment) :
    (LocalBinary.output (batch s)).eval a = (LocalBinary.output s).eval a := by
  let rs := reports (build s.1,s.2)
  let next := replace (s,rs)
  change (next.1 ++ next.2).eval a = (s.1 ++ s.2).eval a
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro all
    have after := (CNF.eval_eq_true_iff ..).mp all
    have base : s.1.eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r used =>
      after r (List.mem_append_left _ (List.mem_append_left _ used)))
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with fromBase | fromWide
    · exact (CNF.eval_eq_true_iff ..).mp base r fromBase
    · by_cases removed : covered rs r = true
      · obtain ⟨rule,used,which⟩ := covered_exact.mp removed
        obtain ⟨p,_,_,eq,ready⟩ := mem_reports.mp used
        subst rule
        have localRows : (rows (inspect (build s.1) p)).eval a = true :=
          (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
            after c (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,used,hc⟩))))
        obtain ⟨left,right⟩ : (kept (build s.1,p) p.1).eval a = true ∧ (kept (build s.1,p) p.2).eval a = true := by
          simpa only [rows,inspect,CNF.eval_append,Bool.and_eq_true] using localRows
        have both := (inspect_sound width p ready a).mpr ⟨base,left,right⟩
        exact which.elim (fun h => h ▸ both.2.1) (fun h => h ▸ both.2.2)
      · exact after r (List.mem_append_right _ (List.mem_filter.mpr ⟨fromWide,by simp [removed]⟩))
  · intro all
    have before := (CNF.eval_eq_true_iff ..).mp all
    have base : s.1.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r used => before r (List.mem_append_left _ used))
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with frameNext | pending
    · rcases List.mem_append.mp frameNext with frame | emitted
      · exact before r (List.mem_append_left _ frame)
      · obtain ⟨rule,inRules,atRow⟩ := List.mem_flatMap.mp emitted
        obtain ⟨p,seenR,seenS,eq,ready⟩ := mem_reports.mp inRules
        subst rule
        have fitR := before p.1 (List.mem_append_right _ seenR)
        have fitS := before p.2 (List.mem_append_right _ seenS)
        have both := (inspect_sound width p ready a).mp ⟨base,fitR,fitS⟩
        exact (List.mem_append.mp atRow).elim
          (fun h => (CNF.eval_eq_true_iff ..).mp both.2.1 r h)
          (fun h => (CNF.eval_eq_true_iff ..).mp both.2.2 r h)
    · exact before r (List.mem_append_right _ (List.mem_filter.mp pending).1)

theorem batch_sat {s : State} (width : Binary s.1) :
    (LocalBinary.output (batch s)).Satisfiable ↔ (LocalBinary.output s).Satisfiable :=
  exists_congr (fun a => by rw [batch_eval width a])

attribute [local irreducible] TwoSAT.solve in
theorem finish_exact {s : State} (width : Binary s.1) {b : Bool} (found : finish s = some b) :
    b = true ↔ (LocalBinary.output s).Satisfiable := by
  unfold finish at found
  split at found
  · rename_i yes
    split at found
    · rename_i empty
      obtain rfl := Option.some.inj found
      have sat := ((TwoSAT.solve_eq_true_iff _).mp yes).2
      simpa [LocalBinary.output,List.isEmpty_iff.mp empty] using sat
    · cases found
  · rename_i no
    obtain rfl := Option.some.inj found
    refine ⟨fun bad => (Bool.false_ne_true bad).elim,fun ⟨a,w⟩ => ?_⟩
    have core : s.1.eval a = true := (Bool.and_eq_true_iff.mp (show (s.1.eval a && s.2.eval a) = true from
      (CNF.eval_append ..).symm.trans w)).1
    exact (no ((TwoSAT.solve_eq_true_iff _).mpr ⟨width,a,core⟩)).elim

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable := by
  have width := LocalBinary.start_binary f
  exact (finish_exact (batch_binary width) found).trans ((batch_sat width).trans
    (exists_congr (fun a => by rw [LocalBinary.start_eval])))

theorem combine_exact {p : CNF Nat × List Table} {b : Bool} (found : combine p = some b) :
    b = true ↔ (p.1 ++ vetoRows p.2).Satisfiable := run_exact found

theorem pairs_count (w : CNF Nat) : (pairs w).length = w.length ^ 2 := by
  have count (xs : CNF Nat) :
      (xs.flatMap (fun r => w.map (fun s => (r,s)))).length = xs.length * w.length := by
    induction xs with
    | nil => simp
    | cons r rest ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simpa only [pairs,pow_two] using count w

def probeBudget (w : CNF Nat) : Nat :=
  ((pairs w).map (fun p => ((short p.1).length + (short p.2).length) * (p.1.length * p.2.length))).sum

theorem probe_budget {w : CNF Nat} (width : ∀ r ∈ w,r.length ≤ 3) : probeBudget w ≤ 234 * w.length ^ 2 := by
  have rowsBound {r : Clause Nat} (few : r.length ≤ 3) : (short r).length ≤ 13 := by
    have powBound : r.length ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left few 2
    unfold short
    rw [JointPhaseHull.candidates_length]
    omega
  have each {p : Pair} (inPairs : p ∈ pairs w) :
      ((short p.1).length + (short p.2).length) * (p.1.length * p.2.length) ≤ 234 := by
    obtain ⟨r,s⟩ := mem_pairs.mp inPairs
    exact Nat.mul_le_mul (Nat.add_le_add (rowsBound (width _ r)) (rowsBound (width _ s)))
      (Nat.mul_le_mul (width _ r) (width _ s))
  have total (ps : List Pair) (sub : ps ⊆ pairs w) :
      (ps.map (fun p => ((short p.1).length + (short p.2).length) * (p.1.length * p.2.length))).sum ≤ 234 * ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have bound := Nat.add_le_add (each (sub List.mem_cons_self)) (ih (fun _ used => sub (List.mem_cons_of_mem _ used)))
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm] using bound
  simpa only [probeBudget,pairs_count] using total (pairs w) (fun _ h => h)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
