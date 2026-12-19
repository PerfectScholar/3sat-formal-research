import ResidualRetainedPolarityHornClosure

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 5200
set_option maxHeartbeats 1000000
attribute [local irreducible] HornSAT.solve HornSAT.assignment run runPair

theorem positives_individually_live {f : CNF Nat} {r : Clause Nat} (inSource : r ∈ f)
    {v : Nat} (positive : (v,true) ∈ strip (deniedFix f) r) :
    ∃ a : Nat → Bool, (frame f).eval a = true ∧ a v = true := by
  have left := List.mem_filter.mp (List.mem_dedup.mp positive)
  have name : v ∈ f.vars := CNF.mem_vars.mpr ⟨r,inSource,true,left.1⟩
  have absent : v ∉ deniedFix f := by
    simpa [keepLit] using left.2
  by_contra no
  have impossibleNow := (impossible_exact (core_horn f (deniedFix f)) v).mpr
    (fun a model => Bool.eq_false_of_not_eq_true (fun yes => no ⟨a,model,yes⟩))
  apply absent
  rw [← deniedFix_fixed f]
  exact List.mem_filter.mpr ⟨name,Bool.or_eq_true_iff.mpr (.inr impossibleNow)⟩

private theorem leastCore_model {f : CNF Nat} (live : HornSAT.solve (frame f) = true) :
    (frame f).eval (completion f) = true :=
  HornSAT.eval_assignment_of_satisfiable (core_horn f (deniedFix f)) ((HornSAT.solve_eq_true_iff _).mp live).2

theorem run_true_iff (f : CNF Nat) : run f = some true ↔ f.eval (completion f) = true := by
  unfold run
  change (if !HornSAT.solve (frame f) then some false
    else if f.eval (completion f) then some true else none) = some true ↔ _
  cases live : HornSAT.solve (frame f) with
  | false =>
    have no : f.eval (completion f) ≠ true := by
      intro fit
      have yes := (HornSAT.solve_eq_true_iff _).mpr
        ⟨core_horn f (deniedFix f),completion f,core_of_model (deniedAfter_safe f (f.numVars + 1)) fit⟩
      exact Bool.false_ne_true (live.symm.trans yes)
    simp [no]
  | true => cases fit : f.eval (completion f) <;> simp_all

theorem stuck_row {f : CNF Nat} (unknown : run f = none) :
    ∃ r ∈ f, r.eval (completion f) = false ∧
      ∃ u v : Nat, u ≠ v ∧ (u,true) ∈ strip (deniedFix f) r ∧ (v,true) ∈ strip (deniedFix f) r ∧
        (∃ a : Nat → Bool, (frame f).eval a = true ∧ a u = true) ∧
        (∃ a : Nat → Bool, (frame f).eval a = true ∧ a v = true) := by
  have live : HornSAT.solve (frame f) = true := Bool.eq_true_of_not_eq_false (by
    intro dead
    have h := unknown
    unfold run at h
    simp [dead] at h)
  have fitting : f.eval (completion f) = false := Bool.eq_false_of_not_eq_true (by
    intro yes
    have found := (run_true_iff f).mpr yes
    rw [unknown] at found
    contradiction)
  obtain ⟨r,hr,off⟩ : ∃ r ∈ f, r.eval (completion f) = false := by
    by_contra! all
    have on := (CNF.eval_eq_true_iff ..).mpr (fun t ht => Bool.eq_true_of_not_eq_false (all t ht))
    exact Bool.false_ne_true (fitting.symm.trans on)
  let row := strip (deniedFix f) r
  have coreModel := leastCore_model live
  have splitCore : ((units (deniedFix f)).eval (completion f) &&
      CNF.eval (completion f) ((f.map (strip (deniedFix f))).filter isHornRow)) = true := by
    simpa only [frame,core,CNF.eval_append] using coreModel
  have both := Bool.and_eq_true_iff.mp splitCore
  have strippedOff : row.eval (completion f) = false :=
    (strip_exact ((units_exact ..).mp both.1) r).trans off
  have multi : ¬ row.IsHorn := by
    intro single
    have yes : row ∈ (f.map (strip (deniedFix f))).filter isHornRow :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hr,(isHornRow_exact row).mpr single⟩
    exact Bool.false_ne_true (strippedOff.symm.trans ((CNF.eval_eq_true_iff ..).mp both.2 row yes))
  let positives := row.filter Prod.snd
  have nodup : positives.Nodup := (List.nodup_dedup _).filter _
  have many : 1 < positives.length := Nat.lt_of_not_ge multi
  cases h : positives with
  | nil => simp [h] at many
  | cons l tail =>
    cases ht : tail with
    | nil => simp [h,ht] at many
    | cons k rest =>
      have full : positives = l :: k :: rest := h.trans (congrArg (l :: ·) ht)
      have hl : l ∈ positives := full.symm ▸ List.mem_cons_self
      have hk : k ∈ positives := full.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have diff : l ≠ k := by
        intro same
        rw [full] at nodup
        exact (List.nodup_cons.mp nodup).1 (by simp [same])
      obtain ⟨hls,lsign⟩ := List.mem_filter.mp hl
      obtain ⟨hks,ksign⟩ := List.mem_filter.mp hk
      have first : (l.1,true) ∈ row := by simpa only [← lsign,Prod.eta] using hls
      have other : (k.1,true) ∈ row := by simpa only [← ksign,Prod.eta] using hks
      have different : l.1 ≠ k.1 := by
        intro eq
        exact diff (Prod.ext eq (lsign.trans ksign.symm))
      exact ⟨r,hr,off,l.1,k.1,different,first,other,positives_individually_live hr first,
        positives_individually_live hr other⟩

theorem run_defined_of_restHorn {f : CNF Nat} (all : ∀ r ∈ f, (strip (deniedFix f) r).IsHorn) :
    (run f).isSome = true := by
  cases h : run f with
  | some b => rfl
  | none =>
    obtain ⟨r,hr,_,u,v,apart,uIn,vIn,_,_⟩ := stuck_row h
    exact (apart (congrArg Prod.fst ((all r hr).positive_unique uIn vIn rfl rfl))).elim

abbrev Job := Word × CNF Nat

def mask (old : Word) (v : Nat) : Bool := !old.contains v

def oriented (job : Job) : CNF Nat := PolarityChange.formula (mask job.1) job.2

def restored (job : Job) : Nat → Bool := PolarityChange.assignment (mask job.1) (completion (oriented job))

def solve (job : Job) : Option Bool := run (oriented job)

theorem solve_exact {job : Job} {b : Bool} (hit : solve job = some b) : b = true ↔ job.2.Satisfiable :=
  (run_exact hit).trans (PolarityChange.formula_sat ..)

theorem solve_witness {job : Job} (yes : solve job = some true) : job.2.eval (restored job) = true :=
  (PolarityChange.formula_eval ..).symm.trans ((run_true_iff _).mp yes)

theorem keep_iff_same (old : Word) (a : Nat → Bool) (v : Nat) :
    PolarityChange.assignment (mask old) a v = true ↔ a v = old.contains v := by
  change (if !old.contains v then !a v else a v) = true ↔ a v = old.contains v
  cases old.contains v <;> cases a v <;> decide

theorem restored_greatest_flips {job : Job} {a : Nat → Bool} (model : job.2.eval a = true)
    (v : Nat) (changed : a v ≠ job.1.contains v) : restored job v ≠ job.1.contains v := by
  have input : (oriented job).eval (PolarityChange.assignment (mask job.1) a) = true := by
    rw [oriented,PolarityChange.formula_eval,PolarityChange.assignment_inverse]
    exact model
  have oldBit : PolarityChange.assignment (mask job.1) a v = false :=
    Bool.eq_false_of_not_eq_true (fun yes => changed ((keep_iff_same ..).mp yes))
  have final := completion_greatest_flips input v oldBit
  intro equal
  have yes := (keep_iff_same job.1 (restored job) v).mpr equal
  rw [restored,PolarityChange.assignment_inverse,final] at yes
  contradiction

def runOrPair (f : CNF Nat) : Option Bool :=
  (solve (initial f [],f)).orElse (fun _ => runPair f)

theorem runOrPair_exact {f : CNF Nat} {b : Bool} (hit : runOrPair f = some b) : b = true ↔ f.Satisfiable := by
  cases closure : solve (initial f [],f) with
  | none => exact runPair_exact (by simpa [runOrPair,closure] using hit)
  | some c =>
    have eq : c = b := by simpa [runOrPair,closure] using hit
    exact solve_exact (closure.trans (congrArg some eq))

theorem runOrPair_extends {f : CNF Nat} {b : Bool} (old : runPair f = some b) : runOrPair f = some b := by
  cases closure : solve (initial f [],f) with
  | none => simpa [runOrPair,closure] using old
  | some c =>
    have equal : c = b := Bool.eq_iff_iff.mpr ((solve_exact closure).trans (runPair_exact old).symm)
    simp [runOrPair,closure,equal]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn
