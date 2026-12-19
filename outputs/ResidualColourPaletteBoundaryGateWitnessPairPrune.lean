import ResidualColourPaletteBoundaryGateWitnessPairDemands

/-! Share a Horn theory of certified requirements. Successive deletions
preserve its consequences, and a failed deletion stays failed on subsets. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

abbrev Indexed := List Row
abbrev Query := (CNF Nat × Indexed) × Row

def off (p : Indexed × Nat) : Indexed := p.1.filter fun r => r.2 != p.2

def demands (rs : Indexed) : CNF Nat := rs.map fun r => [(r.2,true)]

def denial (q : Query) : CNF Nat :=
  (q.1.1 ++ demands (off (q.1.2,q.2.2))) ++ [[(q.2.2,false)]]

def droppable (q : Query) : Bool := !HornSAT.solve (denial q)

def trimOne (q : Query) : Indexed := if droppable q then off (q.1.2,q.2.2) else q.1.2

def trim (p : CNF Nat × Indexed) : Indexed :=
  p.2.foldl (fun keep r => trimOne ((p.1,keep),r)) p.2

theorem off_exact {p : Indexed × Nat} {r : Row} :
    r ∈ off p ↔ r ∈ p.1 ∧ r.2 ≠ p.2 := by
  simp [off]

theorem demands_eval (a : Nat → Bool) (rs : Indexed) :
    (demands rs).eval a = true ↔ ∀ r ∈ rs,a r.2 = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all r hr
    have yes := all [(r.2,true)] (List.mem_map_of_mem hr)
    obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain rfl := List.mem_singleton.mp hl
    exact val
  · intro all d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(r.2,true),List.mem_cons_self,all r hr⟩

private theorem denial_horn {q : Query} (rules : q.1.1.IsHorn) : (denial q).IsHorn := by
  intro d hd
  rcases List.mem_append.mp hd with left | right
  · rcases List.mem_append.mp left with original | added
    · exact rules d original
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp added
      exact le_rfl
  · obtain rfl := List.mem_singleton.mp right
    exact Nat.zero_le _

theorem droppable_exact {q : Query} (horn : q.1.1.IsHorn) :
    droppable q = true ↔ ∀ a : Nat → Bool,q.1.1.eval a = true →
      (demands (off (q.1.2,q.2.2))).eval a = true → a q.2.2 = true := by
  have solves : HornSAT.solve (denial q) = true ↔ (denial q).Satisfiable :=
    (HornSAT.solve_eq_true_iff _).trans (and_iff_right (denial_horn horn))
  rw [droppable,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ HornSAT.solve (denial q) = true) ↔ _
  rw [solves]
  constructor
  · intro no a valid left
    by_contra different
    apply no
    refine ⟨a,?_⟩
    simp [denial,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,valid,left,
      Bool.eq_false_iff.mpr different]
  · rintro yes ⟨a,model⟩
    have data : q.1.1.eval a = true ∧ (demands (off (q.1.2,q.2.2))).eval a = true ∧
        a q.2.2 = false := by
      simpa [denial,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_eq_true] using model
    exact Bool.false_ne_true (data.2.2.symm.trans (yes a data.1 data.2.1))

theorem droppable_mono {rules : CNF Nat} (horn : rules.IsHorn) {little big : Indexed} (sub : little ⊆ big)
    {v : Row} (hit : droppable ((rules,little),v) = true) : droppable ((rules,big),v) = true := by
  apply (droppable_exact horn).mpr
  intro a model requirements
  apply (droppable_exact horn).mp hit a model
  apply (demands_eval ..).mpr
  intro r hr
  obtain ⟨used,apart⟩ := off_exact.mp hr
  exact (demands_eval ..).mp requirements r (off_exact.mpr ⟨sub used,apart⟩)

theorem trimOne_sublist (q : Query) : (trimOne q).Sublist q.1.2 := by
  unfold trimOne
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem fold_trim_sublist (rules : CNF Nat) (scan keep : Indexed) :
    (scan.foldl (fun rs r => trimOne ((rules,rs),r)) keep).Sublist keep := by
  induction scan generalizing keep with
  | nil => exact List.Sublist.refl _
  | cons q qs ih => exact (ih (trimOne ((rules,keep),q))).trans (trimOne_sublist _)

theorem trim_sublist (p : CNF Nat × Indexed) : (trim p).Sublist p.2 :=
  fold_trim_sublist p.1 p.2 p.2

theorem trimOne_exact {q : Query} (horn : q.1.1.IsHorn) {a : Nat → Bool} (valid : q.1.1.eval a = true) :
    (demands (trimOne q)).eval a = true ↔ (demands q.1.2).eval a = true := by
  unfold trimOne
  split
  · rename_i hit
    constructor
    · intro still
      have known := (droppable_exact horn).mp hit a valid still
      apply (demands_eval ..).mpr
      intro r hr
      by_cases same : r.2 = q.2.2
      · simpa only [same] using known
      · exact (demands_eval ..).mp still r (off_exact.mpr ⟨hr,same⟩)
    · intro all
      exact (demands_eval ..).mpr (fun r hr => (demands_eval ..).mp all r (off_exact.mp hr).1)
  · rfl

theorem fold_trim_exact {rules : CNF Nat} (horn : rules.IsHorn) {a : Nat → Bool}
    (valid : rules.eval a = true) (scan keep : Indexed) :
    (demands (scan.foldl (fun rs r => trimOne ((rules,rs),r)) keep)).eval a = true ↔
      (demands keep).eval a = true := by
  induction scan generalizing keep with
  | nil => rfl
  | cons q qs ih => exact (ih (trimOne ((rules,keep),q))).trans (trimOne_exact horn valid)

theorem trim_exact {p : CNF Nat × Indexed} (horn : p.1.IsHorn) {a : Nat → Bool} (valid : p.1.eval a = true) :
    (demands (trim p)).eval a = true ↔ (demands p.2).eval a = true :=
  fold_trim_exact horn valid p.2 p.2

private theorem retained_after_scan {rules : CNF Nat} (horn : rules.IsHorn) (scan keep : Indexed) :
    ∀ r ∈ scan, r ∈ scan.foldl (fun rs q => trimOne ((rules,rs),q)) keep →
      droppable ((rules,scan.foldl (fun rs q => trimOne ((rules,rs),q)) keep),r) = false := by
  induction scan generalizing keep with
  | nil => simp
  | cons q qs ih =>
    intro r hr retained
    let after := trimOne ((rules,keep),q)
    let out := qs.foldl (fun rs t => trimOne ((rules,rs),t)) after
    change r ∈ out at retained
    rcases List.mem_cons.mp hr with same | later
    · subst r
      have inAfter := (fold_trim_sublist rules qs after).subset retained
      have no : droppable ((rules,keep),q) ≠ true := by
        intro hit
        have absent := off_exact.mp (show q ∈ off (keep,q.2) from by
          simpa [after,trimOne,hit] using inAfter)
        exact absent.2 rfl
      have sub : out ⊆ keep := fun _ h =>
        (trimOne_sublist _).subset ((fold_trim_sublist rules qs after).subset h)
      exact Bool.eq_false_iff.mpr (fun hit => no (droppable_mono horn sub hit))
    · exact ih after _ later retained

theorem trim_irredundant {p : CNF Nat × Indexed} (horn : p.1.IsHorn) {r : Row} (retained : r ∈ trim p) :
    droppable ((p.1,trim p),r) = false :=
  retained_after_scan horn p.2 p.2 r ((trim_sublist p).subset retained) retained

def implication (p : Nat × Nat × Nat) : Clause Nat := [(p.1,false),(p.2.1,false),(p.2.2,true)]

def emit (q : ((Oracle × Nat) × Indexed) × Row) : CNF Nat :=
  (q.1.2.filter fun v => PairTest.incompatible (q.1.1.1,q.2.1,v.1)).map fun v =>
    implication (q.2.2,v.2,q.1.1.2)

def rulesFor (q : (Oracle × Indexed) × Row) : CNF Nat :=
  let live := q.1.2.map fun u => (options ((q.1.1,q.2.1),u.1),u.2)
  live.flatMap fun u => emit (((q.1.1,q.2.2),live),u)

def rules (p : Oracle × Indexed) : CNF Nat :=
  p.2.flatMap fun w => rulesFor (p,w)

theorem rules_horn (p : Oracle × Indexed) : (rules p).IsHorn := by
  intro d hd
  obtain ⟨w,_,fromTarget⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,_,fromSource⟩ := List.mem_flatMap.mp fromTarget
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp fromSource
  exact le_rfl

theorem rule_mem {p : Oracle × Indexed} {u v w : Row}
    (hu : u ∈ p.2) (hv : v ∈ p.2) (hw : w ∈ p.2)
    (hit : entailsTwo (p.1,u.1,v.1,w.1) = true) : implication (u.2,v.2,w.2) ∈ rules p := by
  apply List.mem_flatMap.mpr
  refine ⟨w,hw,List.mem_flatMap.mpr ?_⟩
  refine ⟨(options ((p.1,w.1),u.1),u.2),List.mem_map_of_mem hu,List.mem_map.mpr ?_⟩
  exact ⟨(options ((p.1,w.1),v.1),v.2),List.mem_filter.mpr ⟨List.mem_map_of_mem hv,hit⟩,rfl⟩

def truth (rs : CNF Nat) (a : Nat → Bool) (i : Nat) : Bool := (rs[i]?).any (Clause.eval a)

theorem truth_exact {rs : CNF Nat} (a : Nat → Bool) {r : Row} (hr : r ∈ rs.zipIdx) :
    truth rs a r.2 = r.1.eval a := by
  simp [truth,List.mem_zipIdx_iff_getElem?.mp hr]

theorem rules_model {b rs : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true)
    (positive : ∀ d ∈ rs,d.eval (fun _ => false) = false) {a : Nat → Bool} (model : b.eval a = true) :
    (rules (build b,rs.zipIdx)).eval (truth rs a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  obtain ⟨w,hw,fromTarget⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,hu,fromSource⟩ := List.mem_flatMap.mp fromTarget
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp fromSource
  obtain ⟨oldU,originU,rfl⟩ := List.mem_map.mp hu
  obtain ⟨oldV,originV,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
  have wOff : BinaryClauseMinimum.Falsifiable b w.1 :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,zero,
      positive w.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hw))⟩
  by_cases left : oldU.1.eval a = true
  · by_cases right : oldV.1.eval a = true
    · have rule : entailsTwo (build b,oldU.1,oldV.1,w.1) = true := (List.mem_filter.mp hv).2
      have target := (entailsTwo_exact thin _ _ _ wOff).mp rule a
        (by simp [CNF.eval_append,CNF.eval_cons,model,left,right])
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(w.2,true),by simp [implication],(truth_exact a hw).trans target⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(oldV.2,false),by simp [implication],
        (truth_exact a originV).trans (Bool.eq_false_iff.mpr right)⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(oldU.2,false),List.mem_cons_self,
      (truth_exact a originU).trans (Bool.eq_false_iff.mpr left)⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands
