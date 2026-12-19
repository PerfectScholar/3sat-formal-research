import ResidualMonotoneSelectorBasis
import ResidualTwoPinChoiceSelectorSolve

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open SelectorModes (pairOn short short_eval short_width solveTasks solveTasks_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 3000000

abbrev Instance := Terms × List Gated
abbrev Query := Instance × Pins

def frame (terms : Terms) : CNF Nat := unitRows ((names terms).map fun n => (n,true))

def valid (inst : Instance) : Bool :=
  clean (frame inst.1) inst.2 &&
    ((inst.2.all fun g => pairOn (names inst.1) g.1) &&
      separated (names inst.1) (SelectorModes.sources inst.2).vars)

def inputModels (q : Query) (a : Assignment) : Prop :=
  enabled q.1.1 a ∧ (unitRows q.2).eval a = true ∧
    ∀ g ∈ q.1.2,(fullRows g).eval a = true

def otherPins (terms : Terms) (pins : Pins) : Pins :=
  pins.filter fun p => !(names terms).contains p.1

def residual (pins : Pins) (k : Keys) (g : Gated) : CNF Nat :=
  short (k.contains g.1) g.2 (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g))

def materialize (q : Query) (k : Keys) : CNF Nat :=
  unitRows (otherPins q.1.1 q.2) ++ q.1.2.flatMap (residual q.2 k)

def jobs (q : Query) : List (CNF Nat) :=
  ((basis q.1.1 q.1.2 q.2).map (materialize q)).dedup

private theorem emit_monotone :
    ∀ (high low first last : Bool) (h t : Option Bool),
      (low = true → high = true) → residualBit high first last h t = true →
        residualBit low first last h t = true := by decide +kernel

private theorem eval_materialize (q : Query) (k : Keys) (a : Assignment) :
    (materialize q k).eval a = true ↔
      (unitRows (otherPins q.1.1 q.2)).eval a = true ∧ ∀ g ∈ q.1.2,(residual q.2 k g).eval a = true := by
  rw [materialize,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all g used r hr => all _ (List.mem_flatMap.mpr ⟨g,used,hr⟩),
    fun all r hr => let ⟨g,used,hr⟩ := List.mem_flatMap.mp hr; all g used r hr⟩

theorem materialize_weaker (q : Query) {small large : Keys} (incl : small ⊆ large)
    {a : Assignment} (fits : (materialize q large).eval a = true) :
    (materialize q small).eval a = true := by
  obtain ⟨pins,each⟩ := (eval_materialize ..).mp fits
  refine (eval_materialize ..).mpr ⟨pins,fun g used => ?_⟩
  have old := each g used
  rw [residual,short_eval] at old ⊢
  exact emit_monotone _ _ _ _ _ _ (fun on => List.contains_iff_mem.mpr (incl (List.contains_iff_mem.mp on))) old

private theorem emitted_signature (q : Query) (live : List Nat) {g : Gated}
    (used : g ∈ q.1.2) (a : Assignment) :
    (residual q.2 (signature (keys q.1.2 q.2) live) g).eval a =
      residualBit (pairOn live g.1) (g.2.2.1.eval a) ((suffix g.2).eval a)
        (lookup q.2 (hiddenHead g)) (lookup q.2 (hiddenTail g)) := by
  rw [residual,short_eval]
  by_cases changeGate : sensitive q.2 g = true
  · rw [selected_of_sensitive used changeGate live]
  · exact insensitive_eliminates (Bool.eq_false_iff.mpr changeGate) _ _ _ _

theorem project_model {q : Query} {a : Assignment} (fits : inputModels q a) :
    ∃ k ∈ basis q.1.1 q.1.2 q.2,(materialize q k).eval a = true := by
  obtain ⟨activation,pins,each⟩ := fits
  obtain ⟨live,chosen,lower⟩ := candidates_complete activation pins
  let k := signature (keys q.1.2 q.2) live
  have seen : k ∈ observed q.1.1 q.1.2 q.2 :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨live,chosen,rfl⟩)
  have model : (materialize q k).eval a = true := by
    apply (eval_materialize ..).mpr
    refine ⟨(unitRows_exact _ _).mpr (fun l used =>
      (unitRows_exact _ _).mp pins _ (List.mem_filter.mp used).1),fun g used => ?_⟩
    have old := emit_from_chain g q.2 pins (each g used)
    rw [emit_eval] at old
    change (residual q.2 (signature (keys q.1.2 q.2) live) g).eval a = true
    rw [emitted_signature q live used a]
    have less : pairOn live g.1 = true → active g.1 a = true := by
      intro on
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp on
      exact Bool.and_eq_true_iff.mpr
        ⟨lower _ (List.contains_iff_mem.mp l),lower _ (List.contains_iff_mem.mp r)⟩
    exact emit_monotone _ _ _ _ _ _ less old
  obtain ⟨best,kept,below⟩ := minimal_covers (fun _ used => observed_nodup used) seen
  exact ⟨best,kept,materialize_weaker q below model⟩

private theorem patched_pins {q : Query} {live : List Nat} {a : Assignment}
    (agrees : obeys q.1.1 q.2 live = true) (fit : (unitRows (otherPins q.1.1 q.2)).eval a = true) :
    (unitRows q.2).eval (patch q.1.1 live a) = true := by
  apply (unitRows_exact _ _).mpr
  intro l used
  by_cases selector : l.1 ∈ names q.1.1
  · simpa only [patch,List.contains_iff_mem.mpr selector,ite_true] using
      (obeys_exact ..).mp agrees l used selector
  · have no : (names q.1.1).contains l.1 = false := Bool.eq_false_iff.mpr
      (fun yes => selector (List.contains_iff_mem.mp yes))
    have inOther : l ∈ otherPins q.1.1 q.2 := List.mem_filter.mpr ⟨used,by simp [selector]⟩
    simpa only [patch,no,Bool.false_eq_true,ite_false] using (unitRows_exact _ _).mp fit _ inOther

private theorem kept_source {q : Query}
    (disjoint : ∀ n ∈ names q.1.1,n ∉ (SelectorModes.sources q.1.2).vars)
    {g : Gated} (used : g ∈ q.1.2) (live : List Nat) (a : Assignment) (l : Literal Nat)
    (member : l ∈ clause g.2) : patch q.1.1 live a l.1 = a l.1 := by
  have occurs : l.1 ∈ (SelectorModes.sources q.1.2).vars := CNF.mem_vars.mpr
    ⟨clause g.2,List.mem_map.mpr ⟨g,used,rfl⟩,l.2,member⟩
  have off : (names q.1.1).contains l.1 = false := Bool.eq_false_iff.mpr (fun yes =>
    disjoint l.1 (List.contains_iff_mem.mp yes) occurs)
  simp only [patch,off,Bool.false_eq_true,ite_false]

theorem restore_model {q : Query} (ready : valid q.1 = true) {k : Keys}
    (chosen : k ∈ basis q.1.1 q.1.2 q.2) {a : Assignment}
    (fits : (materialize q k).eval a = true) : ∃ b : Assignment,inputModels q b := by
  obtain ⟨cleanFrame,checked⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨covered,noSources⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨live,allowed,rfl⟩ := observed_shape (List.mem_filter.mp chosen).1
  obtain ⟨enabledLive,pinsLive⟩ := candidates_sound allowed a
  obtain ⟨fixed,each⟩ := (eval_materialize ..).mp fits
  let patched := patch q.1.1 live a
  let witness := restore q.1.2 q.2 patched
  have keptPins : (unitRows q.2).eval patched = true := patched_pins pinsLive fixed
  have keptSelectors (n : Nat) (used : n ∈ names q.1.1) : witness n = patched n := by
    apply restore_keeps_visible cleanFrame
    have pin : (n,true) ∈ (names q.1.1).map (fun v => (v,true)) := List.mem_map.mpr ⟨n,used,rfl⟩
    have row : [(n,true)] ∈ frame q.1.1 := List.mem_map.mpr ⟨(n,true),pin,rfl⟩
    exact CNF.mem_vars.mpr ⟨[(n,true)],List.mem_append_left _ row,true,List.mem_cons_self⟩
  refine ⟨witness,?_,restore_keeps_pins _ keptPins,fun g used => ?_⟩
  · obtain ⟨term,here,truth⟩ := enabledLive
    exact ⟨term,here,fun n present => (keptSelectors n (List.mem_flatten.mpr ⟨term,here,present⟩)).trans
      (truth n present)⟩
  · apply restores_gadget cleanFrame _ used
    rw [projectedRows,emit_eval]
    have on := List.all_eq_true.mp covered g used
    have ⟨l,r⟩ := Bool.and_eq_true_iff.mp on
    have gate : active g.1 patched = pairOn live g.1 := by
      simp only [active,patched,patch,pairOn,l,r,ite_true]
    have source := kept_source ((separated_exact ..).mp noSources) used live a
    have first : g.2.2.1.eval patched = g.2.2.1.eval a := by
      simp only [patched,Literal.eval,source _ List.mem_cons_self]
    have last : (suffix g.2).eval patched = (suffix g.2).eval a :=
      Clause.eval_congr (fun l here => source l (List.mem_cons_of_mem _ here))
    rw [gate,first,last]
    exact (emitted_signature q live used a) ▸ each g used

theorem jobs_exact {q : Query} (ready : valid q.1 = true) :
    (∃ a : Assignment,inputModels q a) ↔ ∃ f ∈ jobs q,f.Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨k,used,fit⟩ := project_model good
    exact ⟨_,List.mem_dedup.mpr (List.mem_map.mpr ⟨k,used,rfl⟩),a,fit⟩
  · rintro ⟨f,used,a,fit⟩
    obtain ⟨k,inBasis,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact restore_model ready inBasis fit

theorem jobs_width (q : Query) : ∀ f ∈ jobs q,∀ r ∈ f,r.length ≤ 3 := by
  intro f used r seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  rcases List.mem_append.mp seen with before | after
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp before
    change 1 ≤ 3
    decide
  · obtain ⟨g,_,fromG⟩ := List.mem_flatMap.mp after
    exact short_width _ _ _ _ r fromG

theorem jobs_count (q : Query) : (jobs q).length ≤ q.1.1.length := by
  apply (List.dedup_sublist _).length_le.trans
  simpa only [List.length_map] using basis_count q.1.1 q.1.2 q.2

def run (q : Query) : Option Bool := if valid q.1 then solveTasks (jobs q) else none

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ ∃ a : Assignment,inputModels q a := by
  unfold run at hit
  split at hit
  · rename_i checked
    exact (solveTasks_exact hit).trans (jobs_exact checked).symm
  · contradiction

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
