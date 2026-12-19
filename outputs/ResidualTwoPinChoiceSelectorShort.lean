import ResidualTwoPinChoiceSelectorModes

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

def sources (gs : List Gated) : CNF Nat := gs.map fun g => clause g.2

def sidesIn (s : Selectors) (p : Pair) : Bool :=
  (names s).contains p.1 && (names s).contains p.2

def separates (s : Selectors) (gs : List Gated) : Bool :=
  (gs.all fun g => sidesIn s g.1) && separated (names s) (sources gs).vars

theorem separates_exact (s : Selectors) (gs : List Gated) :
    separates s gs = true ↔
      (∀ g ∈ gs,g.1.1 ∈ names s ∧ g.1.2 ∈ names s) ∧
      ∀ n ∈ names s,n ∉ (sources gs).vars := by
  simp only [separates,sidesIn,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,separated_exact]

def short (on : Bool) (k : Packet) (h t : Option Bool) : CNF Nat :=
  if h == some false then
    if on then [[]] else if t == some true then [suffix k] else []
  else if t == some true then [suffix k]
  else if on || h == some true then
    if t == some false then [[k.2.1]] else [clause k]
  else []

def shortRows (live : List Nat) (pins : Pins) (g : Gated) : CNF Nat :=
  short (pairOn live g.1) g.2 (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g))

def otherPins (s : Selectors) (pins : Pins) : Pins :=
  pins.filter fun l => !(names s).contains l.1

def fuse (s : Selectors) (gs : List Gated) (pins : Pins) (live : List Nat) : CNF Nat :=
  unitRows (otherPins s pins) ++ gs.flatMap (shortRows live pins)

def tasks (s : Selectors) (gs : List Gated) (pins : Pins) : List (CNF Nat) :=
  ((choices s pins).map (fuse s gs pins)).dedup

theorem short_width (on : Bool) (k : Packet) (h t : Option Bool) :
    ∀ r ∈ short on k h t,r.length ≤ 3 := by
  cases on <;> rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    simp [short,suffix,clause]

theorem short_eval (on : Bool) (k : Packet) (h t : Option Bool) (a : Assignment) :
    (short on k h t).eval a = residualBit on (k.2.1.eval a) ((suffix k).eval a) h t := by
  cases on <;> rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    simp [short,residualBit,clause,suffix,CNF.eval_cons,Clause.eval_cons]

private theorem weakening :
    ∀ (prior next first last : Bool) (h t : Option Bool),
      (next = true → prior = true) → residualBit prior first last h t = true →
        residualBit next first last h t = true := by decide +kernel

private theorem fuse_eval (s : Selectors) (gs : List Gated) (pins : Pins) (live : List Nat)
    (a : Assignment) :
    (fuse s gs pins live).eval a = true ↔
      (unitRows (otherPins s pins)).eval a = true ∧ ∀ g ∈ gs,(shortRows live pins g).eval a = true := by
  rw [fuse,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all g used r hr => all _ (List.mem_flatMap.mpr ⟨g,used,hr⟩),
    fun all r hr => let ⟨g,used,hr⟩ := List.mem_flatMap.mp hr; all g used r hr⟩

private theorem contracted_eval (s : Selectors) (gs : List Gated) (pins : Pins) (a : Assignment) :
    (contract (switchesOf s) gs pins).eval a = true ↔
      ((switchesOf s).eval a = true ∧ (unitRows pins).eval a = true) ∧
        ∀ g ∈ gs,(projectedRows pins g).eval a = true := by
  rw [contract,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all g used r hr => all _ (List.mem_flatMap.mpr ⟨g,used,hr⟩),
    fun all r hr => let ⟨g,used,hr⟩ := List.mem_flatMap.mp hr; all g used r hr⟩

private theorem patch_bits {s : Selectors} {gs : List Gated} (valid : separates s gs = true)
    {g : Gated} (used : g ∈ gs) (live : List Nat) (a : Assignment) :
    active g.1 (patched s live a) = pairOn live g.1 ∧
      g.2.2.1.eval (patched s live a) = g.2.2.1.eval a ∧
      (suffix g.2).eval (patched s live a) = (suffix g.2).eval a := by
  obtain ⟨sides,disjoint⟩ := (separates_exact ..).mp valid
  obtain ⟨left,right⟩ := sides g used
  have kept (l : Literal Nat) (inRow : l ∈ clause g.2) : patched s live a l.1 = a l.1 := by
    have occurs : l.1 ∈ (sources gs).vars := CNF.mem_vars.mpr
      ⟨clause g.2,List.mem_map.mpr ⟨g,used,rfl⟩,l.2,inRow⟩
    have apart : l.1 ∉ names s := fun bad => disjoint l.1 bad occurs
    simp only [patched,show (names s).contains l.1 = false from
      Bool.eq_false_iff.mpr (fun yes => apart (List.contains_iff_mem.mp yes)),Bool.false_eq_true,ite_false]
  refine ⟨?_,?_,?_⟩
  · simp only [active,pairOn,patched,List.contains_iff_mem.mpr left,List.contains_iff_mem.mpr right,ite_true]
  · unfold Literal.eval
    rw [kept _ List.mem_cons_self]
  · apply Clause.eval_congr
    intro l inSuffix
    exact kept l (List.mem_cons_of_mem _ inSuffix)

private theorem otherPins_keep {s : Selectors} {pins : Pins} {a : Assignment}
    (fit : (unitRows pins).eval a = true) : (unitRows (otherPins s pins)).eval a = true := by
  apply (unitRows_exact _ _).mpr
  intro l inOther
  exact (unitRows_exact _ _).mp fit _ (List.mem_filter.mp inOther).1

private theorem pins_patch {s : Selectors} {pins : Pins} {live : List Nat} {a : Assignment}
    (chosen : obeys s pins live = true) (fit : (unitRows (otherPins s pins)).eval a = true) :
    (unitRows pins).eval (patched s live a) = true := by
  apply (unitRows_exact _ _).mpr
  intro l used
  by_cases selector : l.1 ∈ names s
  · simpa only [patched,List.contains_iff_mem.mpr selector,ite_true] using
      (obeys_exact ..).mp chosen l used selector
  · have no : (names s).contains l.1 = false := Bool.eq_false_iff.mpr
      (fun yes => selector (List.contains_iff_mem.mp yes))
    have inOther : l ∈ otherPins s pins := List.mem_filter.mpr ⟨used,by simp [selector]⟩
    simpa only [patched,no,Bool.false_eq_true,ite_false] using (unitRows_exact _ _).mp fit _ inOther

theorem fuse_exact {s : Selectors} {gs : List Gated} (valid : separates s gs = true) (pins : Pins) :
    (contract (switchesOf s) gs pins).Satisfiable ↔
      ∃ live ∈ choices s pins,(fuse s gs pins live).Satisfiable := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨⟨switches,fixed⟩,each⟩ := (contracted_eval s gs pins a).mp fit
    obtain ⟨live,chosen,lower⟩ := choices_complete switches fixed
    refine ⟨live,chosen,a,(fuse_eval ..).mpr ⟨otherPins_keep fixed,fun g used => ?_⟩⟩
    have okay := each g used
    rw [projectedRows,emit_eval] at okay
    have less : pairOn live g.1 = true → active g.1 a = true := by
      intro on
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp on
      exact Bool.and_eq_true_iff.mpr
        ⟨lower _ (List.contains_iff_mem.mp l),lower _ (List.contains_iff_mem.mp r)⟩
    rw [shortRows,short_eval]
    exact weakening _ _ _ _ _ _ less okay
  · rintro ⟨live,chosen,a,fit⟩
    obtain ⟨on,obeysPins⟩ := choices_sound chosen
    obtain ⟨fixed,each⟩ := (fuse_eval ..).mp fit
    refine ⟨patched s live a,(contracted_eval ..).mpr
      ⟨⟨(patched_switches ..).mpr on,pins_patch obeysPins fixed⟩,fun g used => ?_⟩⟩
    obtain ⟨gate,first,last⟩ := patch_bits valid used live a
    rw [projectedRows,emit_eval,gate,first,last]
    have okay := each g used
    simpa only [shortRows,short_eval] using okay

theorem tasks_exact {s : Selectors} {gs : List Gated} (valid : separates s gs = true) (pins : Pins) :
    (contract (switchesOf s) gs pins).Satisfiable ↔ ∃ f ∈ tasks s gs pins,f.Satisfiable := by
  rw [fuse_exact valid]
  constructor
  · rintro ⟨live,chosen,good⟩
    exact ⟨_,List.mem_dedup.mpr (List.mem_map.mpr ⟨live,chosen,rfl⟩),good⟩
  · rintro ⟨f,used,good⟩
    obtain ⟨live,chosen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact ⟨live,chosen,good⟩

theorem tasks_width (s : Selectors) (gs : List Gated) (pins : Pins) :
    ∀ f ∈ tasks s gs pins,∀ r ∈ f,r.length ≤ 3 := by
  intro f used r whereSeen
  obtain ⟨live,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  rcases List.mem_append.mp whereSeen with unit | part
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unit
    change 1 ≤ 3
    decide
  · obtain ⟨g,_,emitted⟩ := List.mem_flatMap.mp part
    exact short_width _ _ _ _ r emitted

theorem tasks_count (s : Selectors) (gs : List Gated) (pins : Pins) :
    (tasks s gs pins).length ≤ 3 := by
  apply (List.Sublist.length_le (List.dedup_sublist _)).trans
  simpa only [List.length_map] using choices_length s pins

theorem forced_tasks_count (s : Selectors) (gs : List Gated) (pins : Pins)
    (on : viable s (base s pins) = true) : (tasks s gs pins).length ≤ 1 := by
  apply (List.Sublist.length_le (List.dedup_sublist _)).trans
  simpa only [List.length_map] using forced_length s pins on

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
