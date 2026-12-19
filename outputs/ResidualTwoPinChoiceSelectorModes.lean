import ResidualTwoPinChoiceGuardedContractionNative

/-! A lower assignment of selector values can only relax guarded payloads.
At most three assignments found from the selector disjunction and the fixed
values suffice, without assigning any source variable. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def pairs (s : Selectors) : List Pair := [s.1,s.2.1,s.2.2]

def names (s : Selectors) : List Nat := pairNames s.1 ++ pairNames s.2.1 ++ pairNames s.2.2

def base (s : Selectors) (pins : Pins) : List Nat :=
  (names s).filter fun v => pins.contains (v,true)

def pairOn (live : List Nat) (p : Pair) : Bool := live.contains p.1 && live.contains p.2

def viable (s : Selectors) (live : List Nat) : Bool := (pairs s).any (pairOn live)

def obeys (s : Selectors) (pins : Pins) (live : List Nat) : Bool :=
  pins.all fun l => !(names s).contains l.1 || (live.contains l.1 == l.2)

def choices (s : Selectors) (pins : Pins) : List (List Nat) :=
  let forced := base s pins
  let raw := if viable s forced then [forced] else (pairs s).map (fun p => forced ++ pairNames p)
  raw.filter (obeys s pins)

def patched (s : Selectors) (live : List Nat) (a : Assignment) : Assignment := fun n =>
  if (names s).contains n then live.contains n else a n

theorem pair_in_names {s : Selectors} {p : Pair} (used : p ∈ pairs s) :
    pairNames p ⊆ names s := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> intro n hn <;> simp only [names,List.mem_append] <;> tauto

theorem viable_exact (s : Selectors) (live : List Nat) :
    viable s live = true ↔ (switchesOf s).eval (fun n => live.contains n) = true := by
  rw [switchesOf_exact]
  simp [viable,pairs,pairOn,enabled,Bool.and_eq_true,Bool.or_eq_true]

theorem obeys_exact (s : Selectors) (pins : Pins) (live : List Nat) :
    obeys s pins live = true ↔ ∀ l ∈ pins,l.1 ∈ names s → live.contains l.1 = l.2 := by
  unfold obeys
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro okay l used selector
    exact (okay l used).resolve_left (fun no =>
      Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr selector)))
  · intro okay l used
    by_cases selector : l.1 ∈ names s
    · exact .inr (okay l used selector)
    · exact .inl (Bool.eq_false_iff.mpr (fun yes => selector (List.contains_iff_mem.mp yes)))

theorem patched_switches (s : Selectors) (live : List Nat) (a : Assignment) :
    (switchesOf s).eval (patched s live a) = true ↔ viable s live = true := by
  rw [viable_exact]
  have same : (switchesOf s).eval (patched s live a) = (switchesOf s).eval (fun n => live.contains n) := by
    apply CNF.eval_congr
    intro n used
    obtain ⟨r,whereSeen,b,member⟩ := CNF.mem_vars.mp used
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp whereSeen
    obtain ⟨y,hy,tail⟩ := List.mem_flatMap.mp rest
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp tail
    have inNames : n ∈ names s := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with eq | eq | eq
      · have id : n = x := congrArg Prod.fst eq
        rw [id]
        exact pair_in_names (p := s.1) (by simp [pairs]) hx
      · have id : n = y := congrArg Prod.fst eq
        rw [id]
        exact pair_in_names (p := s.2.1) (by simp [pairs]) hy
      · have id : n = z := congrArg Prod.fst eq
        rw [id]
        exact pair_in_names (p := s.2.2) (by simp [pairs]) hz
    simp only [patched,List.contains_iff_mem.mpr inNames,ite_true]
  rw [same]

theorem choices_sound {s : Selectors} {pins : Pins} {live : List Nat} (made : live ∈ choices s pins) :
    viable s live = true ∧ obeys s pins live = true := by
  obtain ⟨inRaw,fit⟩ := List.mem_filter.mp made
  refine ⟨?_,fit⟩
  by_cases forced : viable s (base s pins) = true
  · have same : live = base s pins := by simpa only [forced,ite_true,List.mem_singleton] using inRaw
    exact same.symm ▸ forced
  · have madeBy : ∃ p ∈ pairs s,base s pins ++ pairNames p = live := by
      have mapped : live ∈ (pairs s).map (fun p => base s pins ++ pairNames p) := by
        simpa only [ite_eq_right forced] using inRaw
      exact List.mem_map.mp mapped
    obtain ⟨p,used,rfl⟩ := madeBy
    apply List.any_eq_true.mpr
    exact ⟨p,used,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (List.mem_append_right _ (by simp [pairNames])),
        List.contains_iff_mem.mpr (List.mem_append_right _ (by simp [pairNames]))⟩⟩

theorem choices_complete {s : Selectors} {pins : Pins} {a : Assignment}
    (switches : (switchesOf s).eval a = true) (fixed : (unitRows pins).eval a = true) :
    ∃ live ∈ choices s pins, ∀ n ∈ live,a n = true := by
  have baseFit (n : Nat) (used : n ∈ base s pins) : a n = true := by
    have lit := List.contains_iff_mem.mp (List.mem_filter.mp used).2
    exact (unitRows_exact _ _).mp fixed (n,true) lit
  have keeps (live : List Nat) (incl : base s pins ⊆ live)
      (lower : ∀ n ∈ live,a n = true) : obeys s pins live = true := by
    apply (obeys_exact ..).mpr
    intro l used selector
    have eq := (unitRows_exact _ _).mp fixed l used
    cases bit : l.2
    · apply Bool.eq_false_iff.mpr
      intro on
      exact Bool.false_ne_true (bit.symm.trans (eq.symm.trans (lower _ (List.contains_iff_mem.mp on))))
    · apply List.contains_iff_mem.mpr
      exact incl (List.mem_filter.mpr ⟨selector,List.contains_iff_mem.mpr (by
        obtain ⟨n,v⟩ := l
        change v = true at bit
        subst v
        exact used)⟩)
  by_cases forced : viable s (base s pins) = true
  · refine ⟨base s pins,List.mem_filter.mpr ⟨?_,keeps _ (fun _ h => h) baseFit⟩,baseFit⟩
    simp [forced]
  · have one : ∃ p ∈ pairs s, enabled a p := by
      rcases (switchesOf_exact ..).mp switches with first | middle | last
      · exact ⟨s.1,by simp [pairs],first⟩
      · exact ⟨s.2.1,by simp [pairs],middle⟩
      · exact ⟨s.2.2,by simp [pairs],last⟩
    obtain ⟨p,used,on⟩ := one
    let live := base s pins ++ pairNames p
    have lower (n : Nat) (seen : n ∈ live) : a n = true := by
      rcases List.mem_append.mp seen with old | attached
      · exact baseFit n old
      · rcases (by simpa [pairNames] using attached : n = p.1 ∨ n = p.2) with rfl | rfl
        · exact on.1
        · exact on.2
    refine ⟨live,List.mem_filter.mpr ⟨?_,keeps _ (fun _ h => List.mem_append_left _ h) lower⟩,lower⟩
    simp only [ite_eq_right forced]
    exact List.mem_map.mpr ⟨p,used,rfl⟩

theorem choices_length (s : Selectors) (pins : Pins) : (choices s pins).length ≤ 3 := by
  unfold choices
  apply (List.length_filter_le _ _).trans
  split <;> simp [pairs]

theorem forced_length (s : Selectors) (pins : Pins) (on : viable s (base s pins) = true) :
    (choices s pins).length ≤ 1 := by
  rw [choices,ite_eq_left on]
  exact List.length_filter_le (obeys s pins) [base s pins]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
