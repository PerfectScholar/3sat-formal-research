import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString

def branch (f : CNF Nat) (xs : Names) (bits : List Bool) : CNF Nat :=
  f.restrictList (xs.zip bits)

private theorem restrict_sublist (f : CNF Nat) (pins : List (Literal Nat)) {r : Clause Nat}
    (hr : r ∈ f.restrictList pins) : ∃ old ∈ f, r.Sublist old := by
  induction pins generalizing f with
  | nil => exact ⟨r,hr,List.Sublist.refl _⟩
  | cons lit tail ih =>
    rw [CNF.restrictList_cons] at hr
    obtain ⟨mid,hm,part⟩ := ih (f.restrict lit.1 lit.2) hr
    obtain ⟨source,hs,_,rfl⟩ := CNF.mem_restrict.mp hm
    exact ⟨source,hs,part.trans List.filter_sublist⟩

theorem restrict_cover_binary {f : CNF Nat} {xs : Names} {pins : List (Literal Nat)}
    (wide : ∀ r ∈ f, r.length ≤ 3) (hit : Cover (supports f) xs) (included : xs ⊆ pins.map Prod.fst) :
    ∀ r ∈ f.restrictList pins, r.length ≤ 2 := by
  intro r used
  obtain ⟨old,hr,part⟩ := restrict_sublist f pins used
  by_contra tooWide
  have orig := wide old hr
  have le := part.length_le
  have three : old.length = 3 := by omega
  have eq : r = old := part.eq_of_length (by omega)
  obtain ⟨v,appears,chosen⟩ := hit (old.map Prod.fst) (supports_mem.mpr ⟨old,hr,three,rfl⟩)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp appears
  have inside : l.1 ∈ (f.restrictList pins).vars :=
    CNF.mem_vars.mpr ⟨r,used,l.2,eq.symm ▸ hl⟩
  have left := CNF.vars_restrictList_subset f pins (List.mem_toFinset.mpr inside)
  have absent := (Finset.mem_sdiff.mp left).2
  exact absent (List.mem_toFinset.mpr (included chosen))

theorem branch_binary {f : CNF Nat} {xs : Names} {bits : List Bool}
    (wide : ∀ r ∈ f, r.length ≤ 3) (hit : Cover (supports f) xs) (fits : xs.length ≤ bits.length) :
    ∀ r ∈ branch f xs bits, r.length ≤ 2 :=
  restrict_cover_binary wide hit (by rw [List.map_fst_zip fits])

theorem model_zip (xs : Names) (a : Nat → Bool) (padding : List Bool) :
    xs.zip (xs.map a ++ padding) = xs.map (fun x => (x,a x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

theorem assignment_fixes (pins : List (Literal Nat)) (a : Nat → Bool)
    (fits : ∀ l ∈ pins, a l.1 = l.2) : CNF.applyAssignList pins a = a := by
  induction pins with
  | nil => rfl
  | cons l tail ih =>
    rw [CNF.applyAssignList_cons,ih (fun b hb => fits b (List.mem_cons_of_mem _ hb))]
    funext v
    by_cases same : v = l.1
    · simpa [same] using (fits l List.mem_cons_self).symm
    · simp [Function.update_of_ne same]

def branchCheck (f : CNF Nat) (xs : Names) (bits : List Bool) : Bool :=
  TwoSAT.solve (branch f xs bits)

def decideWith (f : CNF Nat) (xs : Names) : Bool :=
  (enumList (min xs.length (budget f))).any (branchCheck f xs)

theorem branch_count (f : CNF Nat) (xs : Names) :
    (enumList (min xs.length (budget f))).length ≤ f.length + 1 := by
  rw [Cslib.BitString.length_enumList]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans (budget_power f)

theorem decide_with_exact {f : CNF Nat} {xs : Names} (wide : ∀ r ∈ f, r.length ≤ 3)
    (hit : Cover (supports f) xs) (small : xs.length ≤ budget f) :
    decideWith f xs = true ↔ f.Satisfiable := by
  unfold decideWith
  rw [min_eq_left small]
  have localCorrect {bits : List Bool} (listed : bits ∈ enumList xs.length) :
      branchCheck f xs bits = true ↔ (branch f xs bits).Satisfiable := by
    have fits : xs.length ≤ bits.length := (Cslib.BitString.mem_enumList.mp listed).ge
    exact (TwoSAT.solve_eq_true_iff_mem _).trans
      (mem_TwoSAT.trans (and_iff_right (branch_binary wide hit fits)))
  constructor
  · intro yes
    obtain ⟨bits,listed,answer⟩ := List.any_eq_true.mp yes
    obtain ⟨a,sat⟩ := (localCorrect listed).mp answer
    exact ⟨CNF.applyAssignList (xs.zip bits) a,by simpa only [branch,CNF.eval_restrictList] using sat⟩
  · rintro ⟨a,sat⟩
    let bits := xs.map a
    have listed : bits ∈ enumList xs.length := Cslib.BitString.mem_enumList.mpr (by simp [bits])
    have fits : ∀ l ∈ xs.zip bits, a l.1 = l.2 := by
      intro l hl
      have model := model_zip xs a []
      simp only [List.append_nil] at model
      change l ∈ xs.zip (xs.map a) at hl
      rw [model] at hl
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
      rfl
    have good : (branch f xs bits).Satisfiable := by
      refine ⟨a,?_⟩
      simpa only [branch,CNF.eval_restrictList,assignment_fixes _ a fits] using sat
    exact List.any_eq_true.mpr ⟨bits,listed,(localCorrect listed).mpr good⟩

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem narrow_iff (f : CNF Nat) : narrow f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [narrow,List.all_eq_true]

def attempt (f : CNF Nat) : Option Bool :=
  if narrow f then (choose f).map (decideWith f) else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases ok : narrow f with
  | false => simp [attempt,ok] at found
  | true =>
    have out : (choose f).map (decideWith f) = some b := by simpa [attempt,ok] using found
    obtain ⟨xs,ready,rfl⟩ := Option.map_eq_some_iff.mp out
    have h := search_sound ready
    exact decide_with_exact ((narrow_iff f).mp ok) h.1 h.2

theorem attempt_total {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (has : ∃ xs, Cover (supports f) xs ∧ xs.length ≤ budget f) : ∃ b, attempt f = some b := by
  have ok := (narrow_iff f).mpr width
  cases h : choose f with
  | none => exact False.elim (((search_none_iff (supports f) (budget f)).mp h) has)
  | some xs => exact ⟨decideWith f xs,by simp [attempt,ok,h]⟩

def fromSAT (oldCap : Nat) (f : CNF Nat) : Option Bool :=
  if SourceHit.detects f then some true
  else (attempt f).orElse (fun _ => Boundary.fromSAT oldCap f)

theorem from_sat_exact {oldCap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT oldCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : SourceHit.detects f with
  | true =>
    have eq : true = b := by simpa [fromSAT,first] using answer
    subst b
    simp [SourceHit.detects_sound first]
  | false =>
    cases h : attempt f with
    | none => exact Boundary.from_sat_exact (by simpa [fromSAT,first,h] using answer)
    | some a =>
      have eq : a = b := by simpa [fromSAT,first,h] using answer
      subst b
      exact attempt_exact h

theorem preserves_answer {oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : SourceHit.fromSAT oldCap f = some b) : fromSAT oldCap f = some b := by
  cases first : SourceHit.detects f with
  | true =>
    have eq : b = true := (SourceHit.from_sat_exact old).mpr (SourceHit.detects_sound first)
    simp [fromSAT,first,eq]
  | false =>
    cases h : attempt f with
    | none => simpa [fromSAT,SourceHit.fromSAT,first,h] using old
    | some a =>
      have eq : a = b := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (SourceHit.from_sat_exact old).symm)
      simp [fromSAT,first,h,eq]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
