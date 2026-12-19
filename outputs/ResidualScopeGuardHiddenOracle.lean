import ResidualScopeGuardHiddenRealize

/-! A deterministic transcript must query every transversal of the known pairs. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardHidden

def selection {n : Nat} (w : Word n) : Mask n := fun i b => decide (b = w i)

theorem selection_free {n : Nat} (w : Word n) : PairFree (selection w) := by
  intro i both
  cases h : w i <;> simp [selection,h] at both

theorem selection_full {n : Nat} (w : Word n) : FullPick w (selection w) := by
  intro i
  simp [selection]

theorem selection_injective (n : Nat) : Function.Injective (selection (n := n)) := by
  intro a b eq
  funext i
  have yes := selection_full a i
  rw [eq] at yes
  simpa [selection] using yes

theorem only_selection {n : Nat} {w : Word n} {s : Mask n} (free : PairFree s) (full : FullPick w s) :
    s = selection w := by
  funext i b
  by_cases same : b = w i
  · subst b
    simp [selection,full i]
  · have no : s i b ≠ true := by
      intro hit
      have other := full i
      cases h : w i <;> cases b <;> simp [h] at same other <;>
        exact free i (by tauto)
    simp [selection,same,Bool.eq_false_of_not_eq_true no]

inductive Probe (n : Nat)
  | feasible (s : Mask n)
  | entails (source target : Mask n)

def antecedent {n : Nat} : Probe n → Mask n
  | .feasible s => s
  | .entails s _ => s

def reply {n : Nat} (mode : Option (Word n)) : Probe n → Bool
  | .feasible s => compatibleProbe mode s
  | .entails s t => implicationProbe mode s t

theorem reply_same {n : Nat} (positive : 0 < n) (w : Word n) (q : Probe n)
    (except : antecedent q ≠ selection w) : reply (some w) q = reply none q := by
  have coincide : Feasible (some w) (antecedent q) ↔ Feasible none (antecedent q) := by
    constructor
    · intro ok
      exact ⟨ok.1,True.intro⟩
    · intro ok
      exact ⟨ok.1,fun full => except (only_selection ok.1 full)⟩
  cases q with
  | feasible s =>
    exact Bool.eq_iff_iff.mpr ((compatible_exact positive (some w) s).trans
      (coincide.trans (compatible_exact positive none s).symm))
  | entails s t =>
    exact Bool.eq_iff_iff.mpr ((implication_exact positive (some w) s t).trans
      ((or_congr (not_congr coincide) Iff.rfl).trans (implication_exact positive none s t).symm))

inductive Strategy (n : Nat)
  | stop (answer : Bool)
  | ask (query : Probe n) (zero one : Strategy n)

def verdict {n : Nat} (oracle : Probe n → Bool) : Strategy n → Bool
  | .stop bit => bit
  | .ask q zero one => if oracle q then verdict oracle one else verdict oracle zero

def transcript {n : Nat} (oracle : Probe n → Bool) : Strategy n → List (Probe n)
  | .stop _ => []
  | .ask q zero one => q :: (if oracle q then transcript oracle one else transcript oracle zero)

theorem verdict_agrees {n : Nat} (old new : Probe n → Bool) (s : Strategy n)
    (same : ∀ q ∈ transcript old s, new q = old q) : verdict new s = verdict old s := by
  induction s with
  | stop bit => rfl
  | ask q zero one ihZero ihOne =>
    have root := same q (by simp [transcript])
    cases h : old q with
    | false =>
      have eq := root.trans h
      simpa only [verdict,eq,h,Bool.false_eq_true,ite_false] using
        ihZero (fun z used => same z (by simp [transcript,h,used]))
    | true =>
      have eq := root.trans h
      simpa only [verdict,eq,h,ite_true] using
        ihOne (fun z used => same z (by simp [transcript,h,used]))

theorem must_query_selection {n : Nat} (positive : 0 < n) (s : Strategy n) (w : Word n)
    (different : verdict (reply (some w)) s ≠ verdict (reply none) s) :
    ∃ q ∈ transcript (reply none) s, antecedent q = selection w := by
  classical
  by_contra! missed
  apply different
  apply verdict_agrees
  intro q used
  exact reply_same positive w q (missed q used)

theorem query_lower_bound {n : Nat} (positive : 0 < n) (s : Strategy n)
    (acceptBase : verdict (reply none) s = true)
    (rejectHidden : ∀ w : Word n, verdict (reply (some w)) s = false) :
    2^n ≤ (transcript (reply none) s).length := by
  classical
  let words : Finset (Word n) := Finset.univ
  let candidates : Finset (Mask n) := words.image selection
  let sources := (transcript (reply none) s).map antecedent
  have seen : candidates ⊆ sources.toFinset := by
    intro m used
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp used
    have different : verdict (reply (some w)) s ≠ verdict (reply none) s := by
      rw [acceptBase,rejectHidden]
      decide
    obtain ⟨q,hq,eq⟩ := must_query_selection positive s w different
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,eq⟩)
  have count : candidates.card = 2^n := by
    rw [show candidates = words.image selection from rfl,Finset.card_image_of_injective _ (selection_injective n)]
    simp [words,Word]
  rw [← count,← List.length_map (f := antecedent)]
  exact (Finset.card_le_card seen).trans (List.toFinset_card_le sources)

def scan {n : Nat} : List (Word n) → Strategy n
  | [] => .stop true
  | w :: ws => .ask (.feasible (selection w)) (.stop false) (scan ws)

theorem scan_exact {n : Nat} (oracle : Probe n → Bool) (ws : List (Word n)) :
    verdict oracle (scan ws) = true ↔ ∀ w ∈ ws, oracle (.feasible (selection w)) = true := by
  induction ws with
  | nil => simp [scan,verdict]
  | cons w ws ih =>
    cases h : oracle (.feasible (selection w)) <;> simp [scan,verdict,h,ih]

theorem scan_tight {n : Nat} (positive : 0 < n) :
    ∃ s : Strategy n, verdict (reply none) s = true ∧
      (∀ w : Word n, verdict (reply (some w)) s = false) ∧ (transcript (reply none) s).length = 2^n := by
  classical
  let ws : List (Word n) := (Finset.univ : Finset (Word n)).toList
  have yes (w : Word n) : reply none (.feasible (selection w)) = true :=
    (compatible_exact positive none _).mpr ⟨selection_free w,True.intro⟩
  have length (ls : List (Word n)) : (transcript (reply none) (scan ls)).length = ls.length := by
    induction ls with
    | nil => rfl
    | cons w rest ih => simp [scan,transcript,yes w,ih]
  refine ⟨scan ws,(scan_exact _ _).mpr (fun w _ => yes w),?_,?_⟩
  · intro w
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have test := (scan_exact _ _).mp accepted w (by simp [ws])
    exact ((compatible_exact positive (some w) _).mp test).2 (selection_full w)
  · rw [length]
    simp [ws,Word]

end CanonicalResidual.PinSummary.ExteriorScope.GuardHidden
