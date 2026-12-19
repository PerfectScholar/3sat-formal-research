import Mathlib.Data.List.Basic
import Mathlib.Tactic.Push

/-! A single deletion pass makes a finite cover irredundant while keeping coverage. -/
namespace CanonicalResidual.FiniteCover

variable {α β : Type}

def Covers (points : List β) (hits : α → β → Bool) (chosen : List α) : Prop :=
  ∀ q ∈ points, ∃ g ∈ chosen, hits g q = true

def coversTest (points : List β) (hits : α → β → Bool) (chosen : List α) : Bool :=
  points.all (fun q => chosen.any (fun g => hits g q))

theorem coversTest_iff {points : List β} {hits : α → β → Bool} {chosen : List α} :
    coversTest points hits chosen = true ↔ Covers points hits chosen := by
  simp [coversTest, Covers, List.all_eq_true, List.any_eq_true]

variable [DecidableEq α]

def without (chosen : List α) (g : α) : List α := chosen.filter (fun h => decide (h ≠ g))

theorem mem_without {chosen : List α} {g h : α} : h ∈ without chosen g ↔ h ∈ chosen ∧ h ≠ g := by
  simp [without]

def deletionPass (points : List β) (hits : α → β → Bool) : List α → List α → List α
  | [], chosen => chosen
  | g :: rest, chosen =>
    let less := without chosen g
    deletionPass points hits rest (if coversTest points hits less then less else chosen)

theorem deletionPass_subset (points : List β) (hits : α → β → Bool) (order chosen : List α) :
    deletionPass points hits order chosen ⊆ chosen := by
  induction order generalizing chosen with
  | nil => exact fun _ h => h
  | cons g rest ih =>
    simp only [deletionPass]
    split
    · exact fun v h => (mem_without.mp (ih (without chosen g) h)).1
    · exact ih chosen

theorem deletionPass_covers {points : List β} {hits : α → β → Bool} (order : List α)
    {chosen : List α} (cover : Covers points hits chosen) :
    Covers points hits (deletionPass points hits order chosen) := by
  induction order generalizing chosen with
  | nil => exact cover
  | cons g rest ih =>
    simp only [deletionPass]
    split
    · rename_i kept
      exact ih (coversTest_iff.mp kept)
    · exact ih cover

theorem private_after_review {points : List β} {hits : α → β → Bool}
    {order chosen : List α} {g : α} (cover : Covers points hits chosen) (reviewed : g ∈ order)
    (retained : g ∈ deletionPass points hits order chosen) :
    ∃ q ∈ points, hits g q = true ∧
      ∀ h ∈ deletionPass points hits order chosen, hits h q = true → h = g := by
  classical
  induction order generalizing chosen with
  | nil => simp at reviewed
  | cons h rest ih =>
    simp only [deletionPass] at retained ⊢
    obtain here | later := List.mem_cons.mp reviewed
    · subst h
      by_cases safe : coversTest points hits (without chosen g) = true
      · rw [ite_eq_left safe] at retained
        have impossible := deletionPass_subset points hits rest (without chosen g) retained
        exact ((mem_without.mp impossible).2 rfl).elim
      · rw [ite_eq_right safe] at retained ⊢
        have removed : ¬ Covers points hits (without chosen g) := fun yes => safe (coversTest_iff.mpr yes)
        unfold Covers at removed
        push Not at removed
        obtain ⟨q, present, absent⟩ := removed
        have coversFinal := deletionPass_covers rest cover
        obtain ⟨p, inFinal, pHit⟩ := coversFinal q present
        have unique (v : α) (inEnd : v ∈ deletionPass points hits rest chosen) (yes : hits v q = true) : v = g := by
          by_contra ne
          have inStart := deletionPass_subset points hits rest chosen inEnd
          have off := absent v (mem_without.mpr ⟨inStart, ne⟩)
          simp [yes] at off
        have equal := unique p inFinal pHit
        exact ⟨q, present, equal ▸ pHit, unique⟩
    · by_cases safe : coversTest points hits (without chosen h) = true
      · rw [ite_eq_left safe] at retained ⊢
        exact ih (coversTest_iff.mp safe) later retained
      · rw [ite_eq_right safe] at retained ⊢
        exact ih cover later retained

def minimize (points : List β) (hits : α → β → Bool) (chosen : List α) : List α :=
  deletionPass points hits chosen chosen

theorem minimize_irredundant {points : List β} {hits : α → β → Bool} {chosen : List α}
    (cover : Covers points hits chosen) :
    Covers points hits (minimize points hits chosen) ∧
    ∀ g ∈ minimize points hits chosen, ∃ q ∈ points, hits g q = true ∧
      ∀ h ∈ minimize points hits chosen, hits h q = true → h = g := by
  exact ⟨deletionPass_covers chosen cover, fun _ retained =>
    private_after_review cover (deletionPass_subset points hits chosen chosen retained) retained⟩

omit [DecidableEq α] in
theorem private_blocks_containment {points : List β} {hits : α → β → Bool} {chosen : List α}
    (privatePhase : ∀ g ∈ chosen, ∃ q ∈ points, hits g q = true ∧
      ∀ h ∈ chosen, hits h q = true → h = g)
    {g h : α} (selectedG : g ∈ chosen) (selectedH : h ∈ chosen)
    (contained : ∀ q ∈ points, hits g q = true → hits h q = true) : h = g := by
  obtain ⟨q, inPoints, yes, only⟩ := privatePhase g selectedG
  exact only h selectedH (contained q inPoints yes)

end CanonicalResidual.FiniteCover

#print axioms CanonicalResidual.FiniteCover.minimize_irredundant
