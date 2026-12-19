import ResidualColourTwoPortBounded
import ResidualColourLargeGirthPadding

/-! An induced restriction of the fixed edge tile has a direct two-phase test. -/
namespace CanonicalResidual.ColourApexFold.LargeGirthTilePhases

open LargeGirthPiece (closed opened)
open LargeGirthPadding (fragment)
open TwoPortProjection (Phase phaseColour interior)

private def deletedPalettes : List (List (Fin 3)) := [
  [0,2,0,0,0,1,0,0,1,2,1,2,1,2,1,2,0,0,2,1,1,2],
  [0,0,2,2,2,2,0,2,1,0,1,0,1,2,1,0,1,1,0,0,1,0],
  [0,2,0,0,1,0,1,0,1,2,1,2,1,2,0,2,1,0,2,2,2,2],
  [0,2,1,0,1,0,1,0,1,2,1,2,0,2,0,2,1,0,2,2,2,2],
  [0,1,2,1,0,2,0,0,2,0,2,0,0,1,1,1,1,2,2,0,2,0],
  [0,2,1,0,2,0,2,2,0,1,1,2,2,1,0,0,1,0,0,2,1,2],
  [0,2,1,0,2,0,0,1,0,1,1,2,2,1,0,2,1,0,0,2,2,2],
  [0,2,1,0,2,0,2,0,0,1,1,2,2,1,0,2,1,0,0,2,1,2],
  [0,1,2,2,2,2,0,2,0,0,1,0,1,2,1,0,1,1,0,0,1,0],
  [0,1,0,2,1,0,1,1,2,0,1,0,1,2,2,2,1,1,0,2,0,0],
  [0,2,1,1,1,0,1,0,1,2,0,1,0,2,0,2,1,0,2,2,2,2],
  [0,1,0,2,0,0,1,1,2,1,1,0,1,2,2,2,1,0,2,2,0,0],
  [0,2,1,0,1,0,1,0,1,2,1,2,0,2,0,2,1,0,2,2,2,2],
  [0,2,1,0,2,0,1,1,0,1,1,2,2,0,0,2,1,0,0,2,2,2],
  [0,2,0,0,0,0,1,0,1,1,1,2,1,2,0,2,1,0,2,2,2,2],
  [0,2,1,1,1,0,1,0,1,2,2,1,0,2,0,0,1,0,2,2,2,2],
  [0,2,0,0,0,0,2,0,1,1,1,2,2,1,1,2,0,0,1,1,1,2],
  [0,1,0,2,0,0,1,1,2,1,1,0,1,2,2,2,1,0,2,2,0,0],
  [0,2,1,0,2,0,2,0,1,1,1,2,2,1,0,2,1,0,0,2,1,2],
  [0,1,0,0,2,0,2,2,0,1,2,0,2,1,1,1,1,2,0,0,1,2],
  [0,2,1,0,2,0,2,1,0,1,1,2,2,1,0,2,1,0,0,2,0,2],
  [0,1,0,0,0,0,1,0,2,1,2,1,1,2,2,1,1,0,2,2,2,0]
]

private def deletionPaint (j x : Nat) : Fin 3 := (deletedPalettes.getD j []).getD x 0

private def deletionCheck (j : Nat) : Bool :=
  (deletionPaint j 0 == 0) &&
    closed.2.all fun e => e.1 == j || e.2 == j || deletionPaint j e.1 != deletionPaint j e.2

private theorem deletionTable_valid : (List.range 22).all deletionCheck = true := by decide +kernel

private theorem deletion_checked {j : Nat} (small : j < 22) : deletionCheck j = true :=
  List.all_eq_true.mp deletionTable_valid j (List.mem_range.mpr small)

private theorem deletion_root {j : Nat} (small : j < 22) : deletionPaint j 0 = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (deletion_checked small)).1

private theorem deletion_edge {j : Nat} (small : j < 22) {e : Edge} (link : e ∈ closed.2)
    (a : e.1 ≠ j) (b : e.2 ≠ j) : deletionPaint j e.1 ≠ deletionPaint j e.2 := by
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (deletion_checked small)).2 e link
  simpa only [Bool.or_eq_true_iff,beq_iff_eq,bne_iff_ne,a,b,false_or] using test

private theorem proper_by_edges {g : Graph} {paint : Nat → Fin 3}
    (fits : ∀ e ∈ g.2,paint e.1 ≠ paint e.2) : Proper g paint := by
  intro a _ b _ edge
  exact (adjacent_iff.mp edge).elim (fits (a,b)) (fun reversed => (fits (b,a) reversed).symm)

theorem closed_delete_colourable {j : Nat} (small : j < 22) :
    Colourable (induce closed (closed.1.filter (· != j))) 3 := by
  refine ⟨deletionPaint j,proper_by_edges ?_⟩
  intro e used
  obtain ⟨edge,retained⟩ := List.mem_filter.mp used
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp retained
  have off (x : Nat) (h : (closed.1.filter (· != j)).contains x = true) : x ≠ j :=
    bne_iff_ne.mp (List.mem_filter.mp (List.contains_iff_mem.mp h)).2
  exact deletion_edge small edge (off e.1 first) (off e.2 last)

private theorem closed_edge_range {e : Edge} (edge : e ∈ closed.2) : e.1 < 22 ∧ e.2 < 22 := by
  have allEdges : closed.2.all (fun p => p.1 < 22 && p.2 < 22) = true := by decide +kernel
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allEdges e edge)
  exact ⟨of_decide_eq_true first,of_decide_eq_true last⟩

theorem different_for_every_trace (r : List Nat) : Phase fragment (0,22) r false := by
  obtain ⟨paint,fit,first,second⟩ := (LargeGirthPiece.opened_exact_relation 0 0).mpr rfl
  let f (x : Nat) : Fin 3 := if x = 22 then 1 else paint x
  have gProper : Proper fragment f := by
    apply proper_by_edges
    intro e used
    rcases List.mem_append.mp used with inOpened | added
    · have old := (List.mem_filter.mp inOpened).1
      obtain ⟨a,b⟩ := closed_edge_range old
      have closedFirst : e.1 ∈ opened.1 := List.mem_range.mpr a
      have closedSecond : e.2 ∈ opened.1 := List.mem_range.mpr b
      simpa only [f,ite_eq_right (Nat.ne_of_lt a),ite_eq_right (Nat.ne_of_lt b)] using
        fit e.1 closedFirst e.2 closedSecond (adjacent_iff.mpr (Or.inl inOpened))
    · have same : e = (1,22) := List.mem_singleton.mp added
      subst e
      simp [f,second]
  refine ⟨f,proper_by_edges ?_,by simp [f,first],by simp [f,phaseColour]⟩
  intro e used
  have link := (List.mem_filter.mp used).1
  obtain ⟨ha,hb⟩ := LargeGirthPadding.endpoints_bounded link
  exact gProper e.1 (List.mem_range.mpr ha) e.2 (List.mem_range.mpr hb) (adjacent_iff.mpr (.inl link))

theorem same_if_missing {r : List Nat} {j : Nat} (positive : 0 < j) (small : j < 22) (missing : j ∉ r) :
    Phase fragment (0,22) r true := by
  let f (x : Nat) : Fin 3 := if x = 22 then 0 else deletionPaint j x
  have off {x : Nat} (used : x ∈ (interior fragment (0,22) r).1) : x ≠ j := by
    rcases TwoPortProjection.interior_member.mp used with h | h | h
    · exact fun eq => (Nat.ne_of_lt positive) (h.symm.trans eq)
    · exact fun eq => (Nat.ne_of_gt small) (h.symm.trans eq)
    · exact fun equal => missing (equal ▸ h)
  refine ⟨f,proper_by_edges ?_,by simp [f,deletion_root small],by simp [f,phaseColour]⟩
  intro e used
  obtain ⟨edge,retained⟩ := List.mem_filter.mp used
  have fit := Bool.and_eq_true_iff.mp retained
  have aOff := off (List.contains_iff_mem.mp fit.1)
  have bOff := off (List.contains_iff_mem.mp fit.2)
  rcases List.mem_append.mp edge with inOpened | addEdge
  · have old := (List.mem_filter.mp inOpened).1
    obtain ⟨a,b⟩ := closed_edge_range old
    simpa only [f,ite_eq_right (Nat.ne_of_lt a),ite_eq_right (Nat.ne_of_lt b)] using
      deletion_edge small old aOff bOff
  · have same : e = (1,22) := List.mem_singleton.mp addEdge
    subst e
    have closing : (0,1) ∈ closed.2 := by decide +kernel
    have different := deletion_edge small closing (Nat.ne_of_lt positive) aOff
    simp only [deletion_root small] at different
    simpa [f] using different.symm

theorem same_requires_missing {r : List Nat} (possible : Phase fragment (0,22) r true) :
    ∃ j,0 < j ∧ j < 22 ∧ j ∉ r := by
  by_contra allPresent
  have contains (x : Nat) (positive : 0 < x) (small : x < 22) : x ∈ r := by
    by_contra none
    exact allPresent ⟨x,positive,small,none⟩
  obtain ⟨f,proper,first,last⟩ := possible
  have included (x : Nat) (small : x < 22) : x ∈ (interior fragment (0,22) r).1 := by
    by_cases root : x = 0
    · exact TwoPortProjection.interior_member.mpr (.inl root)
    · exact TwoPortProjection.interior_member.mpr (.inr (.inr (contains x (by omega) small)))
  have lifts (e : Edge) (base : e ∈ fragment.2) (a : e.1 ∈ (interior fragment (0,22) r).1)
      (b : e.2 ∈ (interior fragment (0,22) r).1) : f e.1 ≠ f e.2 :=
    proper e.1 a e.2 b (adjacent_iff.mpr (.inl (List.mem_filter.mpr
      ⟨base,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩⟩)))
  have fClose : Proper closed f := by
    apply proper_by_edges
    intro e used
    by_cases cut : e = (0,1)
    · subst e
      have extra : (1,22) ∈ fragment.2 := List.mem_append_right _ List.mem_cons_self
      have different := lifts (1,22) extra (included 1 (by decide))
        (TwoPortProjection.interior_member.mpr (.inr (.inl rfl)))
      have equalRoots : f 22 = f 0 := last.trans first.symm
      rw [equalRoots] at different
      exact different.symm
    · obtain ⟨a,b⟩ := closed_edge_range used
      have old : e ∈ opened.2 := List.mem_filter.mpr ⟨used,bne_iff_ne.mpr cut⟩
      exact lifts e (List.mem_append_left _ old) (included e.1 a) (included e.2 b)
  exact LargeGirthPiece.closed_uncolourable ⟨f,fClose⟩

def permitsEqual (r : List Nat) : Bool := (List.range 21).any fun j => !r.contains (j+1)

theorem permits_equal_exact (r : List Nat) : permitsEqual r = true ↔ Phase fragment (0,22) r true := by
  constructor
  · intro yes
    obtain ⟨j,listed,absent⟩ := List.any_eq_true.mp yes
    have bound := List.mem_range.mp listed
    have missing : j+1 ∉ r := by simpa using absent
    exact same_if_missing (j := j+1) (by omega) (by omega) missing
  · intro phase
    obtain ⟨j,positive,small,missing⟩ := same_requires_missing phase
    refine List.any_eq_true.mpr ⟨j-1,List.mem_range.mpr (by omega),?_⟩
    have recovered : j-1+1 = j := by omega
    simp [recovered,missing]

end CanonicalResidual.ColourApexFold.LargeGirthTilePhases
