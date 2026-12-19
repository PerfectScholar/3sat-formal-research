import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterfaceArity

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Proper adjacent adjacent_symm induce induced_adjacent)
open ColourApexFold.SquareParityPadding (Loopless)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def remaining (g : Graph) (u v : Nat) : List Nat :=
  g.1.filter (fun x => (x != u) && (x != v))

def pinned (g : Graph) (u v : Nat) (exterior : Nat → Color) : List Pin :=
  (remaining g u v).map (fun x => (x,exterior x))

private theorem mem_remaining {g : Graph} {u v x : Nat} :
    x ∈ remaining g u v ↔ x ∈ g.1 ∧ x ≠ u ∧ x ≠ v := by
  simp [remaining,Bool.and_eq_true]

private theorem pinned_exact {g : Graph} {u v s : Nat} {c : Color} {a : Nat → Color} :
    openAt g (pinned g u v a) s c = true ↔
      ∀ x ∈ remaining g u v,adjacent g s x = true → c ≠ a x := by
  rw [open_iff]
  constructor
  · intro okay x mem link
    have used : (x,a x) ∈ pinned g u v a := List.mem_map_of_mem mem
    exact ((okay (x,a x) used).resolve_left (fun no => Bool.noConfusion (no.symm.trans link))).symm
  · intro okay p used
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    cases link : adjacent g s x
    · exact Or.inl rfl
    · exact Or.inr (okay x hx link).symm

theorem colouring_extension_iff {g : Graph} (free : Loopless g) {u v : Nat}
    (hu : u ∈ g.1) (hv : v ∈ g.1) (apart : u ≠ v) {a : Nat → Color} :
    (∃ b : Nat → Color,Proper g b ∧ ∀ x ∈ remaining g u v,b x = a x) ↔
      Proper (induce g (remaining g u v)) a ∧
        pairTest (adjacent g u v) (mask g (pinned g u v a) u) (mask g (pinned g u v a) v) = true := by
  rw [pairTest_exact]
  constructor
  · rintro ⟨b,proper,same⟩
    refine ⟨?_,b u,b v,pinned_exact.mpr ?_,pinned_exact.mpr ?_,?_⟩
    · intro x hx y hy edge
      rw [← same x hx,← same y hy]
      exact proper x (mem_remaining.mp hx).1 y (mem_remaining.mp hy).1 ((induced_adjacent hx hy).symm ▸ edge)
    · intro x hx edge
      rw [← same x hx]
      exact proper u hu x (mem_remaining.mp hx).1 edge
    · intro x hx edge
      rw [← same x hx]
      exact proper v hv x (mem_remaining.mp hx).1 edge
    · cases edge : adjacent g u v
      · exact Or.inl rfl
      · exact Or.inr (proper u hu v hv edge)
  · rintro ⟨outside,c,d,openU,openV,coupled⟩
    let b (x : Nat) := if x = u then c else if x = v then d else a x
    have bu : b u = c := by simp [b]
    have bv : b v = d := by simp [b,apart.symm]
    have stays (x : Nat) (hx : x ∈ remaining g u v) : b x = a x := by
      obtain ⟨_,xu,xv⟩ := mem_remaining.mp hx
      simp [b,xu,xv]
    have fromU (x : Nat) (hx : x ∈ g.1) (edge : adjacent g u x = true) : b u ≠ b x := by
      by_cases xu : x = u
      · subst x
        exact (Bool.noConfusion ((no_loop free u).symm.trans edge))
      by_cases xv : x = v
      · subst x
        simpa [bu,bv] using coupled.resolve_left (fun off => Bool.noConfusion (off.symm.trans edge))
      have hx' := mem_remaining.mpr ⟨hx,xu,xv⟩
      rw [bu,stays x hx']
      exact pinned_exact.mp openU x hx' edge
    have fromV (x : Nat) (hx : x ∈ g.1) (edge : adjacent g v x = true) : b v ≠ b x := by
      by_cases xu : x = u
      · subst x
        exact (fromU v hv ((adjacent_symm _ _ _).trans edge)).symm
      by_cases xv : x = v
      · subst x
        exact (Bool.noConfusion ((no_loop free v).symm.trans edge))
      have hx' := mem_remaining.mpr ⟨hx,xu,xv⟩
      rw [bv,stays x hx']
      exact pinned_exact.mp openV x hx' edge
    refine ⟨b,?_,stays⟩
    intro x hx y hy edge
    by_cases xu : x = u
    · subst x
      exact fromU y hy edge
    by_cases xv : x = v
    · subst x
      exact fromV y hy edge
    by_cases yu : y = u
    · subst y
      exact (fromU x hx ((adjacent_symm _ _ _).trans edge)).symm
    by_cases yv : y = v
    · subst y
      exact (fromV x hx ((adjacent_symm _ _ _).trans edge)).symm
    have hx' := mem_remaining.mpr ⟨hx,xu,xv⟩
    have hy' := mem_remaining.mpr ⟨hy,yu,yv⟩
    rw [stays x hx',stays y hy']
    exact outside x hx' y hy' ((induced_adjacent hx' hy').trans edge)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface
