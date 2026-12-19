import ResidualPhaseChoiceMatchingPairFeedback

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback.Controls

open BinaryAffine (Lit)

set_option maxHeartbeats 5300000
set_option maxRecDepth 12000

private def zero : Lit := (0,true)
private def one : Lit := (1,true)
private def two : Lit := (2,true)

private def left : Domain := ([zero,one],0)
private def right : Domain := ([zero,one,two],1)
private def supportRow : Domain := ([zero,one],2)
private def secondSupportRow : Domain := ([zero,one],3)
private def cut : Boundary := (left,right)

private def permits (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 == 2 && a.2 == zero then b.2 == zero
  else if a.1 == 1 && b.1 == 2 && a.2 == zero then b.2 == one
  else if a.1 == 0 && b.1 == 3 && a.2 == one then b.2 == zero
  else if a.1 == 1 && b.1 == 3 && a.2 != zero then b.2 == one
  else true

def exampleState : State :=
  let rows := [left,right,supportRow,secondSupportRow]
  let pool := options rows
  (rows,pool.flatMap fun a => (pool.filter fun b => permits a b && permits b a).map (a,·))

private def forbidden : Edge := (offer left zero,offer right zero)

private def legalWorld (w : Nat → Lit) : Prop :=
  (∀ d ∈ exampleState.1, w d.2 ∈ d.1) ∧
  ∀ d ∈ exampleState.1, ∀ e ∈ exampleState.1, d.2 ≠ e.2 →
    allowed exampleState.2 (offer d (w d.2)) (offer e (w e.2)) = true

private def check (w : Nat → Lit) : Bool :=
  exampleState.1.all fun d => d.1.contains (w d.2) &&
    exampleState.1.all fun e => d.2 == e.2 || allowed exampleState.2 (offer d (w d.2)) (offer e (w e.2))

private theorem check_exact {w : Nat → Lit} (yes : check w = true) : legalWorld w := by
  refine ⟨?_,?_⟩
  · intro d hd
    exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes _ hd)).1)
  · intro d hd e he away
    have all := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes _ hd)).2
    have h := List.all_eq_true.mp all _ he
    change (d.2 == e.2 || allowed exampleState.2 (offer d (w d.2)) (offer e (w e.2))) = true at h
    simpa [beq_eq_false_iff_ne.mpr away] using h

private def assignment (x y z t : Lit) (i : Nat) : Lit :=
  if i == 0 then x else if i == 1 then y else if i == 2 then z else t

theorem individual_values_extend :
    ∀ d ∈ [left,right], ∀ x ∈ d.1, ∃ w, legalWorld w ∧ w d.2 = x := by
  have leftZero : check (assignment zero one zero one) = true := by decide +kernel
  have rightZero : check (assignment one zero one zero) = true := by decide +kernel
  have rightTwo : check (assignment zero two zero one) = true := by decide +kernel
  have leftWorld := check_exact leftZero
  have rightWorld := check_exact rightZero
  have spareWorld := check_exact rightTwo
  intro d hd x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change x ∈ [zero,one] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_,leftWorld,rfl⟩
    · exact ⟨_,rightWorld,rfl⟩
  · change x ∈ [zero,one,two] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_,rightWorld,rfl⟩
    · exact ⟨_,leftWorld,rfl⟩
    · exact ⟨_,spareWorld,rfl⟩

theorem six_pairs_four_queries_per_component :
    (pairs exampleState.2 cut).length = 6 ∧
    ((pieces exampleState cut).map fun r => (catalogue exampleState.2 (pairs exampleState.2 cut) r).length) = [4,4] := by
  decide +kernel

theorem two_components_contribute_three_bans :
    let bad := localBans exampleState cut
    bad.length = 3 ∧ bad.contains forbidden = true ∧
      bad.contains (offer left one,offer right one) = true ∧
      bad.contains (offer left one,offer right two) = true := by
  decide +kernel

theorem first_pass_removes_both_directions :
    allowed exampleState.2 forbidden.1 forbidden.2 = true ∧
    (step exampleState).2.contains forbidden = false ∧
    (step exampleState).2.contains (forbidden.2,forbidden.1) = false ∧
    (step exampleState).1 = exampleState.1 := by
  have cutLive : cut ∈ boundaries exampleState := by decide +kernel
  have positive := List.contains_iff_mem.mp two_components_contribute_three_bans.2.1
  have bad : forbidden ∈ bans exampleState := List.mem_flatMap.mpr ⟨cut,cutLive,positive⟩
  refine ⟨by decide +kernel,?_,?_,rfl⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    have keepIt : keep (bans exampleState) forbidden = true :=
      (List.mem_filter.mp (List.contains_iff_mem.mp yes)).2
    simp [keep,bad] at keepIt
  · apply Bool.eq_false_iff.mpr
    intro yes
    have keepIt : keep (bans exampleState) (forbidden.2,forbidden.1) = true :=
      (List.mem_filter.mp (List.contains_iff_mem.mp yes)).2
    have same : (forbidden.1,forbidden.2) ∈ bans exampleState := bad
    simp [keep,same] at keepIt

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback.Controls