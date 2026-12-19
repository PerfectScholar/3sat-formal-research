import ResidualNAEQuadraticCliqueSymmetricPairExceptionBudget

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open RootDebit (symmetricBias)

set_option maxRecDepth 28000
set_option maxHeartbeats 8500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster : List Key := (List.range 6).map twin

private def standard (p : Key) : Int :=
  if p.2 < 3 then 8 else if 3 ≤ p.1 then 16 else 24

private def spokes (p : Key) : Int :=
  if p == (0,1) then 7 else if p == (0,3) then 22 else
  if p == (0,4) then 23 else if p == (0,5) then 26 else standard p

private def separate (p : Key) : Int :=
  if p == (0,3) then 22 else if p == (1,4) then 23 else
  if p == (2,5) then 25 else standard p

private def weighted (f : Key → Int) : List Coupling :=
  roster.map (uniformRow (-24)) ++ (pairs (List.range 6)).flatMap fun p =>
    [uniformRow (f p) ((twin p.1).1,(twin p.2).1),
      uniformRow (f p) ((twin p.1).2,(twin p.2).2)]

private def spokesRows := weighted spokes
private def separateRows := weighted separate

theorem shared_exception_exact :
    bounded spokesRows 0 roster = none ∧ bounded spokesRows 1 roster = some [twin 0] := by decide

theorem separated_three_exact :
    bounded separateRows 2 roster = none ∧ bounded separateRows 3 roster = some [twin 0,twin 1,twin 2] := by decide

private def b₁ : List Key := [twin 0,twin 1,twin 3]
private def b₂ : List Key := [twin 2,twin 4,twin 5]

theorem two_disjoint_controls {removed : List Key} {m : Model}
    (h : fits separateRows (remain roster removed) m = true) : 2 ≤ removed.length := by
  have sym : symmetricBias separateRows roster = true := by decide
  have good := fits_stable (symmetric_sub sym List.filter_sublist.subset) h
  have h₁ : obstruction separateRows b₁ = some b₁ := by decide
  have h₂ : obstruction separateRows b₂ = some b₂ := by decide
  have b₁s : b₁ ⊆ roster := by
    intro q hq
    simp only [b₁,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have b₂s : b₂ ⊆ roster := by
    intro q hq
    simp only [b₂,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have blocks : ([b₁,b₂] : List (List Key)).Pairwise List.Disjoint := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_singleton _ _⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    apply List.disjoint_left.mpr
    intro x hx
    simp only [b₁,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have cert (b : List Key) (hb : b ∈ [b₁,b₂]) : b ⊆ roster ∧ Obstructs separateRows b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨b₁s,(obstruction_sound h₁).2⟩
    · exact ⟨b₂s,(obstruction_sound h₂).2⟩
  exact disjoint_obstruction_lower blocks cert good

theorem greedy_keeps_one :
    (run separateRows roster).1 = [twin 5] ∧ (run separateRows roster).2.flatten.length = 5 := by decide

#eval (run spokesRows roster,run separateRows roster,bounded spokesRows 1 roster,
  bounded separateRows 2 roster,bounded separateRows 3 roster)

#print axioms shared_exception_exact
#print axioms separated_three_exact
#print axioms two_disjoint_controls
#print axioms greedy_keeps_one

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
