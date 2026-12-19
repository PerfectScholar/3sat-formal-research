import ResidualTransversalSquareRegular

/-! Implement the balanced three-literal enforcer of Berman, Karpinski and Scott,
    ECCC TR03-049, Section 2, as a graph with three private square components. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

def threePortRows : List (List Nat) := [[12,2,4],[13,6,8],[14,0,10],[1,5,9],[3,7,11]]

def threePortCells : List (Cell Nat) := [([0,1],[2,3]),([4,5],[6,7]),([8,9],[10,11])]

theorem threePort_edges : edges threePortCells = threeSquares := rfl

theorem threePort_nodes : threePortCells.flatMap nodes = List.range 12 := rfl

theorem threePort_partition : threePortRows.flatten.Perm ([12,13,14] ++ List.range 12) := by decide

theorem threePort_width : ∀ R ∈ threePortRows, R.length = 3 := by decide

theorem threePort_distinct : ∀ R ∈ threePortRows, ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
    (u < 12 ∧ v < 12 → u / 4 ≠ v / 4) ∧ ¬ (12 ≤ u ∧ 12 ≤ v) := by decide

private theorem oneRow {p : Nat → Bool} (hit : Meets p threePortRows) {u v w : Nat} (row : [u,v,w] ∈ threePortRows) :
    p u = true ∨ p v = true ∨ p w = true := by
  obtain ⟨x,within,on⟩ := hit _ row
  simp only [List.mem_cons,List.not_mem_nil,or_false] at within
  rcases within with rfl | rfl | rfl
  · exact Or.inl on
  · exact Or.inr (Or.inl on)
  · exact Or.inr (Or.inr on)

theorem threePort_requires {p : Nat → Bool} (hit : Meets p threePortRows) (independent : Independent p threeSquares) :
    p 12 = true ∨ p 13 = true ∨ p 14 = true := by
  have h0 := oneRow hit (show [12,2,4] ∈ threePortRows by decide)
  have h1 := oneRow hit (show [13,6,8] ∈ threePortRows by decide)
  have h2 := oneRow hit (show [14,0,10] ∈ threePortRows by decide)
  have h3 := oneRow hit (show [1,5,9] ∈ threePortRows by decide)
  have h4 := oneRow hit (show [3,7,11] ∈ threePortRows by decide)
  have noPair (u v : Nat) (edge : (u,v) ∈ threeSquares) : ¬ (p u = true ∧ p v = true) := by
    rintro ⟨left,right⟩
    have impossible := independent (u,v) edge left
    simp [right] at impossible
  have h02 := noPair 0 2 (by decide)
  have h03 := noPair 0 3 (by decide)
  have h12 := noPair 1 2 (by decide)
  have h13 := noPair 1 3 (by decide)
  have h46 := noPair 4 6 (by decide)
  have h47 := noPair 4 7 (by decide)
  have h56 := noPair 5 6 (by decide)
  have h57 := noPair 5 7 (by decide)
  have h810 := noPair 8 10 (by decide)
  have h811 := noPair 8 11 (by decide)
  have h910 := noPair 9 10 (by decide)
  have h911 := noPair 9 11 (by decide)
  by_contra missing
  have first := h0.resolve_left (fun on => missing (Or.inl on))
  have second := h1.resolve_left (fun on => missing (Or.inr (Or.inl on)))
  have third := h2.resolve_left (fun on => missing (Or.inr (Or.inr on)))
  rcases h3 with a | b | c
  · have next := first.resolve_left (fun on => h12 ⟨a,on⟩)
    have last := second.resolve_left (fun on => h46 ⟨next,on⟩)
    rcases h4 with negA | negB | negC
    · exact h13 ⟨a,negA⟩
    · exact h47 ⟨next,negB⟩
    · exact h811 ⟨last,negC⟩
  · have next := second.resolve_left (fun on => h56 ⟨b,on⟩)
    have last := third.resolve_right (fun on => h810 ⟨next,on⟩)
    rcases h4 with negA | negB | negC
    · exact h03 ⟨last,negA⟩
    · exact h57 ⟨b,negB⟩
    · exact h811 ⟨next,negC⟩
  · have next := third.resolve_right (fun on => h910 ⟨c,on⟩)
    have last := first.resolve_left (fun on => h02 ⟨next,on⟩)
    rcases h4 with negA | negB | negC
    · exact h03 ⟨next,negA⟩
    · exact h47 ⟨last,negB⟩
    · exact h911 ⟨c,negC⟩

def threePortPick (u v w : Bool) (n : Nat) : Bool :=
  if n = 12 then u else if n = 13 then v else if n = 14 then w else
  if u then ([0,1,6,7,10,11] : List Nat).contains n else
  if v then ([2,3,4,5,10,11] : List Nat).contains n else
  ([2,3,6,7,8,9] : List Nat).contains n

@[simp] theorem threePortPick_left (u v w : Bool) : threePortPick u v w 12 = u := rfl
@[simp] theorem threePortPick_middle (u v w : Bool) : threePortPick u v w 13 = v := rfl
@[simp] theorem threePortPick_right (u v w : Bool) : threePortPick u v w 14 = w := rfl

theorem threePortPick_meets {u v w : Bool} (hit : u = true ∨ v = true ∨ w = true) :
    Meets (threePortPick u v w) threePortRows := by
  unfold Meets
  cases u <;> cases v <;> cases w <;> first | decide | simp at hit

theorem threePortPick_independent (u v w : Bool) : Independent (threePortPick u v w) threeSquares := by
  unfold Independent
  cases u <;> cases v <;> cases w <;> decide

theorem threePort_exact (u v w : Bool) :
    (∃ p : Nat → Bool, p 12 = u ∧ p 13 = v ∧ p 14 = w ∧ Meets p threePortRows ∧ Independent p threeSquares)
    ↔ u = true ∨ v = true ∨ w = true := by
  constructor
  · rintro ⟨p,h0,h1,h2,hits,independent⟩
    simpa only [h0,h1,h2] using threePort_requires hits independent
  · intro on
    exact ⟨threePortPick u v w,rfl,rfl,rfl,threePortPick_meets on,threePortPick_independent u v w⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.threePort_exact
#print axioms CanonicalResidual.ConflictTransversal.Squares.threePort_distinct
