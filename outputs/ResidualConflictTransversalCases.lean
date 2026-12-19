import ResidualConflictTransversalNative
import ResidualSemanticMinorityGuardNative

/-! A finite local search on two blocks, and an obstruction with four blocks. -/
namespace CanonicalResidual.ConflictTransversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination.WidthTwo.IsolatedTriangles (capEscape)

abbrev Edges := List (Nat × Nat)
abbrev PairTest := Edges × (Nat × Nat)
abbrev TwoBlocks := (List Nat × List Nat) × Edges

def marks (pair : Nat × Nat) (v : Nat) : Bool := (v == pair.1) || (v == pair.2)

def allows (q : PairTest) : Bool := q.1.all fun e => !(marks q.2 e.1) || !(marks q.2 e.2)

theorem allows_exact (q : PairTest) : allows q = true ↔ Independent (marks q.2) q.1 := by
  simp only [allows,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Independent]
  constructor
  · intro checks e used left
    exact (checks e used).resolve_left (fun no => no left)
  · intro checks e used
    by_cases left : marks q.2 e.1 = true
    · exact Or.inr (checks e used left)
    · exact Or.inl left

def scan (p : TwoBlocks) : Bool :=
  p.1.1.any (fun u => p.1.2.any (fun v => allows (p.2,u,v)))

theorem scan_exact (A B : List Nat) (edges : Edges) : scan ((A,B),edges) = true ↔
    HasTransversal ([A,B],edges) := by
  simp only [scan,List.any_eq_true]
  constructor
  · rintro ⟨u,inA,v,inB,allowed⟩
    refine ⟨marks (u,v),?_,(allows_exact _).mp allowed⟩
    intro row used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact ⟨u,inA,by simp [marks]⟩
    · exact ⟨v,inB,by simp [marks]⟩
  · rintro ⟨selected,hits,independent⟩
    obtain ⟨u,inA,left⟩ := hits A (by simp)
    obtain ⟨v,inB,right⟩ := hits B (by simp)
    have chosen (x : Nat) (h : marks (u,v) x = true) : selected x = true := by
      simp only [marks,Bool.or_eq_true,beq_iff_eq] at h
      exact h.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)
    refine ⟨u,inA,v,inB,(allows_exact _).mpr ?_⟩
    intro e used active
    apply Bool.eq_false_iff.mpr
    intro also
    have impossible := independent e used (chosen e.1 active)
    rw [chosen e.2 also] at impossible
    cases impossible

theorem two_blocks_degree {A B : List Nat} {edges : Edges} (first : A ≠ []) (size : 2 < B.length)
    (distinct : B.Nodup) (degree : TwoNeighbors ([A,B],edges)) (loopless : ∀ v, (v,v) ∉ edges) :
    HasTransversal ([A,B],edges) := by
  obtain ⟨u,inA⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨neighbors,few,cover⟩ := degree u
  have outside : ∃ v ∈ B, v ∉ neighbors := by
    by_contra missing
    have included : B ⊆ neighbors := by
      intro v used
      by_contra notSeen
      exact missing ⟨v,used,notSeen⟩
    have := distinct.length_le_of_subset included
    omega
  obtain ⟨v,inB,noConflict⟩ := outside
  apply (scan_exact A B edges).mp
  apply List.any_eq_true.mpr
  refine ⟨u,inA,List.any_eq_true.mpr ⟨v,inB,(allows_exact _).mpr ?_⟩⟩
  rintro ⟨p,q⟩ used left
  apply Bool.eq_false_iff.mpr
  intro right
  simp only [marks,Bool.or_eq_true,beq_iff_eq] at left right
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · exact loopless _ used
  · exact noConflict (cover _ (Or.inl used))
  · exact noConflict (cover _ (Or.inr used))
  · exact loopless _ used

def tryTwo (g : Instance Nat) : Option Bool :=
  match g.1 with
  | [A,B] => some (scan ((A,B),g.2))
  | _ => none

theorem tryTwo_exact {g : Instance Nat} {answer : Bool} (hit : tryTwo g = some answer) :
    answer = true ↔ HasTransversal g := by
  rcases g with ⟨_ | ⟨A,_ | ⟨B,_ | ⟨C,rest⟩⟩⟩,edges⟩ <;> simp [tryTwo] at hit
  rw [← hit]
  exact scan_exact ..

private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge
private abbrev encChoices := encList encNat
private abbrev encTwo := encPair (encPair encChoices encChoices) encEdges

private theorem allows_poly : ComputableInPolyTime allows (encPair encEdges encEdge) encBool := by
  let inp := encPair encEdges encEdge
  let pair := (fst inp encEdge).snd'
  let e := snd inp encEdge
  have mark {side} (read : ComputableInPolyTime side (encPair inp encEdge) encNat) :=
    bool_or' (beq read pair.fst') (beq read pair.snd')
  exact allWithInput (test := fun (q : PairTest) e => !(marks q.2 e.1) || !(marks q.2 e.2))
    (fst encEdges encEdge) (bool_or' (bool_not.comp (mark e.fst')) (bool_not.comp (mark e.snd')))

private theorem scan_poly : ComputableInPolyTime scan encTwo encBool := by
  let head := encPair encTwo encNat
  let p := fst head encNat
  let u := p.snd'
  let v := snd head encNat
  let edges := p.fst'.snd'
  have inner := anyWithInput (test := fun (x : TwoBlocks × Nat) v => allows (x.1.2,x.2,v))
    (fst encTwo encNat).fst'.snd' (allows_poly.comp (edges.prod (u.prod v)))
  exact anyWithInput (test := fun p u => p.1.2.any (fun v => allows (p.2,u,v)))
    (fst (encPair encChoices encChoices) encEdges).fst' inner

theorem tryTwo_poly : ComputableInPolyTime tryTwo (encInstance encNat) (encOption encBool) := by
  let encBlocks := encList encChoices
  let blocks := fst encBlocks encEdges
  let head := listHeadDWithInput (id' (encIn := encBlocks)) (const ([] : List Nat))
  have A := head.comp blocks
  have B := head.comp ((listTail encChoices).comp blocks)
  have shape := decide_eq' ((length_list encChoices).comp blocks) (const 2)
  have answer := scan_poly.comp ((A.prod B).prod (snd encBlocks encEdges))
  apply (shape.ite ((optionSome encBool).comp answer) (const none)).of_enc_eq
  rintro ⟨_ | ⟨A,_ | ⟨B,_ | ⟨C,rest⟩⟩⟩,edges⟩ <;> rfl

def sixCycle : Instance Nat := ([[0,1,2],[3,4,5]],[(0,3),(3,1),(1,4),(4,2),(2,5),(5,0)])

theorem sixCycle_exact : formula sixCycle = capEscape ∧ tryTwo sixCycle = some true ∧
    SemanticMinorityGuards.solve capEscape = none :=
  ⟨rfl,by decide,SemanticMinorityGuards.capEscape_still_fixed.2⟩

def fourBlocks : List (List Nat) := [[0,1,4],[2,3,5],[6,8,9],[7,10,11]]

def threeSquares : Edges :=
  [(0,2),(0,3),(1,2),(1,3),(4,6),(4,7),(5,6),(5,7),(8,10),(8,11),(9,10),(9,11)]

private theorem oneOf {selected : Nat → Bool} (hits : Meets selected fourBlocks)
    (u v w : Nat) (used : [u,v,w] ∈ fourBlocks) :
    selected u = true ∨ selected v = true ∨ selected w = true := by
  obtain ⟨a,inBlock,yes⟩ := hits _ used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inBlock
  rcases inBlock with rfl | rfl | rfl
  · exact Or.inl yes
  · exact Or.inr (Or.inl yes)
  · exact Or.inr (Or.inr yes)

theorem threeSquares_noTransversal : ¬ HasTransversal (fourBlocks,threeSquares) := by
  rintro ⟨s,hits,independent⟩
  have a := oneOf hits 0 1 4 (by decide)
  have b := oneOf hits 2 3 5 (by decide)
  have c := oneOf hits 6 8 9 (by decide)
  have d := oneOf hits 7 10 11 (by decide)
  have middle : s 4 = true ∨ s 5 = true := by
    rcases a with a | a | a
    · exact Or.inr (b.resolve_left (by simp [independent (0,2) (by decide) a]) |>.resolve_left
        (by simp [independent (0,3) (by decide) a]))
    · exact Or.inr (b.resolve_left (by simp [independent (1,2) (by decide) a]) |>.resolve_left
        (by simp [independent (1,3) (by decide) a]))
    · exact Or.inl a
  have noSix : s 6 = false := middle.elim (independent (4,6) (by decide)) (independent (5,6) (by decide))
  have noSeven : s 7 = false := middle.elim (independent (4,7) (by decide)) (independent (5,7) (by decide))
  have third := c.resolve_left (by simp [noSix])
  have fourth := d.resolve_left (by simp [noSeven])
  rcases third with yes | yes
  · simp [independent (8,10) (by decide) yes,independent (8,11) (by decide) yes] at fourth
  · simp [independent (9,10) (by decide) yes,independent (9,11) (by decide) yes] at fourth

theorem threeSquares_exactThree : ∀ B ∈ fourBlocks, B.length = 3 := by decide

private def squareNeighbors (v : Nat) : List Nat := (List.range 12).filter
  (fun w => threeSquares.contains (v,w) || threeSquares.contains (w,v))

theorem threeSquares_degree : TwoNeighbors (fourBlocks,threeSquares) := by
  intro v
  have cover : ∀ w, Adjacent threeSquares v w → w ∈ squareNeighbors v := by
    intro w h
    have wRange : w < 12 := by
      have small : ∀ e ∈ threeSquares, e.1 < 12 ∧ e.2 < 12 := by decide
      exact h.elim (fun used => (small _ used).2) (fun used => (small _ used).1)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr wRange,
      by simpa only [Bool.or_eq_true,List.contains_iff_mem,Adjacent] using h⟩
  refine ⟨squareNeighbors v,?_,cover⟩
  by_cases small : v < 12
  · exact (show ∀ i ∈ List.range 12, (squareNeighbors i).length ≤ 2 from by decide) v (List.mem_range.mpr small)
  · have empty : squareNeighbors v = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w _
      have bounds : ∀ e ∈ threeSquares, e.1 < 12 ∧ e.2 < 12 := by decide
      simp only [Bool.or_eq_true,List.contains_iff_mem]
      intro hit
      exact hit.elim (fun h => small (bounds _ h).1) (fun h => small (bounds _ h).2)
    simp [empty]

theorem threeSquares_bounded : Bounded (fourBlocks,threeSquares) :=
  ⟨fun B used => (threeSquares_exactThree B used).le,by decide,by decide,threeSquares_degree⟩

end CanonicalResidual.ConflictTransversal

#print axioms CanonicalResidual.ConflictTransversal.tryTwo_exact
#print axioms CanonicalResidual.ConflictTransversal.two_blocks_degree
#print axioms CanonicalResidual.ConflictTransversal.tryTwo_poly
#print axioms CanonicalResidual.ConflictTransversal.sixCycle_exact
#print axioms CanonicalResidual.ConflictTransversal.threeSquares_noTransversal
#print axioms CanonicalResidual.ConflictTransversal.threeSquares_bounded
