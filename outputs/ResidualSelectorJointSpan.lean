import ResidualSelectorJointProjection

/-! Three admissible assignments generate every affine background assignment when each block has a spare selector. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)

def HasSpare (q : Input) : Prop := ∀ p ∈ q.1.zipIdx, full (flags q.2 p.2) = false

private def fill (mask bits : Bits) : Bits :=
  if !mask.1 then (!(bits.2.1 ^^ bits.2.2),bits.2.1,bits.2.2)
  else if !mask.2.1 then (bits.1,!(bits.1 ^^ bits.2.2),bits.2.2)
  else (bits.1,bits.2.1,!(bits.1 ^^ bits.2.1))

private theorem fill_spec (mask bits : Bits) (spare : full mask = false) :
    let r := fill mask bits
    (((r.1 ^^ r.2.1) ^^ r.2.2) = true) ∧
    (mask.1 = true → r.1 = bits.1) ∧ (mask.2.1 = true → r.2.1 = bits.2.1) ∧
    (mask.2.2 = true → r.2.2 = bits.2.2) := by
  rcases mask with ⟨m,n,p⟩
  rcases bits with ⟨u,v,w⟩
  cases m <;> cases n <;> cases p <;> cases u <;> cases v <;> cases w <;> simp_all [fill,full]

private def allocation (r : Bits) (c : Clause Nat) (side : Bool) : Bits :=
  (r.1 && decide ((pickLiteral c 0).2 = side),
   r.2.1 && decide ((pickLiteral c 1).2 = side),
   r.2.2 && decide ((pickLiteral c 2).2 = side))

private def sideModel (q : Input) (a : Assignment) (side : Bool) : Assignment :=
  selectName (fun _ => side) fun i => fill (flags q.2 i) (allocation (read a i) (q.1.getD i []) side)

private theorem side_spec (q : Input) (a : Assignment) (side : Bool) {p : Clause Nat × Nat}
    (hp : p ∈ q.1.zipIdx) (spare : HasSpare q) :
    let mask := flags q.2 p.2
    let r := read (sideModel q a side) p.2
    let data := allocation (read a p.2) p.1 side
    (((r.1 ^^ r.2.1) ^^ r.2.2) = true) ∧
    (mask.1 = true → r.1 = data.1) ∧ (mask.2.1 = true → r.2.1 = data.2.1) ∧
    (mask.2.2 = true → r.2.2 = data.2.2) := by
  dsimp only
  have get := List.mem_zipIdx' hp
  have clause : q.1.getD p.2 [] = p.1 := (List.getD_eq_getElem _ _ get.1).trans get.2.symm
  have eq : read (sideModel q a side) p.2 = fill (flags q.2 p.2) (allocation (read a p.2) p.1 side) := by
    unfold sideModel
    rw [show read (selectName _ _) p.2 = _ from selectName_selectors _ _ p.2,clause]
  rw [eq]
  exact fill_spec _ _ (spare p hp)

private theorem side_allows (mask side r u : Bool) (l : Literal Nat)
    (rule : mask = true → r = (u && decide (l.2 = side))) (on : r = true) :
    (!mask || l.eval (fun _ => side)) = true := by
  cases h : mask with
  | false => rfl
  | true =>
    have good := (rule h).symm.trans on
    have polarity := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
    simp [Literal.eval,polarity]

private theorem side_holds (q : Input) (a : Assignment) (side : Bool) (spare : HasSpare q) :
    AffineUnitPropagation.Holds (query q) (sideModel q a side) := by
  apply (query_exact q _).mpr
  intro p hp
  have eq : sideModel q a side ∘ original = fun _ => side := selectName_original _ _
  rw [eq]
  obtain ⟨parity,u,v,w⟩ := side_spec q a side hp spare
  exact ⟨parity,side_allows _ _ _ _ _ u,side_allows _ _ _ _ _ v,side_allows _ _ _ _ _ w⟩

private theorem allocation_cancels (bit polarity : Bool) :
    bit + (bit && decide (polarity = false)) + (bit && decide (polarity = true)) = false := by
  cases bit <;> cases polarity <;> decide

private theorem zero_allows (mask r : Bool) (a : Assignment) (l : Literal Nat)
    (reset : mask = true → r = false) (on : r = true) : (!mask || l.eval a) = true := by
  cases h : mask with
  | false => rfl
  | true => exact Bool.noConfusion (on.symm.trans (reset h))

theorem spare_three_models (q : Input) (spare : HasSpare q) {a : Assignment} (board : (query q).1.Holds a) :
    ∃ b c d : Assignment, AffineUnitPropagation.Holds (query q) b ∧ AffineUnitPropagation.Holds (query q) c ∧
      AffineUnitPropagation.Holds (query q) d ∧ (fun v => b v + c v + d v) = a := by
  let b := sideModel q a false
  let c := sideModel q a true
  let d : Assignment := fun v => a v + b v + c v
  have hb : AffineUnitPropagation.Holds (query q) b := side_holds q a false spare
  have hc : AffineUnitPropagation.Holds (query q) c := side_holds q a true spare
  have hdF : (query q).1.Holds d := AffineWidthTwo.mix3 board hb.1 hc.1
  refine ⟨b,c,d,hb,hc,(query_exact q d).mpr ?_,?_⟩
  · intro p hp
    have rowHere : row p.2 ∈ (query q).1 := List.mem_map_of_mem hp
    have parity := (row_eval d p.2).mp (hdF (row p.2) rowHere)
    obtain ⟨_,b0,b1,b2⟩ := side_spec q a false hp spare
    obtain ⟨_,c0,c1,c2⟩ := side_spec q a true hp spare
    refine ⟨parity,zero_allows _ _ _ _ ?_,zero_allows _ _ _ _ ?_,zero_allows _ _ _ _ ?_⟩
    · intro mark
      change a (selector p.2 0) + (read b p.2).1 + (read c p.2).1 = false
      rw [b0 mark,c0 mark]
      exact allocation_cancels _ _
    · intro mark
      change a (selector p.2 1) + (read b p.2).2.1 + (read c p.2).2.1 = false
      rw [b1 mark,c1 mark]
      exact allocation_cancels _ _
    · intro mark
      change a (selector p.2 2) + (read b p.2).2.2 + (read c p.2).2.2 = false
      rw [b2 mark,c2 mark]
      exact allocation_cancels _ _
  · funext v
    change b v + c v + (a v + b v + c v) = a v
    cases a v <;> cases b v <;> cases c v <;> decide

theorem spare_no_new_affine (q : Input) (spare : HasSpare q) (G : Equations) :
    (∀ a : Assignment, AffineUnitPropagation.Holds (query q) a → G.Holds a) ↔
      ∀ a : Assignment, (query q).1.Holds a → G.Holds a := by
  refine ⟨?_,fun known a h => known a h.1⟩
  intro known a board
  obtain ⟨b,c,d,hb,hc,hd,eq⟩ := spare_three_models q spare board
  exact eq ▸ AffineWidthTwo.mix3 (known b hb) (known c hc) (known d hd)

theorem short_has_spare (q : Input) (short : (query q).2.length < 3) : HasSpare q := by
  have empty : source q = [] := List.eq_nil_of_length_eq_zero (by have sizes := links_budget q; omega)
  intro p hp
  by_contra no
  have completed : full (flags q.2 p.2) = true := Bool.eq_true_of_not_eq_false no
  have mem : p.1 ∈ source q := List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,completed⟩)
  simp [empty] at mem

theorem fewer_than_three_links_no_new_affine (q : Input) (short : (query q).2.length < 3) (G : Equations) :
    (∀ a : Assignment, AffineUnitPropagation.Holds (query q) a → G.Holds a) ↔
      ∀ a : Assignment, (query q).1.Holds a → G.Holds a := spare_no_new_affine q (short_has_spare q short) G

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.spare_three_models
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.spare_no_new_affine
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.fewer_than_three_links_no_new_affine
