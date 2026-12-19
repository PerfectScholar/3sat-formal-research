import ResidualWidePairFeedbackBoundary

/-! Recognize the four-block construction by its reserved binary names.
A certified image can enter the surviving backend directly. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open PooledUnits.TriangleFree.Padding (Shape)
open PooledUnits.TriangleFree.Encoding (shapeCheck shapeCheck_exact shapeCheck_poly)

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

def sourceRow (r : Clause Nat) : Bool := r.all fun l => l.1 % 32 == 0

def decode (f : CNF Nat) : CNF Nat := CNF.relabel (fun v => v / 32) (f.filter sourceRow)

theorem decode_pad (f : CNF Nat) : decode (pad f) = f := by
  have main : (f.relabel home).filter sourceRow = f.relabel home := by
    apply List.filter_eq_self.mpr
    intro r row
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp row
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨⟨v,b⟩,used,rfl⟩ := List.mem_map.mp hl
    have zero : home v % 32 = 0 := by unfold home; omega
    exact beq_iff_eq.mpr zero
  have other : padding.filter sourceRow = [] := by decide +kernel
  have rowDecode (r : Clause Nat) : (r.relabel home).relabel (fun v => v / 32) = r := by
    unfold Clause.relabel
    rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left
    rintro ⟨v,b⟩ _
    have tag : home v / 32 = v := by unfold home; omega
    simp [tag]
  unfold decode pad
  rw [List.filter_append,main,other,List.append_nil]
  unfold CNF.relabel
  rw [List.map_map]
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r _
  exact rowDecode r

def sourceShapeCheck (f : CNF Nat) : Bool := f.isEmpty || shapeCheck f

theorem sourceShapeCheck_exact (f : CNF Nat) : sourceShapeCheck f = true ↔ Shape f := by
  rw [sourceShapeCheck,Bool.or_eq_true,List.isEmpty_iff,shapeCheck_exact]
  constructor
  · rintro (rfl | ⟨shape,_⟩)
    · exact ⟨⟨by simp,by simp⟩,by simp [PooledUnits.TriangleFree.NoTriangle]⟩
    · exact shape
  · intro shape
    by_cases none : f = []
    · exact .inl none
    · exact .inr ⟨shape,none⟩

def recognizes (f : CNF Nat) : Bool :=
  let g := decode f
  sourceShapeCheck g && (f == pad g)

theorem recognizes_exact (f : CNF Nat) :
    recognizes f = true ↔ Shape (decode f) ∧ f = pad (decode f) := by
  simp [recognizes,Bool.and_eq_true,sourceShapeCheck_exact]

theorem recognizes_pad {f : CNF Nat} (shape : Shape f) : recognizes (pad f) = true := by
  rw [recognizes_exact,decode_pad]
  exact ⟨shape,rfl⟩

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if recognizes f then TwoWideBinaryClosure.Prior.decideCNF k cap f
  else MatchingFrame.decideCNF k cap f

theorem decideCNF_agrees (k cap : Nat) (f : CNF Nat) :
    decideCNF k cap f = IndexedProbing.Closure.decideCNF k cap f := by
  unfold decideCNF
  split
  · rename_i yes
    obtain ⟨shape,form⟩ := (recognizes_exact f).mp yes
    calc
      TwoWideBinaryClosure.Prior.decideCNF k cap f =
        TwoWideBinaryClosure.Prior.decideCNF k cap (pad (decode f)) := congrArg _ form
      _ = IndexedProbing.Closure.decideCNF k cap (pad (decode f)) :=
        (pad_portfolio_eq_prior shape k cap).symm
      _ = IndexedProbing.Closure.decideCNF k cap f := congrArg _ form.symm
  · exact MatchingFrame.decideCNF_agrees k cap f

private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev L := BatchBinary.encLit

theorem pad_poly : ComputableInPolyTime pad C C :=
  listAppend' (CNF.computableInPolyTime_relabel (binary_mul' (const 32) id')) (const padding)

theorem decode_poly : ComputableInPolyTime decode C C := by
  let atom := snd R L
  have tag : ComputableInPolyTime sourceRow R encBool :=
    allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.1 % 32 == 0) id'
      (beq (binary_mod' atom.fst' (const 32)) (const 0))
  exact (CNF.computableInPolyTime_relabel (binary_div' id' (const 32))).comp (filter tag)

theorem recognizes_poly : ComputableInPolyTime recognizes C encBool := by
  have empty : ComputableInPolyTime (fun g : CNF Nat => g.isEmpty) C encBool := listIsEmpty (encA := R) (encL := C)
  exact bool_and' ((bool_or' empty shapeCheck_poly).comp decode_poly)
    (beq id' (pad_poly.comp decode_poly))

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C (encOption encBool) :=
  recognizes_poly.ite (TwoWideBinaryClosure.Prior.decideCNF_poly k cap) (MatchingFrame.decideCNF_poly k cap)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

