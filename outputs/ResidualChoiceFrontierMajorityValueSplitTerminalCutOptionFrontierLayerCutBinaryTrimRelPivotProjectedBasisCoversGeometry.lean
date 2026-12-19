import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBasisCovers
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasisOrderGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BasisCovers

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open BoardBasis

set_option maxHeartbeats 760000

private theorem doubleton {c : Row} {l r : Lit} (small : c.length ≤ 2)
    (lIn : l ∈ c) (rIn : r ∈ c) (apart : l ≠ r) :
    ∀ m ∈ c, m = l ∨ m = r := by
  intro m mIn
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · simp at lIn
  · simp only [List.mem_singleton] at lIn rIn
    exact (apart (lIn.trans rIn.symm)).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at lIn rIn mIn
    rcases lIn with a | a <;> rcases rIn with b | b
    · exact (apart (a.trans b.symm)).elim
    · rw [a,b]
      exact mIn
    · rw [a,b]
      exact mIn.symm
    · exact (apart (a.trans b.symm)).elim
  · simp at small

private theorem geometry_iff {f : CNF Nat} (width : BinaryBasis.Binary f) {x y : Nat}
    (apart : x ≠ y) :
    (∃ c ∈ f,(x,y,y) ∈ MixedRegion.edges c) ↔
      ∃ l r : Lit, l.1 = x ∧ r.1 = y ∧ f.Implies l r := by
  constructor
  · rintro ⟨c,listed,edge⟩
    obtain ⟨l,lIn,pairs⟩ := List.mem_flatMap.mp edge
    obtain ⟨r,rIn,form⟩ := List.mem_map.mp pairs
    have head : l.1 = x := congrArg Prod.fst form
    have last : r.1 = y := congrArg (fun t : SignedSharing.Triple => t.2.1) form
    have distinct : l ≠ r := fun eq => apart (head.symm.trans ((congrArg Prod.fst eq).trans last))
    have twice : l.negate.negate = l := by rcases l with ⟨v,b⟩; cases b <;> rfl
    exact ⟨l.negate,r,head,last,c,listed,twice.symm ▸ lIn,rIn,
      by simpa only [twice] using doubleton (width c listed) lIn rIn distinct⟩
  · rintro ⟨l,r,head,last,c,listed,lIn,rIn,_⟩
    exact ⟨c,listed,List.mem_flatMap.mpr
      ⟨l.negate,lIn,List.mem_map.mpr ⟨r,rIn,by change (l.1,r.1,r.1) = (x,y,y); rw [head,last]⟩⟩⟩

theorem equivalent_bases_same_cross_links {f g : CNF Nat} (widthF : BinaryBasis.Binary f)
    (widthG : BinaryBasis.Binary g) (free : Free f) (anti : Antisymmetric f)
    (models : ∀ a, f.eval a = true ↔ g.eval a = true)
    (rows : SignedSharing.Form) {x y : Nat} (apart : x ≠ y) :
    (x,y,y) ∈ MixedRegion.geometry (BinaryBasis.reduce f,rows) ↔
      (x,y,y) ∈ MixedRegion.geometry (BinaryBasis.reduce g,rows) := by
  have smallF : BinaryBasis.Binary (BinaryBasis.reduce f) :=
    fun c h => widthF c ((BinaryBasis.reduce_sublist f).subset h)
  have smallG : BinaryBasis.Binary (BinaryBasis.reduce g) :=
    fun c h => widthG c ((BinaryBasis.reduce_sublist g).subset h)
  simp only [MixedRegion.geometry,List.mem_append,List.mem_flatMap,geometry_iff smallF apart,geometry_iff smallG apart]
  apply or_congr_right
  constructor
  · rintro ⟨l,r,h,k,arc⟩
    have diff : l ≠ r := fun eq => apart (h.symm.trans ((congrArg Prod.fst eq).trans k))
    exact ⟨l,r,h,k,(equivalent_bases_same_arcs widthF widthG free anti models diff).mp arc⟩
  · rintro ⟨l,r,h,k,arc⟩
    have diff : l ≠ r := fun eq => apart (h.symm.trans ((congrArg Prod.fst eq).trans k))
    exact ⟨l,r,h,k,(equivalent_bases_same_arcs widthF widthG free anti models diff).mpr arc⟩

private theorem dense_monotone (a : Nat → Bool)
    (monotone : ∀ x y : Nat, x ≤ y → a x = true → a y = true) :
    Fixture.dense.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c seen
  obtain ⟨x,_,body⟩ := List.mem_flatMap.mp seen
  obtain ⟨y,passed,rfl⟩ := List.mem_map.mp body
  have forward : x < y := of_decide_eq_true (List.mem_filter.mp passed).2
  change (OrderEffect.arc x y).eval a = true
  exact (OrderEffect.arc_eval a x y).mpr (monotone x y forward.le)

theorem directed_chain_is_free : Free Fixture.dense := by
  intro l
  exact ⟨fun _ => l.2,dense_monotone _ (fun _ _ _ yes => yes),rfl⟩

theorem directed_chain_is_antisymmetric : Antisymmetric Fixture.dense := by
  rintro ⟨x,b⟩ ⟨y,c⟩ forward reverse
  have equal (a : Nat → Bool) (model : Fixture.dense.eval a = true) :
      Literal.eval a (x,b) = Literal.eval a (y,c) :=
    Bool.eq_iff_iff.mpr ⟨forward a model,reverse a model⟩
  have pol : b = c := by
    have t := equal (fun _ => true) (dense_monotone _ (fun _ _ _ yes => yes))
    cases b <;> cases c <;> simp_all [Literal.eval]
  subst c
  by_cases same : x = y
  · rw [same]
  · let k := max x y
    let a : Nat → Bool := fun v => Decidable.decide (k ≤ v)
    have model : Fixture.dense.eval a = true := dense_monotone _ (fun u v order on =>
      decide_eq_true ((of_decide_eq_true on : k ≤ u).trans order))
    have t := equal a model
    rcases Nat.lt_or_gt_of_ne same with less | greater
    · have lo : a x = false := by simp [a,k,max_eq_right less.le,not_le.mpr less]
      have hi : a y = true := by simp [a,k,max_eq_right less.le]
      cases b <;> simp [Literal.eval,lo,hi] at t
    · have lo : a y = false := by simp [a,k,max_eq_left greater.le,not_le.mpr greater]
      have hi : a x = true := by simp [a,k,max_eq_left greater.le]
      cases b <;> simp [Literal.eval,lo,hi] at t

theorem directed_cycle_is_free : Free OrderEffect.grouped := by
  intro l
  refine ⟨fun _ => l.2,(OrderEffect.grouped_exact ..).mpr ?_,rfl⟩
  intro x _
  rfl

theorem directed_cycle_is_not_antisymmetric : ¬ Antisymmetric OrderEffect.grouped := by
  intro order
  have one : GuardAnchorOrder.Precedes OrderEffect.grouped (0,true) (1,true) := by
    intro a model on
    have eq := (OrderEffect.grouped_exact ..).mp model 1 (by decide)
    simpa [Literal.eval,eq] using on
  have zero : GuardAnchorOrder.Precedes OrderEffect.grouped (1,true) (0,true) := by
    intro a model on
    have eq := (OrderEffect.grouped_exact ..).mp model 1 (by decide)
    simpa [Literal.eval,eq] using on
  exact (by decide : ¬ ((0,true) : Lit) = (1,true)) (order one zero)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BasisCovers
