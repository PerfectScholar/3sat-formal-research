import ResidualAffineBoundarySyndromeGuardPathChoiceColourFixed
import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color key key_eq exterior outside_thin)
open ColourApexFold (Graph adjacent adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (viable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (compatible extend extend_exact pairwise_extend)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1450000
set_option maxRecDepth 4400

private theorem reach_colours {g : Graph} (free : Loopless g) (u v : Nat) (c d : Color) :
    compatible (build (exterior g)) (lit u c) (lit v d) = true ↔ adjacent g u v = false ∨ c ≠ d := by
  let o := build (exterior g)
  have left : checkPins o [lit u c,lit u c] = true :=
    (pins_pair free u u c c).mpr (Or.inl (no_loop free u))
  have right : checkPins o [lit v d,lit v d] = true :=
    (pins_pair free v v d d).mpr (Or.inl (no_loop free v))
  have lc : compatible o (lit u c) (lit u c) = true := by
    have h := (Bool.and_eq_true_iff.mp left).2
    exact List.all_eq_true.mp (List.all_eq_true.mp h _ (by simp)) _ (by simp)
  have old : viable (exterior g) [lit v d] = true := by
    rw [← pairwise_extend (outside_thin g)]
    simpa [checkPins] using right
  constructor
  · intro cross
    change compatible o (lit u c) (lit v d) = true at cross
    have sampled : extend o (lit u c) [lit v d] = true := by simp [extend,lc,cross]
    change extend (build (exterior g)) (lit u c) [lit v d] = true at sampled
    rw [extend_exact (outside_thin g) old,← pairwise_extend (outside_thin g)] at sampled
    exact (pins_pair free u v c d).mp sampled
  · intro ok
    have accepted := (pins_pair free u v c d).mpr ok
    exact List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 _ (by simp)) _ (by simp)

private theorem row_inj {u v : Nat} (same : row u = row v) : u = v := by
  have found : lit u 0 ∈ row v := same ▸ List.mem_map_of_mem (List.mem_finRange 0)
  obtain ⟨c,_,seen⟩ := List.mem_map.mp found
  exact (key_eq.mp (congrArg Prod.fst seen)).1.symm

theorem dominance_fixed {g : Graph} (free : Loopless g) (minimum : Dense g) :
    ChoiceDominance.step (build (exterior g)) (rows g) = none := by
  let o := build (exterior g)
  have none : ChoiceDominance.deletion o (rows g) = none := by
    cases deletion : ChoiceDominance.deletion o (rows g) with
    | none => rfl
    | some hit =>
      rcases hit with ⟨r,old⟩
      obtain ⟨listed,hOld,fresh,hFresh,yes⟩ := ChoiceDominance.deletion_spec deletion
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp listed
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hOld
      obtain ⟨found,freshNe⟩ := List.mem_filter.mp hFresh
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp found
      have diffCD : c ≠ d := fun eq => (bne_iff_ne.mp freshNe) (congrArg (lit u) eq.symm)
      have uListed := List.mem_dedup.mp hu
      have notNil : neighbours g u ≠ [] := by
        intro nil
        have count : 4 ≤ (neighbours g u).length := minimum u uListed
        simp [nil] at count
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ notNil
      obtain ⟨vListed,vu,edge⟩ := mem_neighbours.mp hv
      have rowDifferent : row v ≠ row u := fun eq => vu (row_inj eq)
      have crossRow : row v ∈ (rows g).filter (· != row u) :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_dedup.mpr vListed),bne_iff_ne.mpr rowDifferent⟩
      have pin : lit v d ∈ ChoiceDominance.watch (rows g) (row u) :=
        List.mem_flatten.mpr ⟨row v,crossRow,List.mem_map_of_mem (List.mem_finRange d)⟩
      have before : compatible o (lit u c) (lit v d) = true :=
        (reach_colours free _ _ _ _).mpr (Or.inr diffCD)
      have after := (ChoiceDominance.transfers_iff.mp yes).2 _ pin before
      have impossible := (reach_colours free _ _ _ _).mp after
      simp [edge] at impossible
  change (ChoiceDominance.deletion o (rows g)).map _ = Option.none
  rw [none,Option.map_none]

theorem raw_declines {g : Graph} (free : ShortCycleFree g) (minimum : Dense g) (nonempty : g.1 ≠ []) :
    ChoiceCoherent.attempt (raw g) = none := by
  have split := raw_parts g
  have fixed := ChoiceDominance.close_of_fixed (dominance_fixed free.noLoop minimum)
  have live := binary_live g
  simp only [ChoiceCoherent.attempt,split.1,split.2,fixed,ChoiceCoherent.decideDomains,live,ite_true]
  exact board_declines free minimum nonempty

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
