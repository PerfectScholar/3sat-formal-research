import ResidualInterfaceCopies
import ResidualTripleBridgeNative

namespace CanonicalResidual.InterfaceSplit

open Finset Cslib.Logic.PL Phase CoverageJoin

private def bridgeRows : Key := {bridge,bridgeTwo,bridgeThree}

private theorem triple_splice (f : Key) :
    let b := SplitSigns.split f
    let L := (vars b).map even
    let R := (vars b).map odd
    assembly b bridgeRows even odd = triple b ∧ Disjoint L R ∧ vars bridgeRows ⊆ L ∪ R ∧
      (∀ row ∈ bridgeRows, ¬ Obligation.names row ⊆ L ∧ ¬ Obligation.names row ⊆ R) ∧
      (∀ row ∈ bridgeRows, ¬ Disjoint row (SplitSigns.phase.map (litMap even) ∪ SplitSigns.phase.map (litMap odd))) ∧
      (∀ row ∈ bridgeRows, (even 9,true) ∉ row) := by
  let b := SplitSigns.split f
  let L := (vars b).map even
  let R := (vars b).map odd
  have apart : Disjoint L R := even_odd_disjoint b
  have contained : vars bridgeRows ⊆ L ∪ R := by
    intro v seen
    have near := (show ∀ w ∈ vars bridgeRows, w < 36 by decide) v seen
    have small : v/2 < 18 := by omega
    by_cases zero : v % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v/2,split_live f small,by change 2*(v/2)=v; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v/2,split_live f small,by change 2*(v/2)+1=v; omega⟩)
  have crossing : ∀ row ∈ bridgeRows, ¬ Obligation.names row ⊆ L ∧ ¬ Obligation.names row ⊆ R := by
    intro row known
    have witnesses : ∀ r ∈ bridgeRows, ∃ i j : Fin 18, (even i.val,true) ∈ r ∧ (odd j.val,true) ∈ r := by decide
    obtain ⟨i,j,evenLit,oddLit⟩ := witnesses row known
    have l : even i.val ∈ L := Finset.mem_map.mpr ⟨i.val,split_live f i.isLt,rfl⟩
    have r : odd j.val ∈ R := Finset.mem_map.mpr ⟨j.val,split_live f j.isLt,rfl⟩
    exact ⟨fun pure => Finset.disjoint_left.mp apart (pure (Obligation.mem_names.mpr ⟨true,oddLit⟩)) r,
      fun pure => Finset.disjoint_left.mp apart l (pure (Obligation.mem_names.mpr ⟨true,evenLit⟩))⟩
  have covered : ∀ row ∈ bridgeRows, ¬ Disjoint row
      (SplitSigns.phase.map (litMap even) ∪ SplitSigns.phase.map (litMap odd)) := by decide
  have clean : ∀ row ∈ bridgeRows, (even 9,true) ∉ row := by decide
  have same : assembly b bridgeRows even odd = triple b := by
    ext r
    simp only [assembly,bridgeRows,triple,double,joined,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  exact ⟨same,apart,contained,crossing,covered,clean⟩

theorem triple_geometry (f : Key) :
    let b := SplitSigns.split f
    let full := triple b
    let L := (vars b).map even
    let R := (vars b).map odd
    vars full = L ∪ R ∧ (vars full \ L) = R ∧ localKey full L = rename even b ∧
      localKey full R = rename odd b ∧ cone full 0 18 true = L := by
  let b := SplitSigns.split f
  let L := (vars b).map even
  let R := (vars b).map odd
  let full := triple b
  change vars full = L ∪ R ∧ (vars full \ L) = R ∧ localKey full L = rename even b ∧
    localKey full R = rename odd b ∧ cone full 0 18 true = L
  obtain ⟨same,apart,contained,crossing,_,clean⟩ := triple_splice f
  change assembly b bridgeRows even odd = full at same
  rw [← same]
  exact copy_geometry f bridgeRows even odd apart contained crossing clean

theorem triple_interface (f : Key) :
    let full := triple (SplitSigns.split f)
    ∃ g h, trial 8 full (cone full 0 18 true) = some (g,h) ∧
      g ⊆ rename even (Grids.sourceRows f) ∧ h ⊆ rename odd (Grids.sourceRows f) ∧
      (choose 8 full).isSome := by
  let b := SplitSigns.split f
  obtain ⟨same,apart,contained,crossing,covered,clean⟩ := triple_splice f
  change assembly b bridgeRows even odd = triple b at same
  obtain ⟨g,h,found,gs,hs,chosen⟩ := recognized_copies f bridgeRows even odd apart contained crossing covered clean
  change trial 8 (assembly b bridgeRows even odd) (cone (assembly b bridgeRows even odd) 0 18 true) = some (g,h) at found
  change (choose 8 (assembly b bridgeRows even odd)).isSome at chosen
  rw [same] at found chosen
  exact ⟨g,h,found,gs,hs,chosen⟩

theorem native_triple_interface (f : CNF Nat) :
    (choose 8 (encode (Obligation.preprocess (nativeTriple f)))).isSome := by
  rw [nativeTriple_preprocess,nativeTriple_encode]
  obtain ⟨g,h,_,_,_,found⟩ := triple_interface (encode (SupportBlindReduction.reduceThreeSAT f))
  exact found

theorem triple_cross_hits (f : Key) :
    let b := SplitSigns.split f
    CrossCovered (triple b) ((vars b).map even) (SplitSigns.phase.map (litMap even)) (SplitSigns.phase.map (litMap odd)) := by
  let b := SplitSigns.split f
  let full := triple b
  let L := (vars b).map even
  obtain ⟨same,_,_,_,covered,_⟩ := triple_splice f
  obtain ⟨_,side,l,r,_⟩ := triple_geometry f
  change CrossCovered full L (SplitSigns.phase.map (litMap even)) (SplitSigns.phase.map (litMap odd))
  intro row seen
  change row ∈ full \ (localKey full L ∪ localKey full (vars full \ L)) at seen
  obtain ⟨member,notLocal⟩ := Finset.mem_sdiff.mp seen
  change localKey full L = rename even b at l
  change localKey full ((vars b).map odd) = rename odd b at r
  change vars full \ L = (vars b).map odd at side
  rw [side,l,r] at notLocal
  change assembly b bridgeRows even odd = full at same
  rw [← same] at member
  rcases Finset.mem_union.mp member with left | tail
  · exact (notLocal (Finset.mem_union_left _ left)).elim
  · rcases Finset.mem_union.mp tail with right | cross
    · exact (notLocal (Finset.mem_union_right _ right)).elim
    · exact covered row cross

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.triple_interface
#print axioms CanonicalResidual.InterfaceSplit.native_triple_interface
