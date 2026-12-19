import ResidualColourCrownRecoveryNative
import ResidualColourCrownRecoveryRename
import ResidualWideRelativeColourCrownBarrier

namespace CanonicalResidual.ColourApexFold.CrownRecovery

open CrownLift (lift)
open CrownFrame (frame)

set_option maxHeartbeats 500000

def nonisolated (g : Graph) : List Nat := g.1.dedup.filter fun v => !(neighbours g v).isEmpty

theorem nonisolated_exact {g : Graph} {v : Nat} : v ∈ nonisolated g ↔ active g v := by
  rw [nonisolated,List.mem_filter,List.mem_dedup,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  exact and_congr_right fun _ => exists_congr fun _ => mem_neighbours

theorem recovered_cardinality (g : Graph) {t : Nat} (wide : 2 < t) :
    (compress (lift t (frame g))).1.length = (nonisolated g).length := by
  let chosen := (nonisolated g).map (canonical t g)
  have distinct : chosen.Nodup := ((List.nodup_dedup _).filter _).map_on
    (fun _ hu _ hv eq => canonical_injective wide (nonisolated_exact.mp hu) (nonisolated_exact.mp hv) eq)
  have ret : (compress (lift t (frame g))).1.Nodup := List.nodup_dedup _
  have same : ∀ x,x ∈ (compress (lift t (frame g))).1 ↔ x ∈ chosen := by
    intro x
    rw [recovered_vertices wide]
    change _ ↔ x ∈ (nonisolated g).map (canonical t g)
    simp only [List.mem_map,nonisolated_exact,eq_comm]
  have count := Nat.le_antisymm (ret.length_le_of_subset fun x => (same x).mp)
    (distinct.length_le_of_subset fun x => (same x).mpr)
  simpa only [chosen,List.length_map] using count

theorem lifted_cardinality_lower (g : Graph) {t : Nat} :
    t * (nonisolated g).length ≤ (lift t (frame g)).1.length := by
  let layerAt (u : Nat) := CrownLift.layer t (CrownFrame.tip (u+2))
  let originals := (nonisolated g).flatMap layerAt
  have nd : originals.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun u _ => List.nodup_range.map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2),
      ((List.nodup_dedup _).filter _).imp ?_⟩
    intro u v diff
    apply List.disjoint_left.mpr
    intro x a b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,_,eq⟩ := List.mem_map.mp b
    have same := (Nat.pair_eq_pair.mp eq).1
    unfold CrownFrame.tip at same
    exact diff (by omega)
  have covered : originals ⊆ (lift t (frame g)).1 := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact CrownLift.live_code (CrownFrame.tip_live (CrownFrame.root_in (nonisolated_exact.mp hu).1))
      (List.mem_range.mp hi)
  have count (vs : List Nat) : (vs.flatMap layerAt).length = t * vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      have size : (layerAt v).length = t := by simp [layerAt,CrownLift.layer]
      rw [size,Nat.add_comm]
  have lower := nd.length_le_of_subset covered
  rwa [show originals.length = t * (nonisolated g).length from count _] at lower

theorem recovered_scoped (g : Graph) {t : Nat} (wide : 2 < t) :
    PairQuotient.ScopedEdges (compress (lift t (frame g))) := by
  intro e he
  obtain ⟨u,v,hu,hv,left,right,_⟩ := (recovered_adjacency wide).mp (adjacent_iff.mpr (.inl he))
  exact ⟨(recovered_vertices wide).mpr ⟨u,hu,left⟩,(recovered_vertices wide).mpr ⟨v,hv,right⟩⟩

end CanonicalResidual.ColourApexFold.CrownRecovery

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph Colourable)
open ColourApexFold.CrownRecovery

private abbrev G := encPair (encList encNat) (encList (encPair encNat encNat))

set_option maxHeartbeats 600000

theorem recovered_hard_exact (k : Nat) (f : CNF Nat) :
    Colourable (compress (hardGraph k f)) 3 ↔ f.Satisfiable :=
  (recovered_exact (compactAttack f) (t := k+5) (by omega) 3).trans (compact_attack_exact f)

theorem renamed_hard_exact (e : Nat ↪ Nat) (k : Nat) (f : CNF Nat) :
    Colourable (compress (ColourApexFold.CrownRecovery.rename e (hardGraph k f))) 3 ↔ f.Satisfiable :=
  (renamed_recovery_exact e (compactAttack f) (t := k+5) (by omega) 3).trans (compact_attack_exact f)

theorem recovered_hard_shrink (k : Nat) (f : CNF Nat) :
    (k+5) * (compress (hardGraph k f)).1.length ≤ (hardGraph k f).1.length := by
  change (k+5) * (compress (ColourApexFold.CrownLift.lift (k+5) (ColourApexFold.CrownFrame.frame (compactAttack f)))).1.length ≤ _
  rw [recovered_cardinality (compactAttack f) (by omega)]
  exact lifted_cardinality_lower (compactAttack f)

theorem recovered_hard_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => compress (hardGraph p.1 p.2)) (encPair encUnary encCNF) G :=
  compress_poly.comp hard_graph_poly

theorem recovered_raw_exact (k : Nat) (f : CNF Nat) :
    (CNFInput.encode (compress (hardGraph k f))).Satisfiable ↔ f.Satisfiable :=
  (CNFInput.encode_exact _).trans ((scoped_state_models (recovered_scoped (compactAttack f) (t := k+5)
    (by omega))).trans (recovered_hard_exact k f))

theorem recovered_raw_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => CNFInput.encode (compress (hardGraph p.1 p.2)))
      (encPair encUnary encCNF) encCNF :=
  CNFInput.encode_poly.comp recovered_hard_poly

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
