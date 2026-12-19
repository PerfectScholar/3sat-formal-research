import ResidualAffineBoundarySyndromeGuardPathChoiceFusionNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domain Domains)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1150000
set_option maxRecDepth 4200

theorem profiles_eq_iff {o : Oracle} {context : Domain} {p q : Clause Nat} :
    profile o context p = profile o context q ↔
      ∀ r ∈ context, checkPins o (p ++ r) = checkPins o (q ++ r) := by
  constructor
  · intro eq r hr
    exact Bool.eq_iff_iff.mpr ⟨profile_transport eq hr,profile_transport eq.symm hr⟩
  · exact List.filter_congr

private theorem lookup_length {rs : List Record} {key : Domain} (seen : key ∈ rs.map Prod.fst) :
    (lookup rs key).length = 1 := by
  cases h : rs.find? (fun r => r.1 == key) with
  | none =>
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp seen
    exact False.elim (List.find?_eq_none.mp h r hr (beq_iff_eq.mpr eq))
  | some r => simp [lookup,h]

theorem choose_length (o : Oracle) (context joined : Domain) :
    (choose (decorated o context joined)).length = ((joined.map (profile o context)).dedup).length := by
  let rs := decorated o context joined
  let keys := (rs.map Prod.fst).dedup
  have counts : (keys.map (fun key => (lookup rs key).length)) = keys.map (fun _ => 1) := by
    apply List.map_congr_left
    intro key used
    exact lookup_length (List.mem_dedup.mp used)
  calc
    (choose (decorated o context joined)).length = (keys.map (fun key => (lookup rs key).length)).sum := by
      exact List.length_flatMap ..
    _ = keys.length := by rw [counts]; simp
    _ = ((joined.map (profile o context)).dedup).length := by simp [keys,rs,decorated,List.map_map,Function.comp_def]

theorem choose_minimal {o : Oracle} {context joined reps : Domain}
    (covers : ∀ p ∈ joined, ∃ q ∈ reps, profile o context p = profile o context q) :
    (choose (decorated o context joined)).length ≤ reps.length := by
  let keys := (joined.map (profile o context)).dedup
  have subset : keys ⊆ reps.map (profile o context) := by
    intro key used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨q,hq,eq⟩ := covers p hp
    exact List.mem_map.mpr ⟨q,hq,eq.symm⟩
  rw [choose_length]
  simpa only [List.length_map] using (List.nodup_dedup (joined.map (profile o context))).length_le_of_subset subset

private theorem narrowed_board (n : Nat) (p : PairCompatibility.Loop) :
    ((PairCompatibility.tick^[n] p).2.1).length ≤ p.2.1.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (PairCompatibility.tick_sublist _).1.length_le.trans ih

private theorem inspect_small {s : PairCompatibility.Board} (small : s.1.length ≤ 3) :
    (PairCompatibility.inspect (PairCompatibility.close s)).isSome = true := by
  cases h : PairCompatibility.inspect (PairCompatibility.close s) with
  | some val => rfl
  | none =>
    obtain ⟨nonempty,_,obstruct⟩ := PairCompatibility.unknown_core h
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    have neighbors := obstruct v hv
    have proper : (PairCompatibility.others (PairCompatibility.close s) v).length <
        (PairCompatibility.close s).1.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨v,hv,by simp⟩
    have sub : (PairCompatibility.neighbors (PairCompatibility.close s) v).length ≤
        (PairCompatibility.others (PairCompatibility.close s) v).length := List.length_filter_le ..
    have count : (PairCompatibility.close s).1.length ≤ 3 :=
      (narrowed_board (s.1.length + 1) (false,s)).trans small
    omega

theorem finish_total_three {o : Oracle} {ds : Domains}
    (few : (close o ds).length ≤ 3) : (finish o ds).isSome = true := by
  unfold finish PairCompatibility.decideDomains
  split
  · apply inspect_small
    simpa [PairCompatibility.prepare,PairCompatibility.vertices] using few
  · rfl

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion
