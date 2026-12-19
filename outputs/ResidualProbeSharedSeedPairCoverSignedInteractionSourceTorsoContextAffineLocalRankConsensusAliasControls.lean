import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAlias

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

open Cslib.Logic.PL
open SourceBackdoor (Names)
open SignedPropagationSubstitution (signedValue)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.SemanticSupport

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

private def word (a b c : Bool) : Pins := [(0,a),(1,b),(2,c)]

private def one : Report :=
  ([0,1,2],
    [word false false false,word false false true,word false true false,word false true true,
      word true false false,word true false true,word true true false,word true true true],
    [word false false true,word false true false,word true false false])

private def bridge (same : Bool) : Report :=
  ([3,4],[[(3,false),(4,false)],[(3,false),(4,true)],[(3,true),(4,false)],[(3,true),(4,true)]],
    if same then [[(3,false),(4,false)],[(3,true),(4,true)]]
    else [[(3,false),(4,false)],[(3,true),(4,false)],[(3,true),(4,true)]])

private def star (h : Nat) : CNF Nat := [[(0,true),(h,true)],[(1,false),(h,true)],[(2,false),(h,true)]]

private def controls (same : Bool) : Mixed :=
  ([⟨[0,1,2],true⟩,⟨[3,4,5],false⟩],
    [[(0,false),(1,false)],[(0,false),(2,false)],[(1,false),(2,false)],
      [(5,false),(3,true)],[(5,false),(3,!same)]] ++ star 3 ++ star 4)

private def sample (same : Bool) : Batch := (star 3 ++ star 4,[bridge same,one])

private def assignments (same : Bool) : List Names :=
  [[0,3,4],[1,3,4],[2,3,4],[0]] ++ if same then [] else [[0,3]]

private def check (b : Batch) (a : Names) : Bool :=
  b.1.eval a.contains && b.2.all fun r => r.2.2.contains (stamp r.1 a.contains)

private theorem checked (same : Bool) : (assignments same).all (check (sample same)) = true := by
  cases same <;> decide +kernel

private theorem checked_model {same : Bool} {a : Names} (inList : a ∈ assignments same) :
    Model (sample same) a.contains := by
  have h := List.all_eq_true.mp (checked same) a inList
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact h

private theorem collected (same : Bool) : collect 1 8 (controls same) = some (sample same) := by
  cases same <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem within {same : Bool} {v : Nat} (h : v ∈ Closure.names (sample same)) : v < 5 := by
  have bound : ∀ t : Bool, (Closure.names (sample t)).all (fun x => Decidable.decide (x < 5)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (bound same) _ h)

private theorem no_units (same : Bool) : learn (sample same) = [] := by
  by_contra nonempty
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
  have ready := (collect_spec (collected same)).1
  let v : Fin 5 := ⟨l.1,within (Closure.learned_names ready hl)⟩
  have enough : ∀ (s : Bool) (v : Fin 5) (b : Bool),
      (assignments s).any (fun a => a.contains v.val == !b) = true := by decide +kernel
  obtain ⟨a,ha,opposite⟩ := List.any_eq_true.mp (enough same v l.2)
  have pinned := learns_only_fixed (checked_model ha) hl
  have diff : a.contains l.1 = !l.2 := beq_iff_eq.mp opposite
  cases l.2 <;> simp_all

private theorem compact_stationary (same : Bool) : compact (sample same) = sample same := by
  simp [compact,no_units,FloodClosure.collision]

private theorem close_stationary (same : Bool) : Closure.close (sample same) = sample same := by
  have quiet : learn (compact (sample same)) = [] := by rw [compact_stationary,no_units]
  exact (Closure.close_of_one_more quiet).trans (compact_stationary same)

theorem linked_hubs_are_unfixed_but_equal :
    learn (sample true) = [] ∧ find (sample true) = some (4,3,false) := by
  exact ⟨no_units true,by decide +kernel⟩

private theorem no_alias : find (sample false) = none := by
  cases found : find (sample false) with
  | none => rfl
  | some p =>
    obtain ⟨u,v⟩ := find_names found
    let boundU : Fin 5 := ⟨p.1,within u⟩
    let boundV : Fin 5 := ⟨p.2.1,within v⟩
    obtain ⟨order,sound⟩ := find_sound (collect_spec (collected false)).1.1 found
    have enough : ∀ (u v : Fin 5) (flip : Bool), v < u →
        (assignments false).any (fun a => a.contains u.val != signedValue (a.contains v.val) flip) = true := by
      decide +kernel
    have separated := enough boundU boundV p.2.2 order
    obtain ⟨a,ha,diff⟩ := List.any_eq_true.mp separated
    have h := sound a.contains (checked_model ha)
    unfold Holds at h
    change (a.contains p.1 != signedValue (a.contains p.2.1) p.2.2) = true at diff
    rw [h] at diff
    simp at diff

theorem every_unmerged_pivot_requires_four (same : Bool) {v : Nat}
    (live : v ∈ CoverEliminate.names (prices (sample same))) :
    (CoverEliminate.boundary (prices (sample same)) v).length = 4 := by
  have all : ∀ tag : Bool, (CoverEliminate.names (prices (sample tag))).all (fun v =>
      Decidable.decide ((CoverEliminate.boundary (prices (sample tag)) v).length = 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all same) v live)

private theorem unmerged_declines (same : Bool) : Tables.decide 1 3 (sample same) = none := by
  have nonbinary : binaryFinish (sample same) = none := by cases same <;> decide +kernel
  have off : CoverEliminate.Order.Interface.schedule 1 3 (CoverEliminate.Scope.erase (prices (sample same))) = none := by
    cases same <;> decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,off]

private def collapsed : Batch :=
  (star 3 ++ star 3,
    [([3,3],[[(3,false),(3,false)],[(3,true),(3,true)]], [[(3,false),(3,false)],[(3,true),(3,true)]]),one])

private theorem collapsed_report : merge (sample true) (4,3,false) = collapsed := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem collapsed_succeeds : Tables.decide 1 3 collapsed = some true := by
  apply beq_iff_eq.mp
  decide +kernel

theorem signed_merge_rescues_unary_fixed_point :
    Closure.attempt 1 8 1 3 (controls true) = none ∧
      attempt 1 8 1 3 (controls true) = some true := by
  simp [Closure.attempt,Closure.decide,Closure.afterFirst,attempt,decide,afterFirst,atClosure,
    withAlias,collected,unmerged_declines,compact_stationary,close_stationary,
    linked_hubs_are_unfixed_but_equal.2,collapsed_report,collapsed_succeeds]

theorem reversing_sign_releases_alias :
    learn (sample false) = [] ∧ find (sample false) = none ∧
      attempt 1 8 1 3 (controls false) = none ∧ Satisfiable (controls false) := by
  refine ⟨no_units false,no_alias,?_,?_⟩
  · simp [attempt,decide,afterFirst,atClosure,withAlias,collected,unmerged_declines,
      compact_stationary,close_stationary,no_alias]
  · exact (collect_spec (collected false)).2.mp ⟨([0,3,4] : Names).contains,
      checked_model (by decide +kernel : ([0,3,4] : Names) ∈ assignments false)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

