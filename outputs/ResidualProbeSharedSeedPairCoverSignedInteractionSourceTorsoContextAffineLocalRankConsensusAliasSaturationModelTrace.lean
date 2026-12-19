import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation

/-! Models lift unchanged through the actual unit-and-alias trace. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 500000
attribute [local irreducible] close next learn Alias.find

private theorem pins_already_set {a : Nat → Bool} (pins : Pins)
    (fixed : ∀ l ∈ pins, a l.1 = l.2) : CNF.applyAssignList pins a = a := by
  induction pins with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.applyAssignList_cons,ih (fun p hp => fixed p (List.mem_cons_of_mem _ hp)),
      ← fixed l List.mem_cons_self,Function.update_eq_self]

private theorem units_compatible {a : Nat → Bool} {pins : Pins}
    (fixed : ∀ l ∈ pins, a l.1 = l.2) : FloodClosure.collision pins = false := by
  apply Bool.eq_false_iff.mpr
  intro conflict
  obtain ⟨l,hl,opposite⟩ := List.any_eq_true.mp conflict
  have impossible := (fixed l hl).symm.trans (fixed (l.1,!l.2) (List.contains_iff_mem.mp opposite))
  change l.2 = !l.2 at impossible
  cases bit : l.2 <;> rw [bit] at impossible <;> cases impossible

theorem compact_preserves_model {b : Batch} {a : Nat → Bool}
    (ready : Ready b) (model : Model b a) : Model (compact b) a := by
  have fixed : ∀ l ∈ learn b, a l.1 = l.2 := fun _ hl => learns_only_fixed model hl
  have safe := units_compatible fixed
  by_cases empty : (learn b).isEmpty = true
  · simpa only [compact,safe,empty,Bool.false_eq_true,ite_false,ite_true] using model
  · have same : compact b = Consensus.restrict b (learn b) := by simp [compact,safe,empty]
    rw [same]
    apply (restrict_model ready safe a).mpr
    rwa [pins_already_set (learn b) fixed]

private theorem substitution_already_set {p : Link} {a : Nat → Bool} (fixed : Holds p a) :
    SignedPropagationSubstitution.restore (substitution p) a = a := by
  funext v
  by_cases hit : v = p.1
  · subst v
    simpa [Holds,SignedPropagationSubstitution.restore,substitution] using fixed.symm
  · simp [SignedPropagationSubstitution.restore,substitution,SignedPropagationSubstitution.signedValue,hit]

theorem next_preserves_model {b after : Batch} {a : Nat → Bool}
    (ready : Ready b) (go : next b = some after) (model : Model b a) : Model after a := by
  by_cases quiet : learn b = []
  · rw [next_empty quiet] at go
    obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨below,eq⟩ := find_sound ready.1 chosen
    apply (merge_model ready (Nat.ne_of_lt below) a).mpr
    rwa [substitution_already_set (eq a model)]
  · have same : compact b = after := Option.some.inj ((next_compact quiet).symm.trans go)
    exact same ▸ compact_preserves_model ready model

theorem next_names_subset {b after : Batch} (go : next b = some after) :
    Closure.names after ⊆ Closure.names b := by
  by_cases quiet : learn b = []
  · rw [next_empty quiet] at go
    obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp go
    exact merge_names_subset (find_names chosen).2
  · obtain rfl := Option.some.inj ((next_compact quiet).symm.trans go)
    by_cases conflict : FloodClosure.collision (learn b) = true
    · simp [compact,conflict,Closure.names]
    · have live : (learn b).isEmpty = false :=
        Bool.eq_false_iff.mpr fun empty => quiet (List.isEmpty_iff.mp empty)
      simpa only [compact,ite_eq_right conflict,live,Bool.false_eq_true,ite_false] using
        (Closure.restrict_names_sublist b (learn b)).subset

theorem tick_preserves_model {s : State} {a : Nat → Bool} (ready : Ready s.2) (model : Model s.2 a) :
    Ready (tick s).2 ∧ Model (tick s).2 a := by
  rcases s with ⟨halted,b⟩
  cases halted
  · cases go : next b with
    | none => simpa [tick,go] using ⟨ready,model⟩
    | some after =>
      simpa [tick,go] using ⟨(next_spec ready go).1,next_preserves_model ready go model⟩
  · exact ⟨ready,model⟩

theorem tick_names_subset (s : State) : Closure.names (tick s).2 ⊆ Closure.names s.2 := by
  rcases s with ⟨halted,b⟩
  cases halted
  · cases go : next b with
    | none => simp [tick,go]
    | some after => simpa [tick,go] using next_names_subset go
  · exact fun _ used => used

theorem iterate_names_subset (s : State) (count : Nat) :
    Closure.names (tick^[count] s).2 ⊆ Closure.names s.2 := by
  induction count with
  | zero => exact fun _ used => used
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ used => ih (tick_names_subset _ used)

theorem iterate_preserves_model {s : State} {a : Nat → Bool}
    (ready : Ready s.2) (model : Model s.2 a) (count : Nat) :
    Ready (tick^[count] s).2 ∧ Model (tick^[count] s).2 a := by
  induction count with
  | zero => exact ⟨ready,model⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tick_preserves_model ih.1 ih.2

theorem close_preserves_model {b : Batch} {a : Nat → Bool}
    (ready : Ready b) (model : Model b a) : Model (close b) a := by
  unfold close
  exact (iterate_preserves_model (s := (false,b)) ready model _).2

theorem fixed_no_exterior_alias {b : Batch} (closed : next b = none) {p : Link}
    (upper : p.1 ∈ Closure.names b) (lower : p.2.1 ∈ Closure.names b)
    (ordered : p.2.1 < p.1) : entails b.1 p = false := by
  have stopped := ((next_none b).mp closed).2
  have none :
      (pairs (Closure.names b).dedup).find? (conditional b) = none := by
    cases early : (localPairs b).find? (seenDirect b) with
    | none => simpa only [Alias.find,early,Option.orElse_none] using stopped
    | some known => simp [Alias.find,early] at stopped
  have candidate : p ∈ pairs (Closure.names b).dedup := by
    apply List.mem_flatMap.mpr
    refine ⟨p.1,List.mem_dedup.mpr upper,List.mem_flatMap.mpr ⟨p.2.1,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨List.mem_dedup.mpr lower,decide_eq_true ordered⟩
    · rcases p with ⟨u,v,flip⟩
      cases flip <;> simp
  have denied := List.find?_eq_none.mp none p candidate
  exact Bool.eq_false_iff.mpr (fun hit =>
    denied (by simp only [conditional,hit,Bool.true_or]))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
