import ResidualContextGroundSeparatorClosure
import ResidualContextGroundSeparatorFeedbackControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure.Control

open Cslib.Logic.PL PhaseJoin Function
open SourceBackdoor (Names)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] Feedback.compressAt Factor.ground Factor.ask Closure.step Closure.advance
  Separator.side Split.branch Split.narrowAnswer Saturation.attempt

private def payloadAfterFirstCut : Mixed := ([],[[(0,true)]] ++ Feedback.Control.heavy)

private theorem compressed_and_grounded (rank cap held width : Nat) :
    Factor.ground (compressAt rank cap held width (Feedback.Control.decoded true,0)) = payloadAfterFirstCut := by
  rw [Feedback.Control.compressed_shape]
  have pins : Factor.learned ([],Feedback.Control.payload.2 ++ [[(0,true)]]) = [(0,true)] := by
    apply beq_iff_eq.mp
    decide +kernel
  rw [Factor.ground]
  change ContextGround.rewrite ([],Feedback.Control.payload.2 ++ [[(0,true)]])
    (Factor.learned ([],Feedback.Control.payload.2 ++ [[(0,true)]])) = payloadAfterFirstCut
  rw [pins]
  apply beq_iff_eq.mp
  decide +kernel

theorem replay_first_shortening (rank cap held width : Nat) :
    trial rank cap held width (Feedback.Control.decoded true,0) = some payloadAfterFirstCut := by
  rw [trial,compressed_and_grounded]
  have shrinks : bits payloadAfterFirstCut < bits (Feedback.Control.decoded true) := by decide +kernel
  simp only [smaller,shrinks,ite_true,Option.orElse_some]

private def binaryRows (p : Mixed) : Bool := p.2.all AffineBinaryAbsorption.binary

private theorem binary_of_checked {p : Mixed} (h : binaryRows p = true) : ProjectedPins.Binary p.2 :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private def entryShape (p : Mixed) : Bool :=
  p.1.isEmpty && (binaryRows p || (Split.candidates p).any fun v =>
    binaryRows (ContextGround.rewrite p [(v,false)]) && binaryRows (ContextGround.rewrite p [(v,true)]))

private theorem positive_entry {rank cap held width : Nat} {p : Mixed}
    (fit : entryShape p = true) (sat : Satisfiable p) : Factor.ask rank cap held width p = some true := by
  have bounds := Bool.and_eq_true_iff.mp fit
  have empty := List.isEmpty_iff.mp bounds.1
  have ready : binaryRows p = true ∨ (Split.candidates p).any (fun v =>
      binaryRows (ContextGround.rewrite p [(v,false)]) && binaryRows (ContextGround.rewrite p [(v,true)])) = true := by
    simpa only [Bool.or_eq_true] using bounds.2
  have narrow {s : Mixed} (plain : s.1 = []) (thin : ProjectedPins.Binary s.2) :
      ∃ b, Split.narrowAnswer s = some b := by
    apply Option.isSome_iff_exists.mp ((Split.narrow_recognizes s).mpr ⟨?_,thin⟩)
    intro e he
    rw [plain] at he
    exact (List.not_mem_nil he).elim
  rcases ready with direct | split
  · obtain ⟨b,h⟩ := narrow empty (binary_of_checked direct)
    rw [Factor.ask,h,Option.orElse_some,(Split.narrow_answer_exact h).mpr sat]
  · obtain ⟨v,used,h⟩ := List.any_eq_true.mp split
    have model := sat
    obtain ⟨a,board,cnf⟩ := model
    have enough : binaryRows (ContextGround.rewrite p [(v,a v)]) = true := by
      cases eq : a v
      · exact (Bool.and_eq_true_iff.mp h).1
      · exact (Bool.and_eq_true_iff.mp h).2
    let next := ContextGround.rewrite p [(v,a v)]
    have plain : next.1 = [] := by simp only [next,ContextGround.rewrite,empty,List.map_nil]
    have same : Fixed.close next = next := by
      have noFuel : Fixed.fuel next = 0 := by unfold Fixed.fuel; rw [plain]; rfl
      rw [Fixed.close,noFuel]
      rfl
    obtain ⟨b,answer⟩ := narrow plain (binary_of_checked enough)
    have found : Split.branch rank cap held width p (v,a v) = some b := by
      rw [Split.branch,Split.conditioned]
      change Split.onBranch rank cap held width (Fixed.close next) = some b
      rw [same,Split.onBranch,answer,Option.orElse_some]
    have yes : Split.branch rank cap held width p (v,a v) = some true :=
      found.trans (congrArg some ((Split.branch_exact found).mpr ⟨a,board,cnf,rfl⟩))
    have atV : Split.tryAt rank cap held width p v = some true := by
      rw [Split.try_at_pair]
      cases hv : a v
      · rw [hv] at yes
        rw [yes]
        rfl
      · rw [hv] at yes
        rw [yes,Split.combine]
        simp
    have scanned := Split.scan_of_trial used atV
    cases direct : Split.narrowAnswer p with
    | some b => rw [Factor.ask,direct,Option.orElse_some,(Split.narrow_answer_exact direct).mpr sat]
    | none =>
      cases t : Saturation.attempt rank cap held width p with
      | some b => rw [Factor.ask,direct,Option.orElse_none,Split.onPrepared,t,Option.orElse_some,
          (Saturation.attempt_exact t).mpr sat]
      | none => rw [Factor.ask,direct,Option.orElse_none,Split.onPrepared,t,Option.orElse_none,scanned]

private theorem second_profiles (rank cap held width : Nat) :
    compressAt rank cap held width (payloadAfterFirstCut,3) = ([],[]) := by
  let q : Query := (payloadAfterFirstCut,3)
  have localYes (p : Mixed) (used : p ∈ packets q) (b : Bool) :
      side rank cap held width 3 [p] b = some true := by
    have all : (packets q).all (fun p =>
        (sidePieces 3 [p] b).all entryShape) = true := by
      cases b <;> decide +kernel
    have admissible : Admits q b := by
      cases b
      · exact ⟨([0,4,7] : Names).contains,by simp [q,payloadAfterFirstCut,AffineSystem.Holds],by decide +kernel,rfl⟩
      · exact ⟨([0,3,4,7] : Names).contains,by simp [q,payloadAfterFirstCut,AffineSystem.Holds],by decide +kernel,rfl⟩
    have solves := (side_pieces_exact q b).mp admissible
    rw [Separator.side]
    apply (Factor.collect_true ..).mpr
    intro t ht
    have shape := List.all_eq_true.mp (List.all_eq_true.mp all p used) t ht
    obtain ⟨w,hw,inRefinement⟩ := List.mem_flatMap.mp ht
    have eq := List.mem_singleton.mp hw
    subst w
    exact positive_entry shape (solves t (List.mem_flatMap.mpr ⟨p,used,inRefinement⟩))
  have each : ∀ p ∈ packets q, replacement rank cap held width 3 p = (([],[]) : Mixed) := by
    intro p used
    rw [replacement,report,localYes p used false,localYes p used true]
    rfl
  change compressAt rank cap held width q = _
  unfold compressAt
  generalize h : packets q = ps at each ⊢
  clear h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have previous := ih (fun s hs => each s (List.mem_cons_of_mem _ hs))
    have head := each p List.mem_cons_self
    change rebuild ((p :: ps).map (replacement rank cap held width 3)) = _
    rw [List.map_cons,head]
    exact previous

theorem replay_second_trial (rank cap held width : Nat) :
    trial rank cap held width (payloadAfterFirstCut,3) = some ([],[]) := by
  have emptyGround : Factor.ground (([],[]) : Mixed) = ([],[]) := by
    apply beq_iff_eq.mp
    decide +kernel
  rw [trial,second_profiles,emptyGround]
  have shrinks : bits (([],[]) : Mixed) < bits payloadAfterFirstCut := by decide +kernel
  simp only [smaller,shrinks,ite_true,Option.orElse_some]

theorem replay_second_shortening_exists (rank cap held width : Nat) :
    ∃ t, step rank cap held width payloadAfterFirstCut = some t ∧ bits t < bits payloadAfterFirstCut := by
  have inPool : (3 : Nat) ∈ Split.candidates payloadAfterFirstCut := by decide +kernel
  cases run : step rank cap held width payloadAfterFirstCut with
  | some t => exact ⟨t,rfl,(step_exact run).1⟩
  | none =>
    have no := (step_none.mp run).2 3 inPool
    have shorter : bits (([],[]) : Mixed) < bits payloadAfterFirstCut :=
      (trial_exact (replay_second_trial rank cap held width)).1
    rw [second_profiles] at no
    exact (Nat.not_lt_of_ge no.1 shorter).elim

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure.Control
