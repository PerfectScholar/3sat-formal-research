import ResidualOppositeBinarySeparatedRound

/-! Lift one exterior pending list to either guard phase. The lift retains
all mixed candidates and records exactly the equality on the local pair. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open AffineDenialFusion (Query)
open ConditionalPartitionParity.Transversal.Range (activeEdge)
open AffineRelativeBasis (holds_append)
open Feedback (Target Pending catalogue catalogue_exact parityRow learned learned_exact queryWith)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def phaseBase (b : Bool) (q : Query) : Query := joined (localShell b) q

def liftPending (b : Bool) (q : Query) (pool : Pending) : Pending :=
  rebuildRound pool (catalogue (phaseBase b q).2)

private theorem catalogue_sides (f g : CNF Nat) {t : Target} :
    (t ∈ catalogue f → t ∈ catalogue (f ++ g)) ∧
    (t ∈ catalogue g → t ∈ catalogue (f ++ g)) := by
  have names (v : Nat) : v ∈ (f ++ g).distinctVars ↔
      v ∈ f.distinctVars ∨ v ∈ g.distinctVars := by
    simp only [CNF.mem_distinctVars,CNF.vars,List.map_append,List.flatten_append,List.mem_append]
  constructor <;> intro h <;> obtain ⟨u,v,ordered⟩ := catalogue_exact.mp h
  · exact catalogue_exact.mpr ⟨(names _).mpr (.inl u),(names _).mpr (.inl v),ordered⟩
  · exact catalogue_exact.mpr ⟨(names _).mpr (.inr u),(names _).mpr (.inr v),ordered⟩

private theorem local_listed (b s : Bool) :
    (activeEdge b,s) ∈ catalogue (localRows b) := by
  cases b <;> cases s <;> decide +kernel

private theorem full_local_inc (b s : Bool) (q : Query) :
    (activeEdge b,s) ∈ catalogue (phaseBase b q).2 :=
  (catalogue_sides (localRows b) q.2).1 (local_listed b s)

private theorem all_exterior {q : Query} (scope : located (other low) q) {t : Target}
    (h : t ∈ catalogue q.2) : 5 ≤ t.1.1 ∧ 5 ≤ t.1.2 := by
  have outer (v : Nat) (used : v ∈ q.2.distinctVars) : 5 ≤ v := by
    obtain ⟨r,src,s,inR⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    simpa [other,low] using scope.2 r src (v,s) inR
  obtain ⟨u,v,_⟩ := catalogue_exact.mp h
  exact ⟨outer _ u,outer _ v⟩

theorem exterior_queryWith_located {q : Query} (scope : located (other low) q) (pool : Pending) :
    located (other low) (queryWith (q,pool)) := by
  refine ⟨?_,scope.2⟩
  intro e used n inside
  rcases List.mem_append.mp used with fresh | old
  · obtain ⟨t,inBank,_,rfl⟩ := learned_exact.mp fresh
    obtain ⟨hu,hv⟩ := all_exterior scope inBank
    simp only [parityRow,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl
    · simpa [other,low] using hu
    · simpa [other,low] using hv
  · exact scope.1 e old n inside

private theorem local_lift (b s : Bool) (q : Query) (pool : Pending) :
    (activeEdge b,s) ∈ liftPending b q pool ↔ s = true := by
  obtain ⟨u,v,_⟩ := active_edge_geometry b
  have hu : ¬ 5 ≤ (activeEdge b).1 := Nat.not_le_of_lt u
  have hv : ¬ 5 ≤ (activeEdge b).2 := Nat.not_le_of_lt v
  simp [liftPending,rebuildRound,hu,hv,full_local_inc]

private theorem exterior_lift (b : Bool) (q : Query) (pool : Pending) {t : Target}
    (out : 5 ≤ t.1.1) :
    t ∈ liftPending b q pool ↔ t ∈ catalogue (phaseBase b q).2 ∧ t ∈ pool := by
  simp [liftPending,rebuildRound,out]

private theorem split_learned {q : Query} (scope : located (other low) q) (b : Bool)
    (pool : Pending) (a : Assignment) :
    (learned ((phaseBase b q).2,liftPending b q pool)).Holds a ↔
      (parityRow (activeEdge b,false)).Holds a ∧ (learned (q.2,pool)).Holds a := by
  constructor
  · intro fit
    refine ⟨fit _ (learned_exact.mpr ⟨(activeEdge b,false),full_local_inc b false q,
      fun h => Bool.false_ne_true ((local_lift ..).mp h),rfl⟩),?_⟩
    intro e member
    obtain ⟨t,used,missing,rfl⟩ := learned_exact.mp member
    have both := all_exterior scope used
    have inj := (catalogue_sides (localRows b) q.2).2 used
    exact fit _ (learned_exact.mpr ⟨t,inj,fun h => missing ((exterior_lift b q pool both.1).mp h).2,rfl⟩)
  · rintro ⟨localEq,fit⟩ e member
    obtain ⟨⟨⟨u,v⟩,s⟩,used,missing,rfl⟩ := learned_exact.mp member
    have listed : ((u,v),s) ∈ catalogue (localRows b ++ q.2) := used
    rcases catalogue_partition scope listed with localPair | ⟨hu,_,hv,_⟩ | ⟨hu,hv⟩
    · have wrong : s = false := Bool.eq_false_iff.mpr (fun yes => missing
        ((local_lift b s q pool).mpr yes |> fun h => by simpa only [localPair] using h))
      change (parityRow ((u,v),s)).Holds a
      rw [localPair,wrong]
      exact localEq
    · have off : ¬ 5 ≤ u := Nat.not_le_of_lt hu
      exact (missing (by simp [liftPending,rebuildRound,off,hv,used])).elim
    · have ext : ((u,v),s) ∈ catalogue q.2 := (initial_round_split q b).cover _ used hu
      exact fit _ (learned_exact.mpr ⟨((u,v),s),ext,
        fun h => missing ((exterior_lift b q pool hu).mpr ⟨used,h⟩),rfl⟩)

private theorem cons_equation (e : AffineEquation Nat) (F : Equations) (a : Assignment) :
    AffineSystem.Holds (e :: F) a ↔ e.Holds a ∧ F.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

theorem lift_round_split {q : Query} (scope : located (other low) q) (b : Bool) (pool : Pending) :
    RoundSplit b (queryWith (q,pool)) (phaseBase b q) pool (liftPending b q pool) := by
  refine ⟨?_,rfl,List.filter_sublist.subset,?_⟩
  · refine ⟨parityRow (activeEdge b,false) :: (localShell b).1,
      shellFrame_add_equality (base_shell_frame b),fun a => ?_⟩
    change
      (learned ((phaseBase b q).2,liftPending b q pool) ++ ((localShell b).1 ++ q.1)).Holds a ↔
      AffineSystem.Holds
        ((parityRow (activeEdge b,false) :: (localShell b).1) ++ (learned (q.2,pool) ++ q.1)) a
    simp only [holds_append,cons_equation,split_learned scope b pool a]
    tauto
  · exact fun t member side => ((exterior_lift b q pool side).mp member).2

theorem rebuild_absorbs {over next pending : Pending} (sub : next ⊆ over) :
    rebuildRound next (rebuildRound over pending) = rebuildRound next pending := by
  rw [rebuildRound,rebuildRound,List.filter_filter]
  apply List.filter_congr
  rintro ⟨⟨u,v⟩,s⟩ _
  by_cases left : 5 ≤ u
  · simp only [left,ite_true]
    cases care : next.contains ((u,v),s)
    · rfl
    · have keep := sub (List.contains_iff_mem.mp care)
      simp [keep]
  · by_cases right : 5 ≤ v
    · simp [left,right]
    · simp [left,right]

theorem lift_step_exact {q : Query} (scope : located (other low) q) (b : Bool) (pool : Pending)
    (gate : exteriorOpen (queryWith (q,pool)) = true) :
    Feedback.step (phaseBase b q) (liftPending b q pool) = liftPending b q (Feedback.step q pool) := by
  rw [← rebuildRound_exact (exterior_queryWith_located scope pool) gate (lift_round_split scope b pool)]
  exact rebuild_absorbs (Feedback.step_sublist q pool).subset

theorem lift_first_exact {q : Query} (scope : located (other low) q) (b : Bool)
    (gate : exteriorOpen q = true) :
    Feedback.step (phaseBase b q) (catalogue (phaseBase b q).2) =
      liftPending b q (Feedback.step q (catalogue q.2)) := by
  have round := (rebuildRound_exact scope gate (initial_round_split q b)).symm
  change Feedback.step (phaseBase b q) (catalogue (phaseBase b q).2) =
    rebuildRound (outerRetain q (catalogue q.2)) (catalogue (phaseBase b q).2) at round
  rw [round]
  unfold liftPending outerRetain Feedback.step
  rw [Feedback.initial_exact]

end CanonicalResidual.OppositeBinaryBalance.Separated
