import ResidualColourPairRigidAffineDecision
import ResidualColourPairRigidForestControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Controls

open Cslib.Logic.PL Cslib.Complexity
open Realize (node)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open Forest.Controls (graph view ordered odd wires frozen rigid_names mobile_names odd_mem table_mem_iff
  sample sample_fits fixed_values opposite mobile_member local_bound)

set_option maxHeartbeats 600000
set_option maxRecDepth 10000

private def selected : Nat → Bool := sample true true true

private theorem off_iff {ns : List Nat} {z : Nat → Bool} {v : Nat} :
    v ∈ localOff ns z ↔ v ∈ ns ∧ z v = false := by simp [localOff]

private theorem kept_shape {broken : Bool} {ns : List Nat} (allowed : broken = false ∨ node 5 ∉ ns)
    {z d : Nat → Bool} (localFit : ProjectedModel (view (true,broken),ns) z d) :
    ProjectedModel (view (true,broken),ns) selected d := by
  have oddOk : (odd.map Realize.wire).all (fun e =>
      decide (selected e.1 = false → selected e.2 = false → e.1 ∈ frozen ∧ e.2 ∈ frozen)) = true := by
    decide +kernel
  have evenOk : ((wires (true,broken)).map Realize.wire).all (fun e =>
      decide (selected e.1 = false → selected e.2 = false →
        (e.1 ∈ frozen ∧ e.2 ∈ frozen) ∨ (broken = true ∧ e.2 = node 5))) = true := by
    cases broken <;> decide +kernel
  have pass := (Feedback.system_exact ..).mp localFit.2
  have oldOff {v : Nat} (outside : v ∈ frozen) (used : v ∈ ns) : v ∈ localOff ns z :=
    off_iff.mpr ⟨used,(fixed_values localFit.1).2 v outside⟩
  refine ⟨sample_fits (true,broken) true true true,(Feedback.system_exact ..).mpr ⟨?_,?_⟩⟩
  · intro e used a b
    obtain ⟨u,ua⟩ := off_iff.mp a
    obtain ⟨v,vb⟩ := off_iff.mp b
    obtain ⟨left,right⟩ := of_decide_eq_true (List.all_eq_true.mp oddOk e ((odd_mem _ e).mp used)) ua vb
    exact pass.1 e used (oldOff left u) (oldOff right v)
  · intro e used a b
    obtain ⟨u,ua⟩ := off_iff.mp a
    obtain ⟨v,vb⟩ := off_iff.mp b
    have ends := of_decide_eq_true (List.all_eq_true.mp evenOk e ((table_mem_iff _ e).mp used)) ua vb
    rcases ends with ⟨left,right⟩ | ⟨tag,index⟩
    · exact pass.2 e used (oldOff left u) (oldOff right v)
    · exact (allowed.elim (fun x => Bool.false_ne_true (x.symm.trans tag)) (fun h => h (index ▸ v))).elim

private theorem zone_step {g : Graph} {r v w : Nat} (inside : v ∈ zone g r)
    (live : w ∈ g.1) (edge : Merge.Arc g.2 v w) : w ∈ zone g r :=
  mem_component.mpr ⟨live,(mem_component.mp inside).2.tail edge⟩

attribute [local irreducible] view zone in
private theorem blocked_scope {ns : List Nat} (used : ns ∈ board (prepare (view (true,true))))
    (five : node 5 ∈ ns) : ¬ ProjectedFeasible (view (true,true),ns) := by
  let s := prepare (view (true,true))
  rcases List.mem_append.mp used with hard | soft
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hard
    exact ((by decide : node 5 ∉ frozen) (rigid_names _ ▸ zone_rigid five)).elim
  · obtain ⟨r,root,rfl⟩ := List.mem_map.mp soft
    have left : node 4 ∈ mobile s := by change node 4 ∈ mobile (prepare (view (true,true))); rw [mobile_names]; decide
    have right : node 5 ∈ mobile s := by change node 5 ∈ mobile (prepare (view (true,true))); rw [mobile_names]; decide
    have one : node 1 ∈ rigid s := by change node 1 ∈ rigid (prepare (view (true,true))); rw [rigid_names]; decide
    have two : node 2 ∈ rigid s := by change node 2 ∈ rigid (prepare (view (true,true))); rw [rigid_names]; decide
    have paired : (node 4,node 5) ∈ (joint (view (true,true))).2 :=
      List.mem_append_left _ ((odd_mem _ _).mpr (by decide))
    have physical : (node 4,node 5) ∈ (mobileGraph s).2 := by
      change (node 4,node 5) ∈ (induce (joint (view (true,true))) (mobile s)).2
      simp [induce,paired,left,right]
    have inFive : node 5 ∈ zone (mobileGraph s) r := mobile_member right five
    have backwards : Merge.Arc (mobileGraph s).2 (node 5) (node 4) := Or.inr physical
    have fourZone : node 4 ∈ zone (mobileGraph s) r :=
      @zone_step (mobileGraph s) r (node 5) (node 4) inFive left backwards
    have four : node 4 ∈ patch s r := mobile_in_patch fourZone
    have rootEq : key (mobileGraph s) (node 4) = r := zone_key root fourZone
    have wire : (node 1,node 4) ∈ (joint (view (true,true))).2 :=
      List.mem_append_right _ ((table_mem_iff (true,true) (node 1,node 4)).mpr (by decide))
    have seam : (r,key (rigidGraph s) (node 1)) ∈ seams s := by
      rw [← rootEq]
      exact @edge_seam s (node 4) (node 1) left one (Or.inr wire)
    have n1 : node 1 ∈ patch s r := seam_in_patch seam (owns one)
    have original : (node 1,node 2) ∈ (joint (view (true,true))).2 :=
      List.mem_append_left _ ((odd_mem _ _).mpr (by decide))
    have internal : (node 1,node 2) ∈ (rigidGraph s).2 := by
      change (node 1,node 2) ∈ (induce (joint (view (true,true))) (rigid s)).2
      simp [induce,original,one,two]
    have zone1 : node 1 ∈ zone (rigidGraph s) (key (rigidGraph s) (node 1)) := owns one
    have zone2 : node 2 ∈ zone (rigidGraph s) (key (rigidGraph s) (node 1)) :=
      @zone_step (rigidGraph s) (key (rigidGraph s) (node 1)) (node 1) (node 2) zone1 two (Or.inl internal)
    have n2 : node 2 ∈ patch s r := seam_in_patch seam zone2
    rintro ⟨z,d,fit⟩
    have tint := (Feedback.system_exact ..).mp fit.2
    have a := (off_iff (z := z)).mpr ⟨n1,(fixed_values fit.1).2 (node 1) (by decide)⟩
    have b := (off_iff (z := z)).mpr ⟨n2,(fixed_values fit.1).2 (node 2) (by decide)⟩
    have apart := tint.1 (node 1,node 2) ((odd_mem _ _).mpr (by decide)) a b
    have links {v : Nat} (inside : v ∈ patch s r) (off : z v = false)
        (e : (node 1,v) ∈ (wires (true,true)).map Realize.wire)
        (j : (node 2,v) ∈ (wires (true,true)).map Realize.wire) : False := by
      have h := off_iff.mpr ⟨inside,off⟩
      exact apart ((tint.2 (node 1,v) ((table_mem_iff _ _).mpr e) a h).trans
        (tint.2 (node 2,v) ((table_mem_iff _ _).mpr j) b h).symm)
    cases bit : z (node 4)
    · exact links four bit (by decide) (by decide)
    · have mate := opposite fit.1 (node 4,node 5) (by decide)
      exact links five (by simpa only [bit,Bool.not_true] using mate) (by decide) (by decide)

theorem cyclic_summaries (broken : Bool) : ∀ ns ∈ board (prepare (view (true,broken))),
    ∃ H, summarize ((prepare (view (true,broken)),rigid (prepare (view (true,broken)))),ns) = some H := by
  intro ns used
  have bound := board_bound (local_bound (true,broken)) ns used
  apply summarize_total_of_dominant (z := selected) bound
  intro t d fit
  by_cases missing : broken = true ∧ node 5 ∈ ns
  · obtain ⟨tag,inside⟩ := missing
    subst broken
    exact (blocked_scope used inside ⟨t,d,fit⟩).elim
  · have safe : broken = false ∨ node 5 ∉ ns := by
      cases broken
      · exact .inl rfl
      · exact .inr (fun h => missing ⟨rfl,h⟩)
    exact kept_shape safe fit

private theorem cyclic_model :
    ∃ z d : Nat → Bool,(frame (view (true,false))).eval z = true ∧ ResidualSigns (view (true,false)) z d := by
  let d (v : Nat) := v == node 2
  have oddOk : (odd.map Realize.wire).all (fun e => decide
      (selected e.1 = false → selected e.2 = false → d e.1 ≠ d e.2)) = true := by decide +kernel
  have evenOk : ((wires (true,false)).map Realize.wire).all (fun e => decide
      (selected e.1 = false → selected e.2 = false → d e.1 = d e.2)) = true := by decide +kernel
  exact ⟨selected,d,sample_fits (true,false) true true true,
    fun e used => of_decide_eq_true (List.all_eq_true.mp oddOk e ((odd_mem _ e).mp used)),
    fun e used => of_decide_eq_true (List.all_eq_true.mp evenOk e ((table_mem_iff _ e).mp used))⟩

private theorem resolved {p : Erase.Pattern} {b : Bool}
    (parts : ∀ ns ∈ board (prepare p), ∃ H, summarize ((prepare p,rigid (prepare p)),ns) = some H)
    (meaning : b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d) :
    solvePrepared (prepare p) = some b := by
  obtain ⟨answer,hit⟩ := solve_prepared_total parts
  have same : answer = b := Bool.eq_iff_iff.mpr ((solve_prepared_exact hit).trans meaning.symm)
  exact same ▸ hit

private theorem graph_entry (broken : Bool) :
    attempt (graph (true,broken),0) = solvePrepared (prepare (view (true,broken))) :=
  ite_eq_left (show shape (view (true,broken)) = true from Realize.view_shape (ordered (true,broken)))

attribute [local irreducible] view summarize solvePrepared in
theorem cyclic_verdicts : attempt (graph (true,false),0) = some true ∧ attempt (graph (true,true),0) = some false := by
  have yes := @resolved (view (true,false)) true (cyclic_summaries false) ⟨fun _ => cyclic_model,fun _ => rfl⟩
  have no := @resolved (view (true,true)) false (cyclic_summaries true)
    (iff_of_false Bool.false_ne_true (Forest.Controls.broken_model true))
  exact ⟨(graph_entry false).trans yes,(graph_entry true).trans no⟩

private def evenCoset : Equations := [⟨[0,1],false⟩,⟨[2],false⟩]
private def oddCoset : Equations := [⟨[0,1],true⟩,⟨[2],false⟩]

theorem parallel_switch :
    ∃ H, fuse evenCoset oddCoset = some H ∧ ∀ a : Nat → Bool,H.Holds a ↔ a 2 = false := by
  obtain ⟨H,hit⟩ := fuse_total_of_parallel (F := evenCoset) (G := oddCoset) (by decide +kernel)
  refine ⟨H,hit,fun a => (fuse_exact hit a).trans ?_⟩
  unfold evenCoset oddCoset AffineSystem.Holds
  simp only [List.forall_mem_cons,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases a 0 <;> cases a 1 <;> simp [Bool.add_eq_xor]

theorem nonparallel_refuses : fuse [⟨[0],false⟩] [⟨[1],false⟩] = none := by decide +kernel

theorem nonparallel_cannot_merge :
    ¬ ∃ H : Equations,∀ a : Nat → Bool,H.Holds a ↔ a 0 = false ∨ a 1 = false := by
  rintro ⟨H,exactly⟩
  let a : Nat → Bool := fun _ => false
  let b : Nat → Bool := fun v => v == 0
  let c : Nat → Bool := fun v => v == 1
  let joint : Nat → Bool := fun v => (a v + b v) + c v
  have ma := (exactly a).mpr (.inl rfl)
  have mb := (exactly b).mpr (.inr rfl)
  have mc := (exactly c).mpr (.inl rfl)
  have closure : H.Holds joint := by
    intro e used
    change Periods.linear e.vars (fun v => (a v + b v) + c v) = e.rhs
    calc
      _ = (e.rhs + e.rhs) + e.rhs := by
        rw [Periods.linear_add,Periods.linear_add,
          show Periods.linear e.vars a = e.rhs from ma e used,
          show Periods.linear e.vars b = e.rhs from mb e used,
          show Periods.linear e.vars c = e.rhs from mc e used]
      _ = e.rhs := by cases e.rhs <;> decide
  exact ((exactly joint).mp closure).elim (by decide) (by decide)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Controls
