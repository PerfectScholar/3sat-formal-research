import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceProfiles

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def projectRows (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  let p := Cached.prepare o ms
  let ps := Cached.plans p
  if ps.all (fun q => ps.all (Reachable.together p.1 q)) then some (clauses ps)
  else (Synthesis.synthesize p (elect p ps.dedup)).map clauses

private theorem seed_in_original {f ms : CNF Nat} (thin : Binary f) (pin : Lit) {q : Plan}
    (used : q ∈ (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).dedup) :
    q ∈ Borrowed.plans (Borrowed.prepare (Borrowed.pinned f pin) ms) :=
  (Synthesis.source_preparation thin pin ms).2 ▸ List.mem_dedup.mp used

private theorem unique_seeds {f ms : CNF Nat} (thin : Binary f) (pin : Lit) :
    ((Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).dedup.map target).Nodup := by
  apply (List.nodup_dedup _).map_on
  intro q hq r hr equal
  exact Synthesis.source_plan_same (seed_in_original thin pin hq) (seed_in_original thin pin hr) equal

private theorem clauses_decoded (ps : List Plan) (a : Nat → Bool) :
    clauses (Synthesis.decoded a ps) = clauses ps := by
  unfold clauses Synthesis.decoded
  rw [List.map_map]
  change List.map ((fun p => remaining (target p) (dropped p)) ∘ Prod.fst) ps.zipIdx = _
  rw [← List.map_map,List.zipIdx_map_fst]

private theorem clauses_elected (p : Cached.Position) (ps : List Plan) :
    clauses (elect p ps) = clauses ps := by
  unfold clauses elect
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  have eq := menu_has_shape (elect_one_member p (probes p (ps.flatMap (menu p))) q)
  change remaining (target _) (dropped _) = remaining (target q) (dropped q)
  rw [eq.1,eq.2]

theorem keeps_projection {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (old : Synthesis.projectRows (GuardImplicationTable.build f,pin) ms = some extra) :
    projectRows (GuardImplicationTable.build f,pin) ms = some extra := by
  let p := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let ps := Cached.plans p
  let ready := ps.all (fun q => ps.all (Reachable.together p.1 q))
  change (if ready then some (clauses ps)
    else (Synthesis.synthesize p ps.dedup).map clauses) = _ at old
  change (if ready then some (clauses ps)
    else (Synthesis.synthesize p (elect p ps.dedup)).map clauses) = _
  by_cases quick : ready = true
  · rw [ite_eq_left quick] at old ⊢
    exact old
  · rw [ite_eq_right quick] at old ⊢
    obtain ⟨before,built,out⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨a,yes⟩ := (Synthesis.synthesize_exact p ps.dedup).mp ⟨before,built⟩
    have next := election_preserves_choices (unique_seeds thin pin (ms := ms)) a yes
    obtain ⟨after,made⟩ := (Synthesis.synthesize_exact p (elect p ps.dedup)).mpr ⟨a,next⟩
    obtain ⟨oldBits,_,rfl⟩ := Option.map_eq_some_iff.mp built
    obtain ⟨newBits,_,rfl⟩ := Option.map_eq_some_iff.mp made
    rw [made,Option.map_some,clauses_decoded,clauses_elected]
    simpa only [clauses_decoded] using congrArg some out

theorem elected_valid {f ms : CNF Nat} (thin : Binary f) (pin : Lit) {a : Nat → Bool}
    (accepted : let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
      let qs := elect ctx (Cached.plans ctx).dedup
      (Synthesis.rules ctx qs).eval a = true) :
    let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
    let qs := elect ctx (Cached.plans ctx).dedup
    let ps := Synthesis.decoded a qs
    (∀ q ∈ ps, Valid (Borrowed.prepare (Borrowed.pinned f pin) ms) q) ∧
    (∀ q r, q ∈ ps → r ∈ ps → target q = target r → q = r) ∧
    ps.all (fun q => ps.all (Reachable.together (GuardImplicationTable.build f,pin) q)) = true := by
  let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let qs := elect ctx (Cached.plans ctx).dedup
  let ps := Synthesis.decoded a qs
  change (∀ q ∈ ps, _) ∧ (∀ q r, q ∈ ps → r ∈ ps → target q = target r → q = r) ∧ _
  have condition := (Synthesis.rules_exact ctx qs a).mp accepted
  have prepared := (Synthesis.source_preparation thin pin ms).1
  have width (r : Clause Nat) (used : r ∈ ctx.2.2) : r.length = 2 :=
    beq_iff_eq.mp (List.mem_filter.mp used).2
  refine ⟨?_,?_,?_⟩
  · intro q used
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp used
    obtain ⟨seed,hseed,new⟩ := elected_member (List.fst_mem_of_mem_zipIdx hn)
    have base := Synthesis.source_plan_valid (seed_in_original thin pin hseed)
    have shape := menu_has_shape new
    have oldWitness : witness seed ∈ ctx.2.2 := (congrArg Prod.snd prepared).symm ▸ base.witness_selected
    have newWitness := menu_witness new oldWitness width
    refine ⟨?_,?_,?_,?_⟩
    · rw [Synthesis.decode_target,shape.1]
      exact base.selected
    · rw [Synthesis.decode_witness]
      exact congrArg Prod.snd prepared ▸ newWitness
    · rw [Synthesis.decode_target,Synthesis.decode_drop,shape.1,shape.2]
      exact base.small
    · intro m seen
      obtain ⟨member,locally⟩ := Synthesis.decoded_locally_valid condition.1 hn m seen
      refine ⟨member,?_⟩
      change Cached.stable (GuardImplicationTable.build f,pin) ctx.2.1
        (target (Synthesis.decode a n)) (dropped (Synthesis.decode a n)) m = true at locally
      have rows : ctx.2.1 = (Borrowed.prepare (Borrowed.pinned f pin) ms).2.1 := congrArg Prod.fst prepared
      rw [rows] at locally
      change Borrowed.stable (GuardImplicationTable.build (Borrowed.pinned f pin))
        (Borrowed.prepare (Borrowed.pinned f pin) ms).2.1
        (target (Synthesis.decode a n)) (dropped (Synthesis.decode a n)) m = true
      simpa only [Cached.stable,Borrowed.stable,pin_compatible_exact thin] using locally
  · have unique : (ps.map target).Nodup := by
      rw [Synthesis.decoded_target_order,elected_targets]
      exact unique_seeds thin pin
    exact fun q r hq hr eq => List.inj_on_of_nodup_map unique hq hr eq
  · exact List.all_eq_true.mpr fun q hq =>
      List.all_eq_true.mpr fun r hr => Synthesis.decoded_pairs condition.2 hq hr

theorem projection_sound {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : projectRows (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  let p := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let ps := Cached.plans p
  let ready := ps.all (fun q => ps.all (Reachable.together p.1 q))
  change (if ready then some (clauses ps)
    else (Synthesis.synthesize p (elect p ps.dedup)).map clauses) = _ at made
  by_cases before : ready = true
  · rw [ite_eq_left before] at made
    apply Reachable.projection_sound thin pin ?_ body onPin demands
    change (if ready then some (clauses ps) else none) = _
    rw [ite_eq_left before]
    exact made
  · rw [ite_eq_right before] at made
    obtain ⟨qs,produced,rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨bits,model,decodedEq⟩ := Option.map_eq_some_iff.mp produced
    subst qs
    have valid := elected_valid thin pin (Synthesis.choose_model_sound (Synthesis.rules_width p (elect p ps.dedup)) model)
    exact Synthesis.projection_from_valid thin pin body onPin demands _ valid.1 valid.2.1 valid.2.2

def inspect (o : Oracle) (ms : CNF Nat) (p : Lit) : Bool :=
  (projectRows (o,p) ms).elim false fun extra => Cached.detectsConflict o ([p] :: extra)

theorem inspect_sound {f ms : CNF Nat} {p : Lit} (thin : Binary f)
    (yes : inspect (GuardImplicationTable.build f) ms p = true) :
    ¬ ∃ a,f.eval a = true ∧ ms.eval a = true ∧ p.eval a = true := by
  rintro ⟨a,body,demands,onPin⟩
  cases result : projectRows (GuardImplicationTable.build f,p) ms with
  | none => simp only [inspect,result,Option.elim_none,Bool.false_eq_true] at yes
  | some extra =>
    obtain ⟨model,width⟩ := projection_sound thin p result body onPin demands
    have bad : Cached.detectsConflict (GuardImplicationTable.build f) ([p] :: extra) = true := by
      simpa only [inspect,result,Option.elim_some] using yes
    exact (Cached.detects_conflict_exact thin width).mp bad model

theorem keeps_refutation {f ms : CNF Nat} {p : Lit} (thin : Binary f)
    (old : Synthesis.inspect (GuardImplicationTable.build f) ms p = true) :
    inspect (GuardImplicationTable.build f) ms p = true := by
  let o := GuardImplicationTable.build f
  change Synthesis.inspect o ms p = true at old
  change inspect o ms p = true
  cases built : Synthesis.projectRows (o,p) ms with
  | none => simp only [Synthesis.inspect,built,Option.elim_none,Bool.false_eq_true] at old
  | some extra =>
    have keep : projectRows (o,p) ms = some extra := keeps_projection thin p built
    simpa only [inspect,keep,Option.elim_some] using
      (show Cached.detectsConflict o ([p] :: extra) = true from
        by simpa only [Synthesis.inspect,built,Option.elim_some] using old)

def reports (o : Oracle) (ms : CNF Nat) : Clause Nat :=
  ms.flatten.dedup.filter (inspect o ms)

def refutes (s : State) : Bool :=
  let ms := Signed.recover s
  let o := GuardImplicationTable.build s.2
  let dead := reports o ms
  ms.any fun r => r.all (dead.contains ·)

theorem refutes_sound {s : State} (thin : Binary s.2) (hit : refutes s = true) : ¬ Satisfiable s := by
  rintro ⟨a,board,body⟩
  let ms := Signed.recover s
  have yes : ms.eval a = true := (Signed.signed_models thin body).mp (Signed.recover_sound board)
  obtain ⟨r,used,dead⟩ := List.any_eq_true.mp hit
  obtain ⟨l,present,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp dead l present)
  exact inspect_sound thin (List.mem_filter.mp found).2 ⟨a,body,yes,(Literal.eval_eq_true_iff ..).mpr on⟩

theorem refutes_includes_synthesis {s : State} (width : Binary s.2) (old : Synthesis.refutes s = true) : refutes s = true := by
  obtain ⟨r,used,denied⟩ := List.any_eq_true.mp old
  apply List.any_eq_true.mpr
  refine ⟨r,used,List.all_eq_true.mpr fun l hl => ?_⟩
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp denied l hl)
  obtain ⟨within,no⟩ := List.mem_filter.mp hit
  exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨within,keeps_refutation width no⟩)

def decideOn (s : State) : Option Bool :=
  if (s.2.all AffineBinaryAbsorption.binary && refutes s) = true then some false else none

theorem decide_on_exact {s : State} {b : Bool} (hit : decideOn s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && refutes s) = true
  · obtain ⟨thin,answer⟩ := Bool.and_eq_true_iff.mp flag
    have eq : b = false := (Option.some.inj (by simpa [decideOn,flag] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true
      (refutes_sound (fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)) answer)
  · simp [decideOn,flag] at hit

theorem decide_on_includes_synthesis {s : State} {b : Bool} (old : Synthesis.decideOn s = some b) :
    decideOn s = some b := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && Synthesis.refutes s) = true
  · obtain ⟨thin,denied⟩ := Bool.and_eq_true_iff.mp flag
    have newFlag := Bool.and_eq_true_iff.mpr ⟨thin,refutes_includes_synthesis (fun r used => of_decide_eq_true (List.all_eq_true.mp thin r used)) denied⟩
    simpa only [decideOn,Synthesis.decideOn,newFlag,flag,ite_true] using old
  · simp [Synthesis.decideOn,flag] at old

def decideDenied (s : State) (r : Clause Nat) : Option Bool :=
  decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact hit).trans (CapacityBranch.condition_exact s r)



#print axioms keeps_projection
#print axioms projection_sound
#print axioms inspect_sound
#print axioms decide_on_includes_synthesis
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance
