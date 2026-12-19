import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernelRealization

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow compatible_positive mutex_feasible)
open PeerMatrix.Forced.Tagged (stableTransfers)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

/-- Two shared fresh names, outside the original vertex label residues. -/
def lock (b : Bool) : Nat := if b then 15 else 14

def banned (b : Bool) (i : Nat) : Nat := if b then risky i else quiet i

def lockEdges (i : Nat) : List Arc :=
  [false,true].flatMap fun b => [(pivot i,lock b),(banned b i,lock b)]

def extra (vs : List Nat) : List Arc := vs.flatMap lockEdges

def edges (vs : List Nat) (arcs : List Arc) : List Arc := restrictions vs arcs ++ extra vs

def frame (vs : List Nat) (arcs : List Arc) : CNF Nat := (edges vs arcs).map negativeRow

def lockRows : CNF Nat := [guardRow (lock false),guardRow (lock true)]

def targets (vs : List Nat) : CNF Nat := targetList vs ++ lockRows

def mixedRows (vs : List Nat) : CNF Nat := targets vs ++ vs.map hostRow

def lockedOracle (vs : List Nat) (arcs : List Arc) : PinOracle :=
  (GuardImplicationTable.build (frame vs arcs),positive 3)

def prepared (vs : List Nat) (arcs : List Arc) : Borrowed.Position :=
  Borrowed.prepare (pinned (frame vs arcs) (positive 3)) (mixedRows vs)

def Old (x : Nat) : Prop := ∀ b, x ≠ lock b

private theorem lock_injective : Function.Injective lock := by
  intro b c equal
  cases b <;> cases c <;> simp_all [lock]

private theorem old_pivot (i : Nat) : Old (pivot i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,pivot] <;> omega

private theorem old_risky (i : Nat) : Old (risky i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,risky] <;> omega

private theorem old_quiet (i : Nat) : Old (quiet i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,quiet] <;> omega

private theorem old_main (i : Nat) : Old (mainHost i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,mainHost] <;> omega

private theorem old_other (i : Nat) : Old (otherHost i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,otherHost] <;> omega

theorem old_badge (i : Nat) : Old (badge i) := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true,badge] <;> omega

private theorem old_banned (b : Bool) (i : Nat) : Old (banned b i) := by
  cases b
  · exact old_quiet i
  · exact old_risky i

theorem old_small {x : Nat} (h : x < 14) : Old x := by
  intro b
  cases b <;> simp only [lock,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem extra_shape {vs : List Nat} {e : Arc} :
    e ∈ extra vs ↔ ∃ i ∈ vs, ∃ b, e = (pivot i,lock b) ∨ e = (banned b i,lock b) := by
  simp [extra,lockEdges,List.mem_flatMap,or_assoc]

private theorem previous_old {vs : List Nat} {arcs : List Arc} {e : Arc}
    (h : e ∈ restrictions vs arcs) : Old e.1 ∧ Old e.2 := by
  rcases mem_arcRestrictions h with ⟨i,j,_,rfl | rfl | rfl⟩ | ⟨i,_,rfl | rfl | rfl | rfl⟩
  · exact ⟨old_risky i,old_risky j⟩
  · exact ⟨old_main i,old_risky j⟩
  · exact ⟨old_main j,old_risky i⟩
  · exact ⟨old_quiet i,old_small (x := 5) (by decide)⟩
  · exact ⟨old_other i,old_small (x := 5) (by decide)⟩
  · exact ⟨old_risky i,old_badge i⟩
  · exact ⟨old_main i,old_badge i⟩

private theorem edges_no_pin {vs : List Nat} {arcs : List Arc} {e : Arc}
    (h : e ∈ edges vs arcs) : e.1 ≠ 3 ∧ e.2 ≠ 3 := by
  rcases List.mem_append.mp h with old | added
  · obtain ⟨one,two,_⟩ := noSpecialEndpoint old
    exact ⟨one,two⟩
  · obtain ⟨i,_,b,side⟩ := extra_shape.mp added
    cases b <;> rcases side with rfl | rfl <;>
      simp only [banned,lock,Bool.false_eq_true,ite_false,ite_true,pivot,risky,quiet] <;> omega

private theorem edges_no_loop {vs : List Nat} {arcs : List Arc} {e : Arc}
    (simple : loopless arcs) (h : e ∈ edges vs arcs) : e.1 ≠ e.2 := by
  rcases List.mem_append.mp h with old | added
  · exact noLoop simple old
  · obtain ⟨i,_,b,rfl | rfl⟩ := extra_shape.mp added
    · exact old_pivot i b
    · exact old_banned b i b

theorem locked_pair_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x y : Nat) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive y) = true ↔
      (x,y) ∉ edges vs arcs ∧ (y,x) ∉ edges vs arcs := by
  change pinCompatible (GuardImplicationTable.build ((edges vs arcs).map negativeRow),positive 3)
    (positive x) (positive y) = true ↔ _
  rw [compatible_positive]
  constructor
  · intro ok
    exact ⟨fun used => ok _ used ⟨by simp,by simp⟩,fun used => ok _ used ⟨by simp,by simp⟩⟩
  · intro ⟨one,two⟩ e used ⟨left,right⟩
    obtain ⟨h0,j0⟩ := edges_no_pin used
    have different := edges_no_loop simple used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with l | l | l
    · exact h0 l
    · rcases right with r | r | r
      · exact j0 r
      · exact different (l.trans r.symm)
      · have eq : e = (x,y) := Prod.ext l r
        exact one (eq ▸ used)
    · rcases right with r | r | r
      · exact j0 r
      · have eq : e = (y,x) := Prod.ext l r
        exact two (eq ▸ used)
      · exact different (l.trans r.symm)

theorem old_pairs_unchanged {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {x y : Nat} (hx : Old x) (hy : Old y) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive y) =
      pinCompatible (oracle vs arcs) (positive x) (positive y) := by
  have noExtra (a b : Nat) (old : Old b) : (a,b) ∉ extra vs := by
    intro added
    obtain ⟨i,_,what,side⟩ := extra_shape.mp added
    exact old what (side.elim (congrArg Prod.snd) (congrArg Prod.snd))
  apply Bool.eq_iff_iff.mpr
  rw [locked_pair_exact simple,Realization.pair_exact simple]
  simp [edges,noExtra x y hy,noExtra y x hx]

private theorem fits_lock {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {x : Nat} (old : Old x) (b : Bool) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive (lock b)) = true ↔
      ∀ i ∈ vs, x ≠ pivot i ∧ x ≠ banned b i := by
  rw [locked_pair_exact simple]
  constructor
  · intro ⟨h,_⟩ i hi
    constructor
    · intro eq
      subst x
      exact h (List.mem_append_right _ (extra_shape.mpr ⟨i,hi,b,Or.inl rfl⟩))
    · intro eq
      subst x
      exact h (List.mem_append_right _ (extra_shape.mpr ⟨i,hi,b,Or.inr rfl⟩))
  · intro fits
    constructor
    · intro h
      rcases List.mem_append.mp h with prior | added
      · exact (previous_old prior).2 b rfl
      · obtain ⟨i,hi,c,side⟩ := extra_shape.mp added
        have same : b = c := lock_injective (side.elim (congrArg Prod.snd) (congrArg Prod.snd))
        subst c
        exact side.elim (fun eq => (fits i hi).1 (congrArg Prod.fst eq))
          (fun eq => (fits i hi).2 (congrArg Prod.fst eq))
    · intro h
      rcases List.mem_append.mp h with prior | added
      · exact (previous_old prior).1 b rfl
      · obtain ⟨i,_,c,side⟩ := extra_shape.mp added
        exact old c (side.elim (congrArg Prod.snd) (congrArg Prod.snd))

theorem locked_frame_binary (vs : List Nat) (arcs : List Arc) : Binary (frame vs arcs) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem locked_diagonal {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (x : Nat) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive x) = true := by
  apply (locked_pair_exact simple x x).mpr
  exact ⟨fun h => edges_no_loop simple h rfl,fun h => edges_no_loop simple h rfl⟩

theorem trim_positive {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (xs : List Nat) :
    Cached.trim (lockedOracle vs arcs) (xs.map positive) = xs.map positive := by
  apply List.filter_eq_self.mpr
  intro l used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp used
  exact locked_diagonal simple x

theorem prepared_rows_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) :
    (prepared vs arcs).2 = (targets vs,vs.map hostRow) := by
  have cached : (Cached.prepare (lockedOracle vs arcs) (mixedRows vs)).2 = (targets vs,vs.map hostRow) := by
    have unchanged : (mixedRows vs).map (Cached.trim (lockedOracle vs arcs)) = mixedRows vs := by
      calc
        _ = (mixedRows vs).map id := by
          apply List.map_congr_left
          intro r used
          rcases List.mem_append.mp used with long | short
          · rcases List.mem_append.mp long with prior | added
            · rcases shape_of_target prior with ⟨i,_,rfl⟩ | ⟨b,rfl,_,_⟩
              · exact trim_positive simple [pivot i,risky i,quiet i]
              · exact trim_positive simple [b,6,7]
            · rcases List.mem_pair.mp added with rfl | rfl
              · exact trim_positive simple [lock false,6,7]
              · exact trim_positive simple [lock true,6,7]
          · obtain ⟨v,_,rfl⟩ := List.mem_map.mp short
            exact trim_positive simple [mainHost v,otherHost v]
        _ = _ := List.map_id _
    simp only [Cached.prepare,unchanged]
    simp [mixedRows,targets,targetList,lockRows,demand,guardRow,hostRow,List.filter_map,Function.comp_def]
  exact (Synthesis.source_preparation (locked_frame_binary vs arcs) (positive 3) (mixedRows vs)).1.symm.trans cached


def OldLit (l : Lit) : Prop := ∃ x, l = positive x ∧ Old x

theorem old_match {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {a b : Lit} (ha : OldLit a) (hb : OldLit b) :
    pinCompatible (lockedOracle vs arcs) a b = pinCompatible (oracle vs arcs) a b := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact old_pairs_unchanged simple hx hy

theorem old_demand {i : Nat} {z : Lit} (used : z ∈ demand i) : OldLit z := by
  simp only [demand,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨_,rfl,old_pivot i⟩
  · exact ⟨_,rfl,old_risky i⟩
  · exact ⟨_,rfl,old_quiet i⟩

theorem old_host {i : Nat} {z : Lit} (used : z ∈ hostRow i) : OldLit z := by
  rcases List.mem_pair.mp used with rfl | rfl
  · exact ⟨_,rfl,old_main i⟩
  · exact ⟨_,rfl,old_other i⟩

private theorem old_target_literal {vs : List Nat} {s : Clause Nat} (row : s ∈ targetList vs)
    {z : Lit} (used : z ∈ s) : OldLit z := by
  rcases List.mem_append.mp row with main | guards
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp main
    exact old_demand used
  · have head : ∃ b, s = guardRow b ∧ Old b := by
      rcases List.mem_cons.mp guards with rfl | indexed
      · exact ⟨5,rfl,old_small (by decide)⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp indexed
        exact ⟨badge i,rfl,old_badge i⟩
    obtain ⟨b,rfl,old⟩ := head
    simp only [guardRow,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact ⟨_,rfl,old⟩
    · exact ⟨6,rfl,old_small (by decide)⟩
    · exact ⟨7,rfl,old_small (by decide)⟩

theorem bridge_stable {f : CNF Nat} (thin : Binary f) (rs : CNF Nat) (r : Clause Nat)
    (d : Lit) (a : Move) :
    Borrowed.stable (GuardImplicationTable.build (pinned f (positive 3))) rs r d a =
      Cached.stable (GuardImplicationTable.build f,positive 3) rs r d a := by
  have exactPair x y := pin_compatible_exact thin (positive 3) x y
  simp only [Borrowed.stable,Cached.stable,exactPair]

theorem stable_def (o : PinOracle) (rs : CNF Nat) (r : Clause Nat) (d : Lit) (m : Move) :
    Cached.stable o rs r d m = true ↔
      pinCompatible o m.2 m.2 = true ∧ ∀ s ∈ rs, s = r ∨ ∀ z ∈ s,
        pinCompatible o d z = false ∨ pinCompatible o m.1 z = false ∨ pinCompatible o m.2 z = true := by
  simp only [Cached.stable,Bool.and_eq_true_iff,List.all_eq_true,Bool.or_eq_true_iff,beq_iff_eq,Bool.not_eq_true']

theorem preserve_prior_stability {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {r : Clause Nat} {d : Lit} {m : Move} (hd : OldLit d) (hh : OldLit m.1) (ho : OldLit m.2) :
    Cached.stable (lockedOracle vs arcs) (targetList vs) r d m =
      Cached.stable (oracle vs arcs) (targetList vs) r d m := by
  apply Bool.eq_iff_iff.mpr
  rw [stable_def,stable_def,old_match simple ho ho]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  apply or_congr_right
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  have old := old_target_literal hs hz
  rw [old_match simple hd old,old_match simple hh old,old_match simple ho old]

theorem locked_output {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {q : Plan} (good : Valid (prepared vs arcs) q) {m : Move} (hm : m ∈ [q.2.1,q.2.2]) :
    m.2 ∈ remaining (target q) (dropped q) ∧
      Cached.stable (lockedOracle vs arcs) (targets vs) (target q) (dropped q) m = true := by
  have spec := good.outputs m hm
  rw [prepared_rows_exact simple] at spec
  change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
    (targets vs) (target q) (dropped q) m = true at spec
  rw [bridge_stable (locked_frame_binary vs arcs)] at spec
  exact spec

private theorem new_locks_listed (vs : List Nat) (b : Bool) : guardRow (lock b) ∈ targets vs := by
  apply List.mem_append_right
  cases b <;> simp [lockRows]

private theorem guard_not_demand (i z : Nat) : guardRow z ≠ demand i := by
  intro eq
  have h : 6 = risky i := congrArg (fun r => (r.getD 1 (positive 0)).1) eq
  unfold risky at h
  omega

private theorem other_than_ban_fits {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    (i : Nat) (b : Bool) :
    pinCompatible (lockedOracle vs arcs)
      (positive (banned (!b) i)) (positive (lock b)) = true := by
  apply (fits_lock simple (old_banned (!b) i) b).mpr
  intro j _
  cases b <;> simp only [banned,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
    pivot,risky,quiet] <;> omega

private theorem host_fits {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (j : Nat) (b : Bool) :
    pinCompatible (lockedOracle vs arcs) (positive (mainHost j)) (positive (lock b)) = true := by
  apply (fits_lock simple (old_main j) b).mpr
  intro i _
  cases b <;> simp only [banned,Bool.false_eq_true,ite_false,ite_true,pivot,risky,quiet,mainHost] <;> omega

private theorem forbidden_pivot {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) (b : Bool) :
    pinCompatible (lockedOracle vs arcs) (positive (pivot i)) (positive (lock b)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact ((fits_lock simple (old_pivot i) b).mp yes i hi).1 rfl

private theorem forbidden_output {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) (b : Bool) :
    pinCompatible (lockedOracle vs arcs) (positive (banned b i)) (positive (lock b)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact ((fits_lock simple (old_banned b i) b).mp yes i hi).2 rfl

private theorem chosen_host {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {q : Plan} (good : Valid (prepared vs arcs) q) :
    ∃ j, q.2.1.1 = positive (mainHost j) ∧ q.2.2.1 = positive (otherHost j) := by
  have seen := good.witness_selected
  rw [prepared_rows_exact simple] at seen
  obtain ⟨j,_,eq⟩ := List.mem_map.mp seen
  exact ⟨j,congrArg (fun r => r.getD 0 (positive 0)) eq.symm,
    congrArg (fun r => r.getD 1 (positive 0)) eq.symm⟩

private theorem exclude_drop_of_transfer {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (j : Nat) (hostEq : q.2.1.1 = positive (mainHost j))
    (retainedOutput : q.2.1.2 ∈ remaining (target q) (dropped q)) (targetEq : target q = demand i)
    (b : Bool) (checked : pinCompatible (lockedOracle vs arcs) (dropped q) (positive (lock b)) = true →
      pinCompatible (lockedOracle vs arcs) q.2.1.1 (positive (lock b)) = true →
      pinCompatible (lockedOracle vs arcs) q.2.1.2 (positive (lock b)) = true) :
    dropped q ≠ positive (banned (!b) i) := by
  intro trial
  rw [targetEq,trial] at retainedOutput
  rw [trial] at checked
  have output := checked (other_than_ban_fits simple i b) (hostEq ▸ host_fits simple j b)
  have retained : q.2.1.2 = positive (pivot i) ∨ q.2.1.2 = positive (banned b i) := by
    have onRow := (List.mem_filter.mp retainedOutput).1
    have notDropped := bne_iff_ne.mp (List.mem_filter.mp retainedOutput).2
    cases b <;> simp only [banned,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      demand,List.mem_cons,List.not_mem_nil,or_false] at onRow notDropped ⊢ <;> tauto
  rcases retained with eq | eq
  · rw [eq,forbidden_pivot simple hi b] at output
    contradiction
  · rw [eq,forbidden_output simple hi b] at output
    contradiction

theorem every_legal_deletion_is_pivot_of_transfers {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (catalog : witness q ∈ vs.map hostRow)
    (small : (remaining (target q) (dropped q)).length ≤ 2)
    (retainedOutput : q.2.1.2 ∈ remaining (target q) (dropped q)) (targetEq : target q = demand i)
    (checked : ∀ b, pinCompatible (lockedOracle vs arcs) (dropped q) (positive (lock b)) = true →
      pinCompatible (lockedOracle vs arcs) q.2.1.1 (positive (lock b)) = true →
      pinCompatible (lockedOracle vs arcs) q.2.1.2 (positive (lock b)) = true) :
    dropped q = positive (pivot i) := by
  obtain ⟨j,_,witnessEq⟩ := List.mem_map.mp catalog
  have hostEq : q.2.1.1 = positive (mainHost j) :=
    congrArg (fun r => r.getD 0 (positive 0)) witnessEq.symm
  have used : dropped q ∈ demand i := by
    by_contra outside
    have full : remaining (demand i) (dropped q) = demand i := by
      apply List.filter_eq_self.mpr
      intro lit seen
      exact bne_iff_ne.mpr fun eq => outside (eq ▸ seen)
    have short := small
    rw [targetEq,full] at short
    exact (by decide : ¬ (3 : Nat) ≤ 2) short
  simp only [demand,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with yes | riskyDrop | quietDrop
  · exact yes
  · exact False.elim (exclude_drop_of_transfer simple hi j hostEq retainedOutput targetEq false (checked false) riskyDrop)
  · exact False.elim (exclude_drop_of_transfer simple hi j hostEq retainedOutput targetEq true (checked true) quietDrop)

theorem every_legal_deletion_is_pivot {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (good : Valid (prepared vs arcs) q)
    (targetEq : target q = demand i) : dropped q = positive (pivot i) := by
  have catalog := good.witness_selected
  rw [prepared_rows_exact simple] at catalog
  obtain ⟨kept,stable⟩ := locked_output simple good (m := q.2.1) (by simp)
  apply every_legal_deletion_is_pivot_of_transfers simple hi catalog good.small kept targetEq
  rw [targetEq] at stable
  intro b dropFit hostFit
  exact stableTransfers stable (new_locks_listed vs b) (guard_not_demand i (lock b))
    (by simp [guardRow]) dropFit hostFit
private theorem hosts_in_catalog {q : Plan} {m : Move} (hm : m ∈ [q.2.1,q.2.2]) :
    m.1 ∈ witness q := by
  rcases List.mem_pair.mp hm with rfl | rfl <;> simp [witness]

theorem every_legal_plan_is_prescribed {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) {q : Plan} (good : Valid (prepared vs arcs) q)
    (targetEq : target q = demand i) : q = recipe i := by
  have deletion := every_legal_deletion_is_pivot simple hi good targetEq
  apply recipe_for_pivot_is_unique simple hi _ targetEq deletion
  have catalog := good.witness_selected
  rw [prepared_rows_exact simple] at catalog
  refine ⟨?_,?_,good.small,?_⟩
  · rw [old_rows_exact simple,targetEq]
    exact List.mem_append_left _ (List.mem_map_of_mem hi)
  · rw [old_rows_exact simple]
    exact catalog
  · intro m hm
    obtain ⟨kept,stable⟩ := locked_output simple good hm
    obtain ⟨j,_,witnessEq⟩ := List.mem_map.mp catalog
    have hostOld : OldLit m.1 := old_host (witnessEq ▸ hosts_in_catalog hm)
    have outputOld : OldLit m.2 := old_demand (targetEq ▸ (List.mem_filter.mp kept).1)
    have dropOld : OldLit (dropped q) := ⟨pivot i,deletion,old_pivot i⟩
    have unchanged := preserve_prior_stability (vs := vs) simple (r := target q) dropOld hostOld outputOld
    have spec := (stable_def ..).mp stable
    have onPrior : Cached.stable (lockedOracle vs arcs) (targetList vs) (target q) (dropped q) m = true :=
      (stable_def ..).mpr ⟨spec.1,fun s hs => spec.2 s (List.mem_append_left _ hs)⟩
    rw [old_rows_exact simple]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3)))
      (targetList vs) (target q) (dropped q) m = true
    rw [bridge_stable (binary_base vs arcs)]
    exact ⟨kept,unchanged ▸ onPrior⟩

theorem padding_fits {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    (x z : Nat) (pad : z = 6 ∨ z = 7) :
    pinCompatible (lockedOracle vs arcs) (positive x) (positive z) = true := by
  have prior {a b : Nat} (h : (a,b) ∈ restrictions vs arcs) :
      a ≠ z ∧ b ≠ z := by
    obtain ⟨_,_,a6,b6,a7,b7⟩ := noSpecialEndpoint h
    rcases pad with rfl | rfl
    · exact ⟨a6,b6⟩
    · exact ⟨a7,b7⟩
  have extraPad {e : Arc} (h : e ∈ extra vs) : e.1 ≠ z ∧ e.2 ≠ z := by
    obtain ⟨i,_,b,side⟩ := extra_shape.mp h
    cases b <;> rcases pad with rfl | rfl <;> rcases side with rfl | rfl <;>
      simp only [lock,banned,Bool.false_eq_true,ite_false,ite_true,pivot,risky,quiet] <;> omega
  apply (locked_pair_exact simple x z).mpr
  refine ⟨?_,?_⟩
  · intro edge
    rcases List.mem_append.mp edge with h | h
    · exact (prior h).2 rfl
    · exact (extraPad h).2 rfl
  · intro edge
    rcases List.mem_append.mp edge with h | h
    · exact (prior h).1 rfl
    · exact (extraPad h).1 rfl

theorem locked_recipe_move {i : Nat} {m : Move} (hm : m ∈ [(recipe i).2.1,(recipe i).2.2]) :
    OldLit m.1 ∧ OldLit m.2 := by
  rcases List.mem_pair.mp hm with rfl | rfl
  · exact ⟨⟨_,rfl,old_main i⟩,⟨_,rfl,old_risky i⟩⟩
  · exact ⟨⟨_,rfl,old_other i⟩,⟨_,rfl,old_quiet i⟩⟩

theorem prescribed_repair_remains_legal {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) : Valid (prepared vs arcs) (recipe i) := by
  have valid := every_prescribed_recipe_valid simple hi
  refine ⟨?_,?_,valid.small,?_⟩
  · rw [prepared_rows_exact simple]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  · rw [prepared_rows_exact simple]
    exact List.mem_map_of_mem hi
  · intro m hm
    obtain ⟨kept,stable⟩ := valid.outputs m hm
    rw [old_rows_exact simple] at stable
    change Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3)))
      (targetList vs) (demand i) (positive (pivot i)) m = true at stable
    rw [bridge_stable (binary_base vs arcs)] at stable
    obtain ⟨hostOld,outOld⟩ := locked_recipe_move hm
    have keptStable := (stable_def ..).mp
      ((preserve_prior_stability simple (r := demand i) ⟨_,rfl,old_pivot i⟩ hostOld outOld).symm ▸ stable)
    rw [prepared_rows_exact simple]
    change _ ∧ Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
      (targets vs) (demand i) (positive (pivot i)) m = true
    rw [bridge_stable (locked_frame_binary vs arcs)]
    refine ⟨kept,(stable_def ..).mpr ⟨keptStable.1,?_⟩⟩
    intro s hs
    rcases List.mem_append.mp hs with prior | added
    · exact keptStable.2 s prior
    · apply Or.inr
      obtain ⟨b,rfl⟩ : ∃ b, s = guardRow (lock b) := by
        rcases List.mem_pair.mp added with rfl | rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      intro z hz
      simp only [guardRow,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (forbidden_pivot simple hi b)
      · obtain ⟨x,eq,_⟩ := outOld
        exact Or.inr (Or.inr (eq ▸ padding_fits simple x 6 (Or.inl rfl)))
      · obtain ⟨x,eq,_⟩ := outOld
        exact Or.inr (Or.inr (eq ▸ padding_fits simple x 7 (Or.inr rfl)))

private theorem guards_unchanged {vs : List Nat} {arcs : List Arc} {l : Clause Nat}
    (h : ∀ z ∈ l, OldLit z) :
    Shared.check (lockedOracle vs arcs).1 l = Shared.check (oracle vs arcs).1 l := by
  classical
  let xs := l.map Prod.fst
  have names : ∀ x ∈ xs, Old x := by
    intro x used
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,rfl,old⟩ := h z hz
    exact old
  have positiveList : xs.map positive = l := by
    change (l.map Prod.fst).map positive = l
    rw [List.map_map]
    calc
      _ = l.map id := by
        apply List.map_congr_left
        intro z hz
        obtain ⟨v,rfl,_⟩ := h z hz
        rfl
      _ = l := List.map_id _
  apply Bool.eq_iff_iff.mpr
  change Shared.check (GuardImplicationTable.build ((edges vs arcs).map negativeRow)) l = true ↔
    Shared.check (GuardImplicationTable.build ((restrictions vs arcs).map negativeRow)) l = true
  rw [← positiveList,mutex_feasible,mutex_feasible]
  constructor
  · intro passes e used against
    exact passes e (List.mem_append_left _ used) against
  · intro passes e used against
    rcases List.mem_append.mp used with prior | added
    · exact passes e prior against
    · obtain ⟨i,_,b,side⟩ := extra_shape.mp added
      have second : e.2 = lock b := side.elim (congrArg Prod.snd) (congrArg Prod.snd)
      rw [second] at against
      exact names (lock b) against.2 b rfl

theorem locked_pair_preserves_graph {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i j : Nat) :
    Reachable.together (lockedOracle vs arcs) (recipe i) (recipe j) = true ↔ ¬ joined arcs i j := by
  rw [← prescribed_pair_exact (vs := vs) simple i j,Reachable.together_exact,Reachable.together_exact]
  apply or_congr_right
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  have guards : Shared.check (lockedOracle vs arcs).1
      (Reachable.antecedents (positive 3) (recipe i) (recipe j) m n) =
      Shared.check (oracle vs arcs).1
        (Reachable.antecedents (positive 3) (recipe i) (recipe j) m n) := by
    apply guards_unchanged
    intro z used
    simp only [Reachable.antecedents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3,rfl,old_small (by decide)⟩
    · exact ⟨pivot i,rfl,old_pivot i⟩
    · exact ⟨pivot j,rfl,old_pivot j⟩
    · exact (locked_recipe_move hm).1
    · exact (locked_recipe_move hn).1
  change (Shared.check (lockedOracle vs arcs).1 (Reachable.antecedents (positive 3) _ _ _ _) = true →
      pinCompatible (lockedOracle vs arcs) _ _ = true) ↔
    (Shared.check (oracle vs arcs).1 (Reachable.antecedents (positive 3) _ _ _ _) = true →
      pinCompatible (oracle vs arcs) _ _ = true)
  rw [guards,old_match simple (locked_recipe_move hm).2 (locked_recipe_move hn).2]

def alternative (i : Nat) : Plan :=
  ((demand i,positive (risky i)),((positive (mainHost i),positive (pivot i)),
    (positive (otherHost i),positive (pivot i))))

theorem original_allows_alternative {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {i : Nat} (hi : i ∈ vs) : Valid (oldPosition vs arcs) (alternative i) := by
  have pr : positive (pivot i) ≠ positive (risky i) := by
    intro eq
    have first : pivot i = risky i := congrArg Prod.fst eq
    unfold pivot risky at first
    omega
  have qr : positive (quiet i) ≠ positive (risky i) := by
    intro eq
    have first : quiet i = risky i := congrArg Prod.fst eq
    unfold quiet risky at first
    omega
  have kept : remaining (demand i) (positive (risky i)) = [positive (pivot i),positive (quiet i)] := by
    simp [remaining,demand,pr,qr]
  refine ⟨?_,?_,?_,?_⟩
  · rw [old_rows_exact simple]
    exact List.mem_append_left _ (List.mem_map_of_mem hi)
  · rw [old_rows_exact simple]
    exact List.mem_map_of_mem hi
  · change (remaining (demand i) (positive (risky i))).length ≤ 2
    simp [kept]
  · intro m hm
    have out : m.2 = positive (pivot i) := by
      rcases List.mem_pair.mp hm with rfl | rfl <;> rfl
    rw [old_rows_exact simple]
    change m.2 ∈ remaining (demand i) (positive (risky i)) ∧
      Borrowed.stable (GuardImplicationTable.build (pinned (base vs arcs) (positive 3)))
        (targetList vs) (demand i) (positive (risky i)) m = true
    rw [kept,bridge_stable (binary_base vs arcs)]
    refine ⟨by simp [out],stable_of (by rw [out]; exact safePivot simple _ _) ?_⟩
    intro s used _ z hz
    obtain ⟨a,rfl,_⟩ := old_target_literal used hz
    apply Or.inr
    rw [out]
    obtain ⟨no1,no2⟩ := (Realization.pair_exact simple a (pivot i)).mp (safePivot simple a i)
    exact (Realization.pair_exact simple (pivot i) a).mpr ⟨no2,no1⟩

theorem original_alternatives_never_conflict {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (i j : Nat) :
    Reachable.together (oracle vs arcs) (alternative i) (alternative j) = true := by
  apply (Reachable.together_exact ..).mpr
  apply Or.inr
  intro m hm n hn _
  rcases List.mem_pair.mp hm with rfl | rfl <;> rcases List.mem_pair.mp hn with rfl | rfl <;>
    exact safePivot simple (pivot i) j


/-- Choose any legal repair for each retained long target that admits a repair. -/
def FeasibleWithout (p : Borrowed.Position) (o : PinOracle) (removed : List Key) : Prop :=
  ∃ ps : List Plan,
    (∀ q ∈ ps, Valid p q) ∧
    (∀ r ∈ p.2.1, r ∉ removed → (∃ q, Valid p q ∧ target q = r) → ∃ q ∈ ps, target q = r) ∧
    ready o ps = true

def guardHeads (vs : List Nat) : List Nat := 5 :: (vs.map badge ++ [lock false,lock true])

private theorem targets_split (vs : List Nat) :
    targets vs = vs.map demand ++ (guardHeads vs).map guardRow := by
  simp [targets,targetList,guardHeads,lockRows,List.map_append,List.map_map,Function.comp_def,List.append_assoc]

theorem guard_head_not_pad {vs : List Nat} {z : Nat} (seen : z ∈ guardHeads vs) :
    z ≠ 6 ∧ z ≠ 7 := by
  simp only [guardHeads,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | hm | rfl | rfl
  · decide
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    unfold badge
    omega
  · decide
  · decide

def neutral (w z : Nat) : Plan :=
  ((guardRow z,positive z),((positive (mainHost w),positive 6),(positive (otherHost w),positive 6)))

theorem neutral_valid {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {w z : Nat} (hw : w ∈ vs) (hz : z ∈ guardHeads vs) : Valid (prepared vs arcs) (neutral w z) := by
  have listed : guardRow z ∈ targets vs := by
    rw [targets_split]
    exact List.mem_append_right _ (List.mem_map_of_mem hz)
  obtain ⟨h6,h7⟩ := guard_head_not_pad hz
  have kept : remaining (guardRow z) (positive z) = [positive 6,positive 7] := by
    simp [remaining,guardRow,positive,Ne.symm h6,Ne.symm h7]
  refine ⟨?_,?_,?_,?_⟩
  · rw [prepared_rows_exact simple]
    exact listed
  · rw [prepared_rows_exact simple]
    exact List.mem_map_of_mem hw
  · change (remaining (guardRow z) (positive z)).length ≤ 2
    simp [kept]
  · intro m hm
    have out : m.2 = positive 6 := by
      rcases List.mem_pair.mp hm with rfl | rfl <;> rfl
    rw [prepared_rows_exact simple]
    change m.2 ∈ remaining (guardRow z) (positive z) ∧
      Borrowed.stable (GuardImplicationTable.build (pinned (frame vs arcs) (positive 3)))
        (targets vs) (guardRow z) (positive z) m = true
    rw [bridge_stable (locked_frame_binary vs arcs),kept]
    refine ⟨by simp [out],stable_of (by rw [out]; exact locked_diagonal simple 6) ?_⟩
    intro s hs _ a ha
    have positiveA : ∃ x, a = positive x := by
      rw [targets_split] at hs
      rcases List.mem_append.mp hs with main | guard
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp main
        obtain ⟨x,hx,_⟩ := old_demand ha
        exact ⟨x,hx⟩
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp guard
        simp only [guardRow,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact ⟨_,rfl⟩
    obtain ⟨x,rfl⟩ := positiveA
    apply Or.inr
    rw [out]
    obtain ⟨one,two⟩ := (locked_pair_exact simple x 6).mp (padding_fits simple x 6 (Or.inl rfl))
    exact (locked_pair_exact simple 6 x).mpr ⟨two,one⟩

private def menu (vs : List Nat) : List Plan :=
  recipeList vs ++ (vs.take 1).flatMap fun w => (guardHeads vs).map (neutral w)

private theorem menu_class {vs : List Nat} {q : Plan} (seen : q ∈ menu vs) :
    (∃ i ∈ vs, q = recipe i) ∨ ∃ w ∈ vs, ∃ z ∈ guardHeads vs, q = neutral w z := by
  rcases List.mem_append.mp seen with main | aux
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp main
    exact Or.inl ⟨i,hi,rfl⟩
  · obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp aux
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp used
    exact Or.inr ⟨w,List.mem_of_mem_take hw,z,hz,rfl⟩

theorem neutral_output (w z : Nat) {m : Move} (hm : m ∈ [(neutral w z).2.1,(neutral w z).2.2]) :
    m.2 = positive 6 := by
  rcases List.mem_pair.mp hm with rfl | rfl <;> rfl

private theorem menu_positive_output {vs : List Nat} {q : Plan} (seen : q ∈ menu vs)
    {m : Move} (hm : m ∈ [q.2.1,q.2.2]) : ∃ x, m.2 = positive x := by
  rcases menu_class seen with ⟨i,_,rfl⟩ | ⟨w,_,z,_,rfl⟩
  · obtain ⟨x,hx,_⟩ := (locked_recipe_move hm).2
    exact ⟨x,hx⟩
  · exact ⟨6,neutral_output w z hm⟩

private theorem neutral_coexists {vs : List Nat} {arcs : List Arc} (simple : loopless arcs)
    {q : Plan} (used : q ∈ menu vs) (w z : Nat) :
    Reachable.together (lockedOracle vs arcs) q (neutral w z) = true ∧
    Reachable.together (lockedOracle vs arcs) (neutral w z) q = true := by
  constructor <;> apply (Reachable.together_exact ..).mpr <;> apply Or.inr
  · intro a ha b hb _
    obtain ⟨x,eq⟩ := menu_positive_output used ha
    rw [eq,neutral_output w z hb]
    exact padding_fits simple x 6 (Or.inl rfl)
  · intro a ha b hb _
    obtain ⟨x,eq⟩ := menu_positive_output used hb
    rw [eq,neutral_output w z ha]
    obtain ⟨one,two⟩ := (locked_pair_exact simple x 6).mp (padding_fits simple x 6 (Or.inl rfl))
    exact (locked_pair_exact simple 6 x).mpr ⟨two,one⟩

theorem flexible_omission_exact {vs : List Nat} {arcs : List Arc} (simple : loopless arcs) (removed : List Key) :
    FeasibleWithout (prepared vs arcs) (lockedOracle vs arcs) removed ↔
      ready (oracle vs arcs) (survivorsOf (recipeList vs) removed) = true := by
  constructor
  · rintro ⟨ps,valid,covers,compat⟩
    have required {i : Nat} (hi : i ∈ vs) (kept : demand i ∉ removed) : recipe i ∈ ps := by
      have listed : demand i ∈ (prepared vs arcs).2.1 := by
        rw [prepared_rows_exact simple,targets_split]
        exact List.mem_append_left _ (List.mem_map_of_mem hi)
      obtain ⟨q,hq,key⟩ := covers (demand i) listed kept ⟨recipe i,prescribed_repair_remains_legal simple hi,rfl⟩
      exact (every_legal_plan_is_prescribed simple hi (valid q hq) key) ▸ hq
    apply (ready_exact ..).mpr
    intro q hq r hr
    obtain ⟨iq,keepQ⟩ := List.mem_filter.mp hq
    obtain ⟨ir,keepR⟩ := List.mem_filter.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp iq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ir
    have selectedI := required hi (by simpa [target,recipe] using keepQ)
    have selectedJ := required hj (by simpa [target,recipe] using keepR)
    exact (prescribed_pair_exact simple i j).mpr ((locked_pair_preserves_graph simple i j).mp
      ((ready_exact ..).mp compat _ selectedI _ selectedJ))
  · intro compat
    refine ⟨survivorsOf (menu vs) removed,?_,?_,?_⟩
    · intro q used
      rcases menu_class (List.mem_filter.mp used).1 with ⟨i,hi,rfl⟩ | ⟨w,hw,z,hz,rfl⟩
      · exact prescribed_repair_remains_legal simple hi
      · exact neutral_valid simple hw hz
    · rintro key listed kept ⟨q,valid,_⟩
      rw [prepared_rows_exact simple,targets_split] at listed
      rcases List.mem_append.mp listed with main | aux
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp main
        refine ⟨recipe i,List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem hi),?_⟩,rfl⟩
        change (!removed.contains (demand i)) = true
        simp [kept]
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp aux
        have host := valid.witness_selected
        rw [prepared_rows_exact simple] at host
        cases vs with
        | nil => simp at host
        | cons w tail =>
          have wUsed : w ∈ (w :: tail).take 1 := by simp
          have menuUsed : neutral w z ∈ menu (w :: tail) := List.mem_append_right _
            (List.mem_flatMap.mpr ⟨w,wUsed,List.mem_map_of_mem hz⟩)
          refine ⟨neutral w z,List.mem_filter.mpr ⟨menuUsed,?_⟩,rfl⟩
          change (!removed.contains (guardRow z)) = true
          simp [kept]
    · apply (ready_exact ..).mpr
      intro q used r seen
      obtain ⟨qMenu,qKeep⟩ := List.mem_filter.mp used
      obtain ⟨rMenu,rKeep⟩ := List.mem_filter.mp seen
      rcases List.mem_append.mp qMenu with qMain | qAux
      · rcases List.mem_append.mp rMenu with rMain | rAux
        · have old := (ready_exact ..).mp compat q (List.mem_filter.mpr ⟨qMain,qKeep⟩)
            r (List.mem_filter.mpr ⟨rMain,rKeep⟩)
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp qMain
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp rMain
          exact (locked_pair_preserves_graph simple i j).mpr ((prescribed_pair_exact simple i j).mp old)
        · obtain ⟨w,_,aux⟩ := List.mem_flatMap.mp rAux
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp aux
          exact (neutral_coexists simple qMenu w z).1
      · obtain ⟨w,_,aux⟩ := List.mem_flatMap.mp qAux
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp aux
        exact (neutral_coexists simple rMenu w z).2

theorem mixed_rows_width_three (vs : List Nat) : ∀ r ∈ mixedRows vs, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with long | short
  · rw [targets_split] at long
    rcases List.mem_append.mp long with main | guards
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp main
      exact Nat.le_refl 3
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp guards
      exact Nat.le_refl 3
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp short
    exact Nat.le_succ 2

theorem added_row_counts (vs : List Nat) (arcs : List Arc) :
    (frame vs arcs).length = (base vs arcs).length + 4 * vs.length ∧
      (mixedRows vs).length = (mixed vs).length + 2 := by
  constructor
  · have added : (extra vs).length = 4 * vs.length := by
      induction vs with
      | nil => rfl
      | cons v tail ih =>
        have step : (extra (v :: tail)).length = 4 + (extra tail).length := by
          simp [extra,lockEdges,Nat.add_assoc]
          omega
        rw [step,ih,List.length_cons]
        omega
    simp [frame,base,edges,added]
  · simp [mixedRows,targets,lockRows,mixed]
    omega

#print axioms locked_pair_exact
#print axioms old_pairs_unchanged
#print axioms locked_frame_binary
#print axioms prepared_rows_exact
#print axioms every_legal_deletion_is_pivot
#print axioms every_legal_plan_is_prescribed
#print axioms prescribed_repair_remains_legal
#print axioms locked_pair_preserves_graph
#print axioms original_allows_alternative
#print axioms original_alternatives_never_conflict
#print axioms flexible_omission_exact
#print axioms mixed_rows_width_three
#print axioms added_row_counts

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible
