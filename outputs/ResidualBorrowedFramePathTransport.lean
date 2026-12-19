import ResidualBorrowedFramePathProtection

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)
open GuardImplicationTable (build)

set_option maxRecDepth 18000
set_option maxHeartbeats 1250000

def RowOver (boundary : Nat → Prop) (r : Clause Nat) : Prop := ∀ l ∈ r, boundary l.1

def FormulaOver (boundary : Nat → Prop) (f : CNF Nat) : Prop := ∀ r ∈ f, RowOver boundary r

def TransfersOver (boundary : Nat → Prop) (f g : CNF Nat) : Prop :=
  ∀ a, f.eval a = true → ∃ b, g.eval b = true ∧ ∀ v, boundary v → b v = a v

structure ModelsOver (boundary : Nat → Prop) (f g : CNF Nat) : Prop where
  leftBinary : Binary f
  rightBinary : Binary g
  forward : TransfersOver boundary f g
  backward : TransfersOver boundary g f

abbrev VisibleRow := RowOver Public
abbrev VisibleFormula := FormulaOver Public
abbrev transfersModels := TransfersOver Public
abbrev SameVisibleModels := ModelsOver Public

private theorem ModelsOver.symm {boundary : Nat → Prop} {f g : CNF Nat} (same : ModelsOver boundary f g) :
    ModelsOver boundary g f := ⟨same.rightBinary,same.leftBinary,same.backward,same.forward⟩

theorem retained_frame_models (count : Nat) (es : List Arc) (removed : List Key)
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2) :
    SameVisibleModels (retained removed (expand count es)) (projectedFrame count es removed) := by
  refine ⟨?_,projected_binary count es removed,?_,?_⟩
  · intro r hr
    exact expanded_binary count es r (retained_mem.mp hr).1
  · intro a ha
    exact ⟨a,projection_sound ha,fun _ _ => rfl⟩
  · intro a ha
    exact ⟨extend count removed a,projection_complete names ha,fun _ h => extend_public h⟩

section Boundary

variable {boundary : Nat → Prop}

private theorem keep_for_pins {f g : CNF Nat} (transfer : TransfersOver boundary f g)
    {r : Clause Nat} (visible : RowOver boundary r)
    (hit : ∃ a, f.eval a = true ∧ ∀ l ∈ r, a l.1 = l.2) :
    ∃ b, g.eval b = true ∧ ∀ l ∈ r, b l.1 = l.2 := by
  obtain ⟨a,body,on⟩ := hit
  obtain ⟨b,bb,eq⟩ := transfer a body
  refine ⟨b,bb,?_⟩
  intro l used
  rw [eq l.1 (visible l used)]
  exact on l used

theorem checks_agree_on_boundary {f g : CNF Nat} (same : ModelsOver boundary f g)
    {r : Clause Nat} (seen : RowOver boundary r) :
    Shared.check (build f) r = Shared.check (build g) r := by
  apply Bool.eq_iff_iff.mpr
  rw [Shared.pairwise_extend same.leftBinary,Shared.pairwise_extend same.rightBinary,
    viable_exact same.leftBinary,viable_exact same.rightBinary]
  exact ⟨keep_for_pins same.forward seen,keep_for_pins same.backward seen⟩

private theorem compatible_model {f : CNF Nat} (thin : Binary f) (x y : Lit) :
    Shared.compatible (build f) x y = true ↔
      ∃ a, f.eval a = true ∧ a x.1 = x.2 ∧ a y.1 = y.2 := by
  rw [Shared.compatible,Bool.not_eq_true',Bool.eq_false_iff]
  change ¬ (GuardImplicationTable.precedes (build f) x y.negate = true) ↔ _
  rw [GuardImplicationTable.precedes_exact thin]
  constructor
  · intro denied
    by_contra no
    apply denied
    intro a body left
    apply (Literal.eval_eq_true_iff ..).mpr
    exact (holds_negate a y).mpr fun right =>
      no ⟨a,body,(Literal.eval_eq_true_iff ..).mp left,right⟩
  · rintro ⟨a,body,left,right⟩ implies
    exact (holds_negate a y).mp
      ((Literal.eval_eq_true_iff ..).mp (implies a body ((Literal.eval_eq_true_iff ..).mpr left))) right

private theorem compatible_visible {f g : CNF Nat} (same : ModelsOver boundary f g)
    {x y : Lit} (hx : boundary x.1) (hy : boundary y.1) :
    Shared.compatible (build f) x y = Shared.compatible (build g) x y := by
  apply Bool.eq_iff_iff.mpr
  rw [compatible_model same.leftBinary,compatible_model same.rightBinary]
  have transport {p q} (law : TransfersOver boundary p q)
      (first : ∃ a, CNF.eval a p = true ∧ a x.1 = x.2 ∧ a y.1 = y.2) :
      ∃ b, CNF.eval b q = true ∧ b x.1 = x.2 ∧ b y.1 = y.2 := by
    obtain ⟨a,h,hx',hy'⟩ := first
    obtain ⟨b,model,eq⟩ := law a h
    exact ⟨b,model,(eq _ hx).trans hx',(eq _ hy).trans hy'⟩
  exact ⟨transport same.forward,transport same.backward⟩

private theorem pin_pairs_visible {f g : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    {x y : Lit} (hx : boundary x.1) (hy : boundary y.1) :
    pinCompatible (build f,positive 3) x y = pinCompatible (build g,positive 3) x y := by
  simp only [pinCompatible,compatible_visible same pinUsed hx,compatible_visible same pinUsed hy,
    compatible_visible same hx hy]

private theorem pinned_compatible_visible {f g : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    {x y : Lit} (hx : boundary x.1) (hy : boundary y.1) :
    Shared.compatible (build (pinned f (positive 3))) x y =
      Shared.compatible (build (pinned g (positive 3))) x y := by
  rw [← pin_compatible_exact same.leftBinary,← pin_compatible_exact same.rightBinary]
  exact pin_pairs_visible same pinUsed hx hy

private theorem retain_visible {ms : CNF Nat} (visible : FormulaOver boundary ms) (removed : List Key) :
    FormulaOver boundary (retained removed ms) := fun r hr => visible r (retained_mem.mp hr).1

private theorem prepared_rows_match {f g ms : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1) (scope : FormulaOver boundary ms)
    (removed : List Key) : (positionAfter f ms removed).2 = (positionAfter g ms removed).2 := by
  have matchTrim : (retained removed ms).map (Borrowed.trim (build (pinned f (positive 3)))) =
      (retained removed ms).map (Borrowed.trim (build (pinned g (positive 3)))) := by
    apply List.map_congr_left
    intro r listed
    apply List.filter_congr
    intro l hl
    have publicL := retain_visible scope removed r listed l hl
    exact pinned_compatible_visible same pinUsed publicL publicL
  simp only [positionAfter,Borrowed.prepare,matchTrim]

private theorem prepared_scope (f ms : CNF Nat) (scope : FormulaOver boundary ms) :
    FormulaOver boundary (Borrowed.prepare f ms).2.1 ∧ FormulaOver boundary (Borrowed.prepare f ms).2.2 ∧
      ∀ r ∈ (Borrowed.prepare f ms).2.1, 2 < r.length := by
  have keepsNames : FormulaOver boundary (ms.map (Borrowed.trim (build f))) := by
    intro r seen l hl
    obtain ⟨pre,hpre,rfl⟩ := List.mem_map.mp seen
    exact scope pre hpre l (List.mem_filter.mp hl).1
  refine ⟨?_,?_,?_⟩
  · intro r seen
    exact keepsNames r (List.mem_filter.mp seen).1
  · intro r seen
    exact keepsNames r (List.mem_filter.mp seen).1
  · intro r seen
    exact of_decide_eq_true (List.mem_filter.mp seen).2

private structure VisiblePlan (boundary : Nat → Prop) (q : Plan) : Prop where
  deletion : boundary (dropped q).1
  moves : ∀ m ∈ [q.2.1,q.2.2], boundary m.1.1 ∧ boundary m.2.1

private theorem valid_visible {f ms : CNF Nat} {removed : List Key} (scope : FormulaOver boundary ms)
    {q : Plan} (good : Valid (positionAfter f ms removed) q) : VisiblePlan boundary q := by
  obtain ⟨long,short,length⟩ := prepared_scope (pinned f (positive 3)) (retained removed ms) (retain_visible scope removed)
  have targetScope := long _ good.selected
  have witnessScope := short _ good.witness_selected
  have inside : dropped q ∈ target q := by
    by_contra absent
    have unchanged : remaining (target q) (dropped q) = target q := by
      apply List.filter_eq_self.mpr
      intro l used
      exact bne_iff_ne.mpr (fun eq => absent (eq ▸ used))
    have bound := good.small
    rw [unchanged] at bound
    exact (Nat.not_lt_of_ge bound) (length _ good.selected)
  refine ⟨targetScope _ inside,?_⟩
  intro m hm
  have fromWitness : m.1 ∈ witness q := by
    rcases List.mem_pair.mp hm with rfl | rfl <;> simp [witness]
  have out := (List.mem_filter.mp (good.outputs m hm).1).1
  exact ⟨witnessScope _ fromWitness,targetScope _ out⟩

private theorem stable_match {f g : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    {rs : CNF Nat} (scope : FormulaOver boundary rs) (r : Clause Nat)
    {d : Lit} (hd : boundary d.1) {m : Move} (ha : boundary m.1.1) (hb : boundary m.2.1) :
    Borrowed.stable (build (pinned f (positive 3))) rs r d m =
      Borrowed.stable (build (pinned g (positive 3))) rs r d m := by
  apply Bool.eq_iff_iff.mpr
  simp only [Borrowed.stable,Bool.and_eq_true_iff,pinned_compatible_visible same pinUsed hb hb,List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [Bool.or_eq_true_iff,Bool.or_eq_true_iff]
  apply or_congr_right
  simp only [List.all_eq_true]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  have publicZ := scope s hs z hz
  rw [pinned_compatible_visible same pinUsed hd publicZ,pinned_compatible_visible same pinUsed ha publicZ,
    pinned_compatible_visible same pinUsed hb publicZ]

private theorem valid_transport {f g ms : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1) (scope : FormulaOver boundary ms)
    {removed : List Key} {q : Plan} (good : Valid (positionAfter f ms removed) q) :
    Valid (positionAfter g ms removed) q := by
  have rows := prepared_rows_match same pinUsed scope removed
  obtain ⟨drop,move⟩ := valid_visible scope good
  have publicRows := (prepared_scope (pinned f (positive 3)) (retained removed ms)
    (retain_visible scope removed)).1
  refine ⟨?_,?_,good.small,?_⟩
  · rw [← rows]
    exact good.selected
  · rw [← rows]
    exact good.witness_selected
  · intro m hm
    obtain ⟨out,ok⟩ := good.outputs m hm
    obtain ⟨old,new⟩ := move m hm
    have compatible := stable_match same pinUsed publicRows (target q) drop old new
    rw [← rows]
    change _ ∧ Borrowed.stable (build (pinned g (positive 3))) (positionAfter f ms removed).2.1
      (target q) (dropped q) m = true
    exact ⟨out,compatible ▸ ok⟩

private theorem together_match {f g : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    {p q : Plan} (hp : VisiblePlan boundary p) (hq : VisiblePlan boundary q) :
    Reachable.together (build f,positive 3) p q = Reachable.together (build g,positive 3) p q := by
  apply Bool.eq_iff_iff.mpr
  rw [Reachable.together_exact,Reachable.together_exact]
  apply or_congr_right
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  obtain ⟨mOld,mNew⟩ := hp.moves m hm
  obtain ⟨nOld,nNew⟩ := hq.moves n hn
  have guard : RowOver boundary (Reachable.antecedents (positive 3) p q m n) := by
    intro l used
    simp only [Reachable.antecedents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact pinUsed
    · exact hp.deletion
    · exact hq.deletion
    · exact mOld
    · exact nOld
  change (Shared.check (build f) (Reachable.antecedents (positive 3) p q m n) = true →
      pinCompatible (build f,positive 3) m.2 n.2 = true) ↔
    (Shared.check (build g) (Reachable.antecedents (positive 3) p q m n) = true →
      pinCompatible (build g,positive 3) m.2 n.2 = true)
  rw [checks_agree_on_boundary same guard,pin_pairs_visible same pinUsed mNew nNew]

private theorem after_transport {f g ms : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    (scope : FormulaOver boundary ms) (removed : List Key) (ok : After f ms removed) : After g ms removed := by
  obtain ⟨ps,valid,covers,readyBefore⟩ := ok
  have rows := prepared_rows_match same pinUsed scope removed
  refine ⟨ps,fun q hq => valid_transport same pinUsed scope (valid q hq),?_,?_⟩
  · rintro r hr uncut ⟨q,hq,key⟩
    have inOld : r ∈ (positionAfter f ms removed).2.1 := by rwa [rows]
    exact covers r inOld uncut ⟨q,valid_transport same.symm pinUsed scope hq,key⟩
  · apply (ready_exact ..).mpr
    intro q hq r hr
    have eq := together_match same pinUsed (valid_visible scope (valid q hq)) (valid_visible scope (valid r hr))
    exact eq ▸ (ready_exact ..).mp readyBefore q hq r hr

theorem after_agrees_on_boundary {f g ms : CNF Nat} (same : ModelsOver boundary f g) (pinUsed : boundary (positive 3).1)
    (scope : FormulaOver boundary ms) (removed : List Key) : After f ms removed ↔ After g ms removed :=
  ⟨after_transport same pinUsed scope removed,after_transport same.symm pinUsed scope removed⟩

end Boundary

private theorem pin_public : Public (positive 3).1 := by unfold Public; decide

theorem visible_checks_match {f g : CNF Nat} (same : SameVisibleModels f g)
    {r : Clause Nat} (seen : VisibleRow r) :
    Shared.check (build f) r = Shared.check (build g) r :=
  checks_agree_on_boundary same seen

theorem after_agrees_on_visible_models {f g ms : CNF Nat} (same : SameVisibleModels f g)
    (scope : VisibleFormula ms) (removed : List Key) : After f ms removed ↔ After g ms removed :=
  after_agrees_on_boundary same pin_public scope removed

/-- Both parts of the input are pruned with the same list of charged keys. -/
def AfterBoth (f ms : CNF Nat) (removed : List Key) : Prop := After (retained removed f) ms removed

theorem projected_after_exact (count : Nat) (es : List Arc) {ms : CNF Nat} (removed : List Key)
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2) (scope : VisibleFormula ms) :
    AfterBoth (expand count es) ms removed ↔ After (projectedFrame count es removed) ms removed :=
  after_agrees_on_visible_models (retained_frame_models count es removed names) scope removed

theorem bounded_after_exact (count : Nat) (es : List Arc) {ms : CNF Nat} {removed : List Key}
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2) (scope : VisibleFormula ms)
    (within : removed.length < count) :
    AfterBoth (expand count es) ms removed ↔ After (es.map negativeRow) ms removed := by
  rw [projected_after_exact count es removed names scope,budget_preserves_frame es within]

#print axioms retained_frame_models
#print axioms visible_checks_match
#print axioms after_agrees_on_visible_models
#print axioms projected_after_exact
#print axioms bounded_after_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection
