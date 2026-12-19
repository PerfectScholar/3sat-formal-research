import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearShape
import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresRoleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Q := encPair F E

theorem master_poly : ComputableInPolyTime master N N := binary_pair' (const 0) id'

private theorem rowCode_poly : ComputableInPolyTime rowCode T N :=
  binary_pair' (fst N E) (binary_pair' (snd N E).fst' (snd N E).snd')

private theorem column_poly (j : Nat) : ComputableInPolyTime (fun r => column r j) T N := by
  cases j with
  | zero => exact fst N E
  | succ j =>
    cases j with
    | zero => exact (snd N E).fst'
    | succ j => exact (snd N E).snd'

theorem wireName_poly (j k : Nat) : ComputableInPolyTime (fun r => wireName r j k) T N := by
  unfold wireName
  by_cases zero : k = 0
  · simp only [zero,ite_true]
    exact binary_pair' (const 0) (column_poly j)
  · simp only [zero,ite_false]
    exact binary_pair' (binary_add' (binary_pair' (const (6*j+k)) rowCode_poly) (const 1)) (column_poly j)

private theorem lift_poly : ComputableInPolyTime lifted T T :=
  (wireName_poly 0 1).prod ((wireName_poly 1 1).prod (wireName_poly 2 1))

private theorem emitCopyRow_poly (j : Nat) (r : Triple) :
    ComputableInPolyTime (fun t => Pivot.rename (wireName t j) r) T T :=
  (wireName_poly j r.1).prod ((wireName_poly j r.2.1).prod (wireName_poly j r.2.2))

private theorem copy_poly (j : Nat) : ComputableInPolyTime (fun r => copy r j) T F := by
  unfold copy gadgetRows
  exact cons' (emitCopyRow_poly j (0,2,6)) (cons' (emitCopyRow_poly j (4,5,0))
    (cons' (emitCopyRow_poly j (1,2,4)) (cons' (emitCopyRow_poly j (6,1,5))
      (cons' (emitCopyRow_poly j (2,3,5)) (cons' (emitCopyRow_poly j (3,4,6)) (const []))))))

private theorem block_poly : ComputableInPolyTime block T F :=
  cons' lift_poly (listAppend' (listAppend' (copy_poly 0) (copy_poly 1)) (copy_poly 2))

theorem expanded_poly : ComputableInPolyTime expanded F F :=
  flatMapWithInput (f := fun (_ : Form) r => block r) id' (block_poly.comp (snd F T))

theorem transform_poly : ComputableInPolyTime transform Q Q :=
  (expanded_poly.comp (fst F E)).prod
    ((master_poly.comp (snd F E).fst').prod (master_poly.comp (snd F E).snd'))

theorem transform_anchor_empty {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Anchors.saturated (transform q) = [] := by
  apply Anchors.saturated_empty
  apply Anchors.advance_empty
  · rintro ⟨x,y,z⟩ used
    exact (row_distinct (expanded_linear q.1) used).2.2
  · intro t used both
    exact apart (expanded_at_most_one_master used both.1 both.2)

private theorem colour_of_private (q : Query) (r : Triple) (j : Nat) :
    Anchors.colour (transform q,[]) (wireName r j 1) = none := by
  change (if Merge.connected [] (master q.2.1) (wireName r j 1) then some true else
    if Merge.connected [] (master q.2.2) (wireName r j 1) then some false else none) = none
  simp [Anchors.empty_connected,Ne.symm (private_ne_master r j (by decide : (1 : Nat) ≠ 0) q.2.1),
    Ne.symm (private_ne_master r j (by decide : (1 : Nat) ≠ 0) q.2.2)]

theorem lifted_row_retains (q : Query) {r : Triple} (used : r ∈ q.1) :
    Anchors.rowResidual (transform q,[]) (lifted r) = Anchors.rowCNF (lifted r) := by
  have shape := row_distinct (expanded_linear q.1)
    (show (wireName r 0 1,wireName r 1 1,wireName r 2 1) ∈ expanded q.1 from lift_used used)
  have noImplied : Anchors.implied (transform q,[]) (lifted r) = false := by
    change (Merge.connected [] (wireName r 0 1) (wireName r 1 1) ||
      Merge.connected [] (wireName r 0 1) (wireName r 2 1)) = false
    simp [Bool.eq_false_iff,Anchors.empty_connected,shape.1,shape.2.1]
  rw [Anchors.rowResidual,ite_eq_right (by simp [noImplied])]
  simp [Anchors.rowCNF,lifted,Anchors.clauseResidual,colour_of_private]

theorem transform_wide {q : Query} (present : q.1 ≠ []) :
    Anchors.narrow (Anchors.compile (transform q,[])) = false := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ present
  let widthThree : Clause Nat := [((lifted r).1,false),((lifted r).2.1,true),((lifted r).2.2,true)]
  have one : widthThree ∈ Anchors.rowResidual (transform q,[]) (lifted r) := by
    rw [lifted_row_retains q used]
    exact List.mem_cons_self
  have includes : widthThree ∈ Anchors.compile (transform q,[]) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨lifted r,lift_used used,one⟩)
  exact Bool.eq_false_iff.mpr (fun narrow => by
    have impossible := Anchors.narrow_exact.mp narrow widthThree includes
    exact (by decide : ¬ (3 : Nat) ≤ 2) impossible)

theorem transform_anchor_declines {q : Query} (apart : q.2.1 ≠ q.2.2) (present : q.1 ≠ []) :
    Anchors.decide (transform q) = none := by
  have separated : (transform q).2.1 ≠ (transform q).2.2 :=
    fun same => apart (master_injective same)
  simp only [Anchors.decide,transform_anchor_empty apart,Anchors.empty_connected,ite_eq_right separated,
    transform_wide present,Bool.false_eq_true,ite_false]

def JointFixed (q : Query) : Prop := Linear q.1 ∧ Anchors.decide q = none

theorem joint_static_fixed {q : Query} (h : JointFixed q) : Static.Ground.run q = q :=
  static_eq_of_linear h.1

private theorem no_wire {f : Form} (shape : Linear f) {r s : Triple}
    (rIn : r ∈ f) (sIn : s ∈ f) (hit : Wires.wire r s = true) : False := by
  obtain ⟨apart,w,_,back⟩ := (Wires.wire_exact r s).mp hit
  have atR : Pivot.mentions r r.1 = true := (Pivot.mentions_exact ..).mpr (Or.inl rfl)
  have atS : Pivot.mentions s r.1 = true := by
    apply (Pivot.mentions_exact ..).mpr
    rcases (Wires.tailOf_exact ..).mp back with ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨a,model,low,high⟩ := separates_incident shape apart
  have eq := Wires.wire_sound hit (model _ (List.mem_filter.mpr ⟨rIn,atR⟩))
    (model _ (List.mem_filter.mpr ⟨sIn,atS⟩))
  exact Bool.noConfusion (low.symm.trans (eq.trans high))

theorem wires_core_eq_of_linear {q : Query} (shape : Linear q.1) : Wires.core q = q := by
  have firstNone : Wires.first q.1 = none := by
    cases h : Wires.first q.1 with
    | none => rfl
    | some pair =>
      rcases pair with ⟨r,s⟩
      obtain ⟨rIn,sIn,hit⟩ := Wires.first_hit h
      exact (no_wire shape rIn sIn hit).elim
  have clean := ((IncidentEquality.select_none q).mp (select_none_of_linear shape)).1
  have fixed : Wires.step q = q := by simp [Wires.step,Wires.select,clean,firstNone]
  exact Function.iterate_fixed fixed _

theorem joint_wires_declines {q : Query} (h : JointFixed q) : Wires.decide q = none := by
  unfold Wires.decide
  rw [wires_core_eq_of_linear h.1]
  exact h.2

def image (f : CNF Nat) : Query := transform (Anchors.stalledImage f)

theorem image_poly : ComputableInPolyTime image encCNF Q :=
  transform_poly.comp Anchors.image_poly

theorem image_exact (f : CNF Nat) : Pinned (image f) ↔ f ∈ NAEEUThreeSAT :=
  (transform_exact _).trans (Anchors.image_exact f)

theorem image_joint_fixed (f : CNF Nat) : JointFixed (image f) := by
  have apart : (Anchors.stalledImage f).2.1 ≠ (Anchors.stalledImage f).2.2 := by
    change (2 : Nat) ≠ 3
    decide
  have present : (Anchors.stalledImage f).1 ≠ [] := by
    simp [Anchors.stalledImage,Ports.joined,Ports.wire]
  exact ⟨expanded_linear _,transform_anchor_declines apart present⟩

def JointFixedPinned : Set Query := {q | JointFixed q ∧ Pinned q}

theorem joint_reduction : PolyTimeReducible encCNF Q NAEEUThreeSAT JointFixedPinned :=
  ⟨image,image_poly,fun f => by
    change _ ↔ JointFixed (image f) ∧ Pinned (image f)
    rw [and_iff_right (image_joint_fixed f),image_exact]⟩

theorem joint_npHard : NPHard Q JointFixedPinned :=
  NAEEUThreeSAT_npComplete.2.trans joint_reduction

theorem P_eq_NP_of_joint_fixed_solver (answer : Query → Bool)
    (native : ComputableInPolyTime answer Q encBool)
    (spec : ∀ q, JointFixed q → (answer q = true ↔ Pinned q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have inP : NAEEUThreeSAT ∈ P encCNF :=
    ⟨answer ∘ image,native.comp image_poly,
      fun f => (image_exact f).symm.trans (spec _ (image_joint_fixed f)).symm⟩
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

def JointFixedEquality : Set Query :=
  {q | JointFixed q ∧ Wires.RoleExpansion.PinsEqualInAllModels q}

theorem joint_equality_coNPHard : coNPHard Q JointFixedEquality := by
  apply (NPHard.compl NAEEUThreeSAT_npComplete.2).trans
  refine ⟨image,image_poly,fun f => ?_⟩
  change f ∉ NAEEUThreeSAT ↔ JointFixed (image f) ∧ Wires.RoleExpansion.PinsEqualInAllModels (image f)
  rw [and_iff_right (image_joint_fixed f),Wires.RoleExpansion.all_models_equal_iff_no_pinned,image_exact]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
