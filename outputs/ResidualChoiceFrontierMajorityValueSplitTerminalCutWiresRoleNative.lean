import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresRoleBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion

open SignedSharing (Form Triple Distinct encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Q := encQuery

theorem tag_poly (j : Nat) : ComputableInPolyTime (tag j) N N :=
  binary_add' (binary_mul' (const 16) id') (const j)

private theorem lifted_poly : ComputableInPolyTime lifted T T := by
  let endpoints := snd N E
  exact ((tag_poly 1).comp (fst N E)).prod
    (((tag_poly 2).comp endpoints.fst').prod ((tag_poly 3).comp endpoints.snd'))

private theorem gadget_poly (j : Nat) : ComputableInPolyTime (gadget j) N F := by
  let a := tag_poly 0
  let c := tag_poly (j+1)
  let l := tag_poly (j+4)
  let r := tag_poly (j+7)
  exact cons' (a.prod (c.prod l)) (cons' (c.prod (a.prod r)) (cons' (l.prod (c.prod r)) (const [])))

private theorem block_poly : ComputableInPolyTime block T F := by
  let e := snd N E
  have first := (gadget_poly 0).comp (fst N E)
  have second := (gadget_poly 1).comp e.fst'
  have third := (gadget_poly 2).comp e.snd'
  exact cons' lifted_poly (listAppend' (listAppend' first second) third)

theorem expanded_poly : ComputableInPolyTime expanded F F :=
  flatMapWithInput (f := fun (_ : Form) r => block r) id' (block_poly.comp (snd F T))

private theorem tether_poly : ComputableInPolyTime tether N T :=
  (const 10).prod ((const 11).prod id')

theorem transform_poly : ComputableInPolyTime transform Q Q := by
  let body := expanded_poly.comp (fst F E)
  let pins := snd F E
  have tied := (map tether_poly).comp (Pivot.names_poly.comp body)
  have rows := cons' (const (tether 12)) (listAppend' body tied)
  exact rows.prod (((tag_poly 0).comp pins.fst').prod ((tag_poly 0).comp pins.snd'))

def image (f : CNF Nat) : Query := transform (Anchors.stalledImage f)

theorem image_poly : ComputableInPolyTime image encCNF Q :=
  transform_poly.comp Anchors.image_poly

theorem image_exact (f : CNF Nat) : Pinned (image f) ↔ f ∈ NAEEUThreeSAT :=
  (transform_exact _).trans (Anchors.image_exact f)

private theorem source_pins_apart (f : CNF Nat) :
    (Anchors.stalledImage f).2.1 ≠ (Anchors.stalledImage f).2.2 := by
  change (2 : Nat) ≠ 3
  decide

def StalledConnected (q : Query) : Prop :=
  Distinct q.1 ∧ select q = none ∧ Anchors.saturated q = [] ∧ decide q = none ∧
    Ports.parts q.1 q.2 = [Ports.interiorNames q.1 q.2] ∧
    Ports.body q.1 (Ports.interiorNames q.1 q.2) = q.1

theorem image_stalled (f : CNF Nat) : StalledConnected (image f) :=
  ⟨transform_distinct _,transform_select_none _,transform_anchor_empty (source_pins_apart f),
    transform_declines (source_pins_apart f),transform_one_part _,transform_full_body _⟩

theorem image_declines (f : CNF Nat) : decide (image f) = none := (image_stalled f).2.2.2.1

def StalledConnectedPinned : Set Query := {q | StalledConnected q ∧ Pinned q}

theorem stalled_connected_reduction : PolyTimeReducible encCNF Q NAEEUThreeSAT StalledConnectedPinned :=
  ⟨image,image_poly,fun f => by
    change f ∈ NAEEUThreeSAT ↔ StalledConnected (image f) ∧ Pinned (image f)
    rw [and_iff_right (image_stalled f),image_exact]⟩

theorem stalled_connected_npHard : NPHard Q StalledConnectedPinned :=
  NAEEUThreeSAT_npComplete.2.trans stalled_connected_reduction

theorem P_eq_NP_of_stalled_connected_solver (answer : Query → Bool)
    (native : ComputableInPolyTime answer Q encBool)
    (spec : ∀ q,StalledConnected q → (answer q = true ↔ Pinned q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have inP : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨answer ∘ image,native.comp image_poly,fun f => ?_⟩
    exact (image_exact f).symm.trans (spec _ (image_stalled f)).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

def PinsEqualInAllModels (q : Query) : Prop :=
  ∀ a,SignedSharing.Source q.1 a → a q.2.1 = a q.2.2

theorem all_models_equal_iff_no_pinned (q : Query) : PinsEqualInAllModels q ↔ ¬ Pinned q := by
  constructor
  · intro equal
    rintro ⟨a,model,yes,no⟩
    exact Bool.noConfusion (yes.symm.trans ((equal a model).trans no))
  · intro impossible a model
    have pair := (Ports.boundary_exact q.1 q.2 a).mp ⟨a,model,rfl,rfl⟩
    exact pair.resolve_right impossible

def StalledConnectedEquality : Set Query := {q | StalledConnected q ∧ PinsEqualInAllModels q}

theorem stalled_connected_equality_coNPHard : coNPHard Q StalledConnectedEquality := by
  apply (NPHard.compl NAEEUThreeSAT_npComplete.2).trans
  refine ⟨image,image_poly,fun f => ?_⟩
  change f ∉ NAEEUThreeSAT ↔ StalledConnected (image f) ∧ PinsEqualInAllModels (image f)
  rw [and_iff_right (image_stalled f),all_models_equal_iff_no_pinned,image_exact]

theorem P_eq_NP_of_stalled_equality_test (check : Query → Bool)
    (native : ComputableInPolyTime check Q encBool)
    (spec : ∀ q,StalledConnected q → (check q = true ↔ PinsEqualInAllModels q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  refine P_eq_NP_of_stalled_connected_solver (fun q => !check q) (bool_not.comp native) ?_ enc
  intro q stalled
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr ((spec q stalled).trans (all_models_equal_iff_no_pinned q))).trans not_not


theorem expanded_three_row_comparison :
    decide (transform forced) = none ∧ decide (transform recentered) = none ∧
      ¬ Pinned (transform forced) ∧ Pinned (transform recentered) :=
  ⟨transform_declines (q := forced) (by decide),transform_declines (q := recentered) (by decide),
    fun bad => threeRows_opposite_answers.1 ((transform_exact forced).mp bad),
    (transform_exact recentered).mpr threeRows_opposite_answers.2⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion
