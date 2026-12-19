import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedEqualQuotientNative
import ResidualPhaseCommonQuotient
import ResidualHornPairSaturationNative
import ResidualTwoTerminalEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open SignedSharing (Form Triple Source)
open SignedPropagationSubstitution (signedValue)
open CommonQuotient (Plan lookup)
open GuardImplicationTable (Oracle)

set_option maxHeartbeats 900000

def Matches (f : CNF Nat) (x y : Nat) (flip : Bool) : Prop :=
  ∀ a, f.eval a = true → a x = signedValue (a y) flip

def Related (f : CNF Nat) (x y : Nat) : Prop := ∃ flip, Matches f x y flip

def test (o : Oracle) (x y : Nat) (flip : Bool) : Bool :=
  GuardImplicationTable.precedes o (x,true) (y,!flip) &&
  GuardImplicationTable.precedes o (y,!flip) (x,true)

theorem test_exact {s : State} (width : Width s) (x y : Nat) (b : Bool) :
    test (GuardImplicationTable.build s.1) x y b = true ↔ Matches s.1 x y b := by
  simp only [test,Bool.and_eq_true_iff,GuardImplicationTable.precedes_exact width,GuardAnchorOrder.Precedes,
    Literal.eval,beq_iff_eq,Matches]
  constructor
  · rintro ⟨forward,backward⟩ a yes
    specialize forward a yes
    specialize backward a yes
    cases b <;> cases hx : a x <;> cases hy : a y <;> simp_all [signedValue]
  · intro matchRows
    constructor <;> intro a good accepted
    · have h := matchRows a good
      cases b <;> cases hy : a y <;> simp_all [signedValue]
    · have h := matchRows a good
      cases b <;> cases hy : a y <;> simp_all [signedValue]

theorem related_refl (f : CNF Nat) (x : Nat) : Related f x x := ⟨false,fun _ _ => rfl⟩

theorem related_symm {f : CNF Nat} {x y : Nat} :
    Related f x y → Related f y x := by
  rintro ⟨b,matchRows⟩
  refine ⟨b,fun a h => ?_⟩
  have equal := matchRows a h
  cases b <;> cases hx : a x <;> cases hy : a y <;> simp_all [signedValue]

theorem related_trans {f : CNF Nat} {x y z : Nat} :
    Related f x y → Related f y z → Related f x z := by
  rintro ⟨b,xy⟩ ⟨c,yz⟩
  refine ⟨b != c,fun a h => ?_⟩
  rw [xy a h,yz a h]
  cases b <;> cases c <;> cases a z <;> rfl

def eligible (o : Oracle) (ks : List Nat) (x : Nat) : List Nat :=
  ks.filter fun y => test o x y false || test o x y true

def least (o : Oracle) (ks : List Nat) (x : Nat) : Nat := (eligible o ks x).foldl min x

def choose (o : Oracle) (ks : List Nat) (x : Nat) : Nat × Bool :=
  let y := least o ks x
  (y,!test o x y false)

def buildPlan (s : State) : Plan :=
  let o := GuardImplicationTable.build s.1
  let ks := Projected.keys s
  ks.map fun x => (x,choose o ks x)

def substitution (s : State) : SignedPropagationSubstitution.Substitution Nat :=
  lookup (buildPlan s)

private theorem eligible_iff {s : State} (width : Width s) (x y : Nat) :
    y ∈ eligible (GuardImplicationTable.build s.1) (Projected.keys s) x ↔
      y ∈ Projected.keys s ∧ Related s.1 x y := by
  simp only [eligible,List.mem_filter,Bool.or_eq_true,test_exact width]
  apply and_congr_right
  intro _
  exact ⟨fun h => h.elim (⟨false,·⟩) (⟨true,·⟩),by rintro ⟨b,h⟩; cases b <;> tauto⟩

theorem substitution_lookup {s : State} {x : Nat} (named : x ∈ Projected.keys s) :
    substitution s x = choose (GuardImplicationTable.build s.1) (Projected.keys s) x := by
  unfold substitution lookup
  cases eq : (buildPlan s).find? (fun p => p.1 == x) with
  | none =>
    exact ((List.find?_eq_none.mp eq) (x,choose (GuardImplicationTable.build s.1) (Projected.keys s) x)
      (List.mem_map_of_mem named) (by simp)).elim
  | some v =>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some eq)
    have yes := List.find?_some (p := fun (p : Nat × (Nat × Bool)) => p.1 == x) eq
    have key : y = x := beq_iff_eq.mp yes
    simp [key]

theorem substitution_spec {s : State} (width : Width s) {x : Nat} (named : x ∈ Projected.keys s) :
    (substitution s x).1 ∈ Projected.keys s ∧
    Matches s.1 x (substitution s x).1 (substitution s x).2 ∧
    ∀ y ∈ Projected.keys s, Related s.1 x y → (substitution s x).1 ≤ y := by
  rw [substitution_lookup named]
  let o := GuardImplicationTable.build s.1
  let ks := Projected.keys s
  let ys := eligible o ks x
  let t := least o ks x
  have foldEq : (x::ys).min? = some t := List.min?_cons'
  obtain ⟨arrives,lower⟩ := List.min?_eq_some_iff.mp foldEq
  have member : t ∈ ks ∧ Related s.1 x t := by
    rcases List.mem_cons.mp arrives with h | h
    · rw [h]
      exact ⟨named,related_refl _ _⟩
    · exact (eligible_iff width ..).mp h
  refine ⟨member.1,?_,fun y used hid => lower y (List.mem_cons_of_mem _ ((eligible_iff width ..).mpr ⟨used,hid⟩))⟩
  change Matches s.1 x t (!test o x t false)
  cases equal : test o x t false
  · obtain ⟨b,h⟩ := member.2
    cases b
    · have impossible := (test_exact width ..).mpr h
      rw [equal] at impossible
      contradiction
    · exact h
  · exact (test_exact width ..).mp equal

theorem class_exact {s : State} (width : Width s) {x y : Nat}
    (useX : x ∈ Projected.keys s) (useY : y ∈ Projected.keys s) :
    (substitution s x).1 = (substitution s y).1 ↔ Related s.1 x y := by
  obtain ⟨liveX,agreeX,minX⟩ := substitution_spec width useX
  obtain ⟨liveY,agreeY,minY⟩ := substitution_spec width useY
  have relX : Related s.1 x (substitution s x).1 := ⟨_,agreeX⟩
  have relY : Related s.1 y (substitution s y).1 := ⟨_,agreeY⟩
  constructor
  · intro same
    exact related_trans relX (related_symm (same.symm ▸ relY))
  · intro linked
    exact Nat.le_antisymm (minX _ liveY (related_trans linked relY))
      (minY _ liveX (related_trans (related_symm linked) relX))

theorem representative_fixed {s : State} (width : Width s) {x : Nat}
    (named : x ∈ Projected.keys s) :
    substitution s (substitution s x).1 = ((substitution s x).1,false) := by
  let y := (substitution s x).1
  obtain ⟨useY,valid,_⟩ := substitution_spec width named
  have fixed : (substitution s y).1 = y :=
    ((class_exact width named useY).mpr ⟨_,valid⟩).symm
  rw [substitution_lookup useY] at fixed ⊢
  change least (GuardImplicationTable.build s.1) (Projected.keys s) y = y at fixed
  change choose (GuardImplicationTable.build s.1) (Projected.keys s) y = (y,false)
  have accepted := (test_exact width y y false).mpr (fun _ _ => rfl)
  simp [choose,fixed,accepted]

def formula (s : State) : CNF Nat := s.1 ++ s.2.flatMap Anchors.rowCNF

theorem formula_model (s : State) (a : Nat → Bool) : (formula s).eval a = true ↔ Model s a := by
  simp only [formula,CNF.eval_append,Bool.and_eq_true_iff,CNF.eval_flatMap_eq_true_iff,Anchors.rowCNF_exact,Model,Source]

def contract (p : Plan) (f : CNF Nat) : CNF Nat :=
  HornPair.clean (SignedPropagationSubstitution.rewrite (lookup p) f)

def reduce (s : State) : CNF Nat := contract (buildPlan s) (formula s)

theorem reduce_model (s : State) (a : Nat → Bool) :
    (reduce s).eval a = true ↔ Model s (SignedPropagationSubstitution.restore (substitution s) a) := by
  rw [reduce,contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval,formula_model]
  rfl

theorem board_restores {s : State} (width : Width s) {a : Nat → Bool}
    (model : s.1.eval a = true) {x : Nat} (named : x ∈ Projected.keys s) :
    a x = SignedPropagationSubstitution.restore (substitution s) a x :=
  (substitution_spec width named).2.1 a model

theorem reduce_sat {s : State} (width : Width s) : (reduce s).Satisfiable ↔ Sat s := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(reduce_model s a).mp model⟩
  · rintro ⟨a,board,body⟩
    refine ⟨a,(reduce_model s a).mpr ⟨?_,?_⟩⟩
    · exact (CNF.eval_congr fun x hx => (board_restores width board
        (List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr hx)))).symm).trans board
    · intro r used
      have equal (x : Nat) (inRow : x ∈ Pivot.rowNames r) :
          SignedPropagationSubstitution.restore (substitution s) a x = a x := (board_restores width board
        (List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,used,inRow⟩)))).symm
      simpa only [SignedSharing.rowHolds,equal r.1 (by simp [Pivot.rowNames]),
        equal r.2.1 (by simp [Pivot.rowNames]),equal r.2.2 (by simp [Pivot.rowNames])] using body r used

def decide (s : State) : Option Bool := TwoTerminal.finishBinary (reduce s)

theorem decide_sound {s : State} (width : Width s) {b : Bool} (out : decide s = some b) :
    b = true ↔ Sat s := (TwoTerminal.finishBinary_sound out).trans (reduce_sat width)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient
