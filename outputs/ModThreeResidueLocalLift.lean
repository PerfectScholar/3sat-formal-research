import ModThreeResidueDenseNative
import ResidualScopeGuardStarTriangleFreePacketMasks
import Mathlib.Tactic.DeriveFintype

/-! A local positive exact-one lift of a ternary forbidden residue needs
more than Boolean coordinates which are affine functions of the boundary. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (Models sumAt fromBool)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples models_iff)

set_option maxHeartbeats 6400000
set_option maxRecDepth 20000

structure Form where
  x : F
  y : F
  z : F
  bias : F
  deriving DecidableEq, Fintype

def Form.eval (f : Form) (x y z : Bool) : F :=
  f.x * bit x + f.y * bit y + f.z * bit z + f.bias

def Allowed (pole : F) (x y z : Bool) : Prop := bit x + bit y + bit z ≠ pole

instance (pole : F) (x y z : Bool) : Decidable (Allowed pole x y z) :=
  inferInstanceAs (Decidable (_ ≠ _))

def BooleanOn (pole : F) (f : Form) : Prop :=
  ∀ x y z : Bool,Allowed pole x y z → f.eval x y z ≠ 2

instance (pole : F) (f : Form) : Decidable (BooleanOn pole f) :=
  inferInstanceAs (Decidable (∀ x y z : Bool,Allowed pole x y z → f.eval x y z ≠ 2))

inductive Observable
  | low | high | x | notX | y | notY | z | notZ | mask | notMask
  deriving DecidableEq

instance : Fintype Observable where
  elems := {.low,.high,.x,.notX,.y,.notY,.z,.notZ,.mask,.notMask}
  complete := by intro o; cases o <;> decide

def form (pole : F) : Observable → Form
  | .low => ⟨0,0,0,0⟩
  | .high => ⟨0,0,0,1⟩
  | .x => ⟨1,0,0,0⟩
  | .notX => ⟨-1,0,0,1⟩
  | .y => ⟨0,1,0,0⟩
  | .notY => ⟨0,-1,0,1⟩
  | .z => ⟨0,0,1,0⟩
  | .notZ => ⟨0,0,-1,1⟩
  | .mask => ⟨1,1,1,2-pole⟩
  | .notMask => ⟨-1,-1,-1,1-(2-pole)⟩

def separate (o : Observable) (x y z m : Bool) : Bool :=
  match o with
  | .low => false
  | .high => true
  | .x => x
  | .notX => !x
  | .y => y
  | .notY => !y
  | .z => z
  | .notZ => !z
  | .mask => m
  | .notMask => !m

theorem affine_classification :
    ∀ pole : F,∀ f : Form,BooleanOn pole f ↔ ∃ o : Observable,form pole o = f := by
  decide +kernel

theorem form_unique :
    ∀ pole : F,∀ a b : Observable, form pole a = form pole b → a = b := by
  decide +kernel

theorem separate_eval : ∀ pole : F,∀ (o : Observable) (x y z : Bool),
    Allowed pole x y z →
    bit (separate o x y z ((form pole .mask).eval x y z == 1)) = (form pole o).eval x y z := by
  decide +kernel

def AffineOne (pole : F) (a b c : Observable) (x y z : Bool) : Prop :=
  (form pole a).eval x y z + (form pole b).eval x y z + (form pole c).eval x y z = 1

instance (pole : F) (a b c : Observable) (x y z : Bool) :
    Decidable (AffineOne pole a b c x y z) := inferInstanceAs (Decidable (_ = _))

def SeparatedOne (a b c : Observable) (x y z m : Bool) : Prop :=
  bit (separate a x y z m) + bit (separate b x y z m) + bit (separate c x y z m) = 1

instance (a b c : Observable) (x y z m : Bool) :
    Decidable (SeparatedOne a b c x y z m) := inferInstanceAs (Decidable (_ = _))

/-- Once the mask is made independent, every valid positive local row
still holds at all settings of the four bits. -/
theorem positive_row_separates :
    ∀ pole : F,∀ a b c : Observable,
      (∀ x y z : Bool,Allowed pole x y z → AffineOne pole a b c x y z) →
        ∀ x y z m : Bool,SeparatedOne a b c x y z m := by
  decide +kernel

theorem exact_with_four_coordinates :
    ∀ pole : F,∀ x y z : Bool,Allowed pole x y z ↔
      ∃ m : Bool,bit x + bit y + bit z - bit m = pole - 2 := by
  decide +kernel

theorem forbidden_exists : ∀ pole : F,∃ x y z : Bool,¬Allowed pole x y z := by
  decide +kernel

private theorem field_bit (b : Bool) : fromBool b = bit b := by cases b <;> rfl

/-- Preserve the entire cube if a positive exact-one packet has a
single collection of affine Boolean witnesses on the accepted boundary. -/
theorem fills_cube {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    (pole : F) (u v w : Nat) (forms : Nat → Form)
    (xu : forms u = form pole .x) (yv : forms v = form pole .y)
    (zw : forms w = form pole .z) (legal : ∀ i,BooleanOn pole (forms i))
    (accepted : ∀ x y z : Bool,Allowed pole x y z →
      Models (triples f) (fun i => (forms i).eval x y z)) :
    ∀ x y z : Bool,∃ a : Nat → Bool,
      a u = x ∧ a v = y ∧ a w = z ∧ f.evalOne a = true := by
  classical
  let obs (i : Nat) : Observable := Classical.choose ((affine_classification pole _).mp (legal i))
  have written (i : Nat) : form pole (obs i) = forms i :=
    Classical.choose_spec ((affine_classification pole _).mp (legal i))
  have hx : obs u = .x := form_unique pole _ _ ((written u).trans xu)
  have hy : obs v = .y := form_unique pole _ _ ((written v).trans yv)
  have hz : obs w = .z := form_unique pole _ _ ((written w).trans zw)
  intro x y z
  let out (i : Nat) := separate (obs i) x y z false
  refine ⟨out,by simp [out,hx,separate],by simp [out,hy,separate],by simp [out,hz,separate],?_⟩
  apply (models_iff shape positive out).mp
  intro t ht
  have fits (a b c : Bool) (good : Allowed pole a b c) :
      AffineOne pole (obs t.1) (obs t.2.1) (obs t.2.2) a b c := by
    simp only [AffineOne,written]
    exact accepted a b c good t ht
  have row := positive_row_separates pole (obs t.1) (obs t.2.1) (obs t.2.2) fits x y z false
  simpa only [SeparatedOne,sumAt,Function.comp_apply,field_bit,out] using row

theorem no_exact_affine_witness {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    (pole : F) (u v w : Nat) (forms : Nat → Form)
    (xu : forms u = form pole .x) (yv : forms v = form pole .y)
    (zw : forms w = form pole .z) (legal : ∀ i,BooleanOn pole (forms i))
    (accepted : ∀ x y z : Bool,Allowed pole x y z →
      Models (triples f) (fun i => (forms i).eval x y z)) :
    ¬ (∀ a : Nat → Bool,f.evalOne a = true → Allowed pole (a u) (a v) (a w)) := by
  intro exactBoundary
  obtain ⟨x,y,z,off⟩ := forbidden_exists pole
  obtain ⟨a,hx,hy,hz,holds⟩ :=
    fills_cube shape positive pole u v w forms xu yv zw legal accepted x y z
  exact off (by simpa only [hx,hy,hz] using exactBoundary a holds)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift
