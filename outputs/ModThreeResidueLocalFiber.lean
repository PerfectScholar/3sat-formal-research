import ModThreeResidueLocalLift

/-! The obstruction gives a rank statement about any positive exact-one
presentation of one forbidden-residue gate, independent of pivot order. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (Models sumAt fromBool columns)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples models_iff)

set_option maxHeartbeats 6400000
set_option maxRecDepth 20000

abbrev Boundary := Bool × Bool × Bool

private def sample (pole : F) (k : Fin 4) : Boundary :=
  if pole = 0 then ![(true,false,false),(false,true,false),(false,false,true),(true,true,false)] k
  else if pole = 1 then ![(false,false,false),(true,true,false),(true,false,true),(false,true,true)] k
  else ![(false,false,false),(true,false,false),(false,true,false),(false,false,true)] k

private theorem sample_allowed : ∀ pole : F,∀ k : Fin 4,
    Allowed pole (sample pole k).1 (sample pole k).2.1 (sample pole k).2.2 := by
  decide +kernel

private def interpolate (pole : F) (s : Fin 4 → F) : Form :=
  let a := s 0
  let b := s 1
  let c := s 2
  let d := s 3
  if pole = 0 then ⟨d-b,d-a,c+d-a-b,a+b-d⟩
  else if pole = 1 then ⟨2*(b+c-d-a),2*(b+d-c-a),2*(c+d-b-a),a⟩
  else ⟨b-a,c-a,d-a,a⟩

private theorem interpolate_display : ∀ pole : F,
    interpolate pole (fun k => bit (sample pole k).1) = form pole .x ∧
    interpolate pole (fun k => bit (sample pole k).2.1) = form pole .y ∧
    interpolate pole (fun k => bit (sample pole k).2.2) = form pole .z := by
  decide +kernel

private def fieldValue (f : Form) (x y z : F) : F :=
  f.x * x + f.y * y + f.z * z + f.bias

private theorem interpolate_add (pole : F) (s t : Fin 4 → F) (x y z : F) :
    fieldValue (interpolate pole (fun k => s k + t k)) x y z =
      fieldValue (interpolate pole s) x y z + fieldValue (interpolate pole t) x y z := by
  by_cases p0 : pole = 0 <;> by_cases p1 : pole = 1 <;>
    simp [interpolate,fieldValue,p0,p1] <;> ring

private theorem interpolate_one (pole : F) (x y z : F) :
    fieldValue (interpolate pole (fun _ => 1)) x y z = 1 := by
  by_cases p0 : pole = 0 <;> by_cases p1 : pole = 1 <;>
    simp [interpolate,fieldValue,p0,p1]

def ExactBoundary (f : CNF Nat) (pole : F) (u v w : Nat) : Prop :=
  ∀ x y z : Bool,Allowed pole x y z ↔
    ∃ a : Nat → Bool,a u = x ∧ a v = y ∧ a w = z ∧ f.evalOne a = true

def Rigid (f : CNF Nat) (u v w : Nat) : Prop :=
  ∀ a b : Nat → F,Models (triples f) a → Models (triples f) b →
    a u = b u → a v = b v → a w = b w →
      ∀ i ∈ columns (triples f),a i = b i

private theorem row_scope {f : CNF Nat} {t : Nat × Nat × Nat} (used : t ∈ triples f) :
    t.1 ∈ columns (triples f) ∧ t.2.1 ∈ columns (triples f) ∧ t.2.2 ∈ columns (triples f) := by
  simp only [columns,List.mem_dedup,List.mem_flatMap]
  refine ⟨⟨t,used,?_⟩,⟨t,used,?_⟩,⟨t,used,?_⟩⟩ <;> simp [CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier.names]

private theorem affine_section {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w) :
    ∃ forms : Nat → Form, forms u = form pole .x ∧ forms v = form pole .y ∧
      forms w = form pole .z ∧ ∀ x y z : F,
        Models (triples f) (fun i => fieldValue (forms i) x y z) := by
  classical
  have canFill (k : Fin 4) := (exactBoundary _ _ _).mp (sample_allowed pole k)
  let witness (k : Fin 4) := Classical.choose (canFill k)
  have fits (k : Fin 4) := Classical.choose_spec (canFill k)
  let joined (i : Nat) : Form := interpolate pole (fun k => bit (witness k i))
  have xu : joined u = form pole .x := by
    have same : (fun k => bit (witness k u)) = fun k => bit (sample pole k).1 :=
      funext (fun k => congrArg bit (fits k).1)
    exact (congrArg (interpolate pole) same).trans (interpolate_display pole).1
  have yv : joined v = form pole .y := by
    have same : (fun k => bit (witness k v)) = fun k => bit (sample pole k).2.1 :=
      funext (fun k => congrArg bit (fits k).2.1)
    exact (congrArg (interpolate pole) same).trans (interpolate_display pole).2.1
  have zw : joined w = form pole .z := by
    have same : (fun k => bit (witness k w)) = fun k => bit (sample pole k).2.2 :=
      funext (fun k => congrArg bit (fits k).2.2.1)
    exact (congrArg (interpolate pole) same).trans (interpolate_display pole).2.2
  have fieldModel (a : Nat → Bool) (h : f.evalOne a = true) :
      Models (triples f) (fun i => bit (a i)) := by
    exact (models_iff shape positive a).mpr h
  refine ⟨joined,xu,yv,zw,fun x y z t ht => ?_⟩
  change fieldValue (joined t.1) x y z + fieldValue (joined t.2.1) x y z +
    fieldValue (joined t.2.2) x y z = 1
  have one : (fun k => bit (witness k t.1) + bit (witness k t.2.1) + bit (witness k t.2.2)) =
      (fun _ : Fin 4 => (1 : F)) := funext (fun k => fieldModel (witness k) (fits k).2.2.2 t ht)
  simp only [joined,← interpolate_add]
  rw [one,interpolate_one]

/-- The affine relaxation extends every field boundary, including any
Boolean boundary forbidden by the original gate. -/
theorem field_extends {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    (x y z : F) :
    ∃ a : Nat → F,a u = x ∧ a v = y ∧ a w = z ∧ Models (triples f) a := by
  obtain ⟨forms,hu,hv,hw,m⟩ := affine_section shape positive exactBoundary
  exact ⟨fun i => fieldValue (forms i) x y z,by simp [hu,form,fieldValue],
    by simp [hv,form,fieldValue],by simp [hw,form,fieldValue],m x y z⟩

/-- The auxiliary field coordinates cannot all be determined by the
three boundary coordinates on a positive exact-one presentation. -/
theorem not_rigid {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w) :
    ¬ Rigid f u v w := by
  classical
  intro rigid
  obtain ⟨joined,xu,yv,zw,interp⟩ := affine_section shape positive exactBoundary
  have fieldModel (a : Nat → Bool) (h : f.evalOne a = true) :
      Models (triples f) (fun i => bit (a i)) := (models_iff shape positive a).mpr h
  have interp_model (x y z : Bool) : Models (triples f) (fun i => (joined i).eval x y z) :=
    interp (bit x) (bit y) (bit z)
  let live (i : Nat) := i = u ∨ i = v ∨ i = w ∨ i ∈ columns (triples f)
  let forms (i : Nat) := if live i then joined i else form pole .low
  have uses (i : Nat) (h : live i) : forms i = joined i := ite_eq_left h
  have known (o : Observable) (i : Nat) (same : joined i = form pole o) (h : live i) :
      forms i = form pole o := (uses i h).trans same
  have first := known .x u xu (Or.inl rfl)
  have second := known .y v yv (Or.inr (Or.inl rfl))
  have third := known .z w zw (Or.inr (Or.inr (Or.inl rfl)))
  have no_two (b : Bool) : bit b ≠ 2 := by cases b <;> decide +kernel
  have legal (i : Nat) : BooleanOn pole (forms i) := by
    intro x y z allowed
    by_cases live_i : live i
    · rw [uses i live_i]
      have X : (joined u).eval x y z = bit x := by simp [xu,form,Form.eval]
      have Y : (joined v).eval x y z = bit y := by simp [yv,form,Form.eval]
      have Z : (joined w).eval x y z = bit z := by simp [zw,form,Form.eval]
      rcases live_i with rfl | rfl | rfl | used
      · rw [X]; exact no_two _
      · rw [Y]; exact no_two _
      · rw [Z]; exact no_two _
      · obtain ⟨a,ha,hb,hc,model⟩ := (exactBoundary x y z).mp allowed
        rw [rigid _ _ (interp_model x y z) (fieldModel a model)
          (by simpa [ha] using X) (by simpa [hb] using Y) (by simpa [hc] using Z) i used]
        exact no_two _
    · rw [show forms i = form pole .low from ite_eq_right live_i]
      simpa [form,Form.eval,bit] using no_two false
  have accepted (x y z : Bool) (_ : Allowed pole x y z) :
      Models (triples f) (fun i => (forms i).eval x y z) := by
    intro t ht
    obtain ⟨a,b,c⟩ := row_scope ht
    simp only [sumAt,uses t.1 (Or.inr (Or.inr (Or.inr a))),
      uses t.2.1 (Or.inr (Or.inr (Or.inr b))),
      uses t.2.2 (Or.inr (Or.inr (Or.inr c)))]
    exact interp_model x y z t ht
  apply no_exact_affine_witness shape positive pole u v w forms first second third legal accepted
  intro a h
  exact (exactBoundary (a u) (a v) (a w)).mpr ⟨a,rfl,rfl,rfl,h⟩

theorem nonzero_direction {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w) :
    ∃ d : Nat → F,d u = 0 ∧ d v = 0 ∧ d w = 0 ∧
      (∀ t ∈ triples f,sumAt t d = 0) ∧ ∃ i ∈ columns (triples f),d i ≠ 0 := by
  classical
  have moves := not_rigid shape positive exactBoundary
  unfold Rigid at moves
  push Not at moves
  obtain ⟨a,b,ma,mb,x,y,z,i,hi,ne⟩ := moves
  let d (i : Nat) : F := a i - b i
  refine ⟨d,sub_eq_zero.mpr x,sub_eq_zero.mpr y,sub_eq_zero.mpr z,?_,i,hi,sub_ne_zero.mpr ne⟩
  intro t ht
  have pa := ma t ht
  have pb := mb t ht
  simp only [sumAt] at pa pb
  simp only [sumAt,d]
  linear_combination pa - pb

theorem three_field_lifts {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    (a : Nat → F) (model : Models (triples f) a) :
    ∃ i ∈ columns (triples f),∃ lifts : F → Nat → F,
      (∀ c,Models (triples f) (lifts c) ∧ lifts c u = a u ∧ lifts c v = a v ∧ lifts c w = a w) ∧
        Function.Injective (fun c => lifts c i) := by
  obtain ⟨d,du,dv,dw,hom,i,hi,ne⟩ := nonzero_direction shape positive exactBoundary
  refine ⟨i,hi,fun c j => a j + c*d j,fun c => ⟨?_,by simp [du],by simp [dv],by simp [dw]⟩,?_⟩
  · intro t ht
    have base := model t ht
    have moved := hom t ht
    simp only [sumAt] at base moved ⊢
    linear_combination base + c*moved
  · intro x y same
    apply mul_right_cancel₀ ne
    exact add_left_cancel same

theorem atom_has_local_relation {q : ResidueReadouts.Input} {j : Nat} (fit : j < DenseCode.count q)
    (p : ResiduePairs.Entry) (scope : p.1 < q.1.length) (a : Nat → Bool) :
    value (DenseCode.atom q j p) (seed (DenseCode.width q) a) ≠ 2 ↔
      Allowed p.2 (a (DenseCode.left q p.1)) (a (DenseCode.right q p.1)) (a j) :=
  DenseCode.atom_exact fit p scope a

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift
