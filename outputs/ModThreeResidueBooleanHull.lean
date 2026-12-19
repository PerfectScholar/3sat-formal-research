import ModThreeResidueLocalPackets
import Mathlib.Algebra.BigOperators.Ring.List

/-! Finite affine dependencies on the accepted Boolean boundary at each
pole lift to a nonzero direction in the affine hull of the Boolean models. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (columns sumAt fromBool)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples models_iff)

set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

abbrev Circuit := List (Boundary × F)
abbrev Terms := List (Nat × F)

def circuits (pole : F) : List Circuit :=
  if pole = 0 then
    [[((false,true,true),1),((true,false,false),1),((false,false,true),-1),((true,true,false),-1)],
     [((true,false,true),1),((false,true,false),1),((false,false,true),-1),((true,true,false),-1)]]
  else if pole = 1 then
    [[((true,true,true),1),((false,false,false),-1),((true,true,false),1),((true,false,true),1),
      ((false,true,true),1)]]
  else
    [[((true,true,true),1),((false,false,false),-1),((true,false,false),-1),((false,true,false),-1),
      ((false,false,true),-1)]]

def residual (c : Circuit) (read : Boundary → Bool) : F :=
  (c.map fun p => p.2 * bit (read p.1)).sum

def AnnihilatesBoundary (pole : F) (c : Circuit) : Prop :=
  (c.map Prod.snd).sum = 0 ∧ residual c Prod.fst = 0 ∧
    residual c (fun p => p.2.1) = 0 ∧ residual c (fun p => p.2.2) = 0 ∧
    c.length ≤ (if pole = 0 then 4 else 5) ∧
    ∀ p ∈ c,Allowed pole p.1.1 p.1.2.1 p.1.2.2

instance (pole : F) (c : Circuit) : Decidable (AnnihilatesBoundary pole c) := by
  unfold AnnihilatesBoundary
  exact inferInstance

theorem circuits_boundary :
    ∀ pole : F,∀ c ∈ circuits pole,AnnihilatesBoundary pole c := by
  decide +kernel

def Follows (pole : F) (read : Boundary → Bool) (o : Observable) : Prop :=
  ∀ p : Boundary,Allowed pole p.1 p.2.1 p.2.2 →
    bit (read p) = (form pole o).eval p.1 p.2.1 p.2.2

instance (pole : F) (read : Boundary → Bool) (o : Observable) : Decidable (Follows pole read o) := by
  unfold Follows
  exact inferInstance

theorem circuit_classification :
    ∀ pole : F,∀ read : Boundary → Bool,
      (∀ c ∈ circuits pole,residual c read = 0) → ∃ o : Observable,Follows pole read o := by
  decide +kernel

def WitnessFamily (f : CNF Nat) (pole : F) (u v w : Nat)
    (a : Boundary → Nat → Bool) : Prop :=
  ∀ p : Boundary,Allowed pole p.1 p.2.1 p.2.2 →
    a p u = p.1 ∧ a p v = p.2.1 ∧ a p w = p.2.2 ∧ f.evalOne (a p) = true

def direction (a : Boundary → Nat → Bool) (c : Circuit) (i : Nat) : F :=
  residual c (fun p => a p i)

private theorem follows_coordinates :
    ∀ pole : F,∀ o : Observable,
      (Follows pole Prod.fst o → o = .x) ∧
      (Follows pole (fun p => p.2.1) o → o = .y) ∧
      (Follows pole (fun p => p.2.2) o → o = .z) := by
  decide +kernel

private theorem term_scope {f : CNF Nat} {t : Nat × Nat × Nat} (used : t ∈ triples f) :
    t.1 ∈ columns (triples f) ∧ t.2.1 ∈ columns (triples f) ∧ t.2.2 ∈ columns (triples f) := by
  simp only [columns,List.mem_dedup,List.mem_flatMap]
  refine ⟨⟨t,used,?_⟩,⟨t,used,?_⟩,⟨t,used,?_⟩⟩ <;>
    simp [CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier.names]

/-- A lift exact on its Boolean boundary must separate some boundary circuit
on a live coordinate, regardless of how its Boolean witnesses are chosen. -/
theorem separates_circuit
    {f : CNF Nat} (shape : f.IsExactThreeDistinct) (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    {a : Boundary → Nat → Bool} (witness : WitnessFamily f pole u v w a) :
    ∃ c ∈ circuits pole,∃ i ∈ columns (triples f),direction a c i ≠ 0 := by
  classical
  by_contra missing
  push Not at missing
  let live (i : Nat) := i = u ∨ i = v ∨ i = w ∨ i ∈ columns (triples f)
  have observed (i : Nat) : ∃ o : Observable,Follows pole (fun p => a p i) o ∨ ¬ live i := by
    by_cases scope : live i
    · rcases scope with rfl | rfl | rfl | used
      · exact ⟨.x,Or.inl fun p hp => by simpa [form,Form.eval] using congrArg bit (witness p hp).1⟩
      · exact ⟨.y,Or.inl fun p hp => by simpa [form,Form.eval] using congrArg bit (witness p hp).2.1⟩
      · exact ⟨.z,Or.inl fun p hp => by simpa [form,Form.eval] using congrArg bit (witness p hp).2.2.1⟩
      · obtain ⟨o,follows⟩ := circuit_classification pole (fun p => a p i) (fun c hc => missing c hc i used)
        exact ⟨o,Or.inl follows⟩
    · exact ⟨.low,Or.inr scope⟩
  let o (i : Nat) := Classical.choose (observed i)
  have reads (i : Nat) (used : live i) : Follows pole (fun p => a p i) (o i) :=
    (Classical.choose_spec (observed i)).resolve_right (fun h => h used)
  have dx : o u = .x := (follows_coordinates pole _).1 (by
    intro p hp
    simpa [(witness p hp).1] using reads u (Or.inl rfl) p hp)
  have dy : o v = .y := (follows_coordinates pole _).2.1 (by
    intro p hp
    simpa [(witness p hp).2.1] using reads v (Or.inr (Or.inl rfl)) p hp)
  have dz : o w = .z := (follows_coordinates pole _).2.2 (by
    intro p hp
    simpa [(witness p hp).2.2.1] using reads w (Or.inr (Or.inr (Or.inl rfl))) p hp)
  let layout (i : Nat) : Form := form pole (o i)
  have legal (i : Nat) : BooleanOn pole (layout i) :=
    (affine_classification pole _).mpr ⟨o i,rfl⟩
  apply no_exact_affine_witness shape positive pole u v w layout
    (congrArg (form pole) dx) (congrArg (form pole) dy) (congrArg (form pole) dz) legal
  · intro x y z good t ht
    obtain ⟨hx,hy,hz⟩ := term_scope ht
    have from_witness := (models_iff shape positive (a (x,y,z))).mpr (witness (x,y,z) good).2.2.2 t ht
    have bits (b : Bool) : fromBool b = bit b := by cases b <;> rfl
    have live_read (i : Nat) (hi : i ∈ columns (triples f)) :
        bit (a (x,y,z) i) = (layout i).eval x y z :=
      reads i (Or.inr (Or.inr (Or.inr hi))) (x,y,z) good
    simpa only [sumAt,Function.comp_apply,bits,live_read _ hx,live_read _ hy,live_read _ hz]
      using from_witness
  · intro model hm
    exact (exactBoundary _ _ _).mpr ⟨model,rfl,rfl,rfl,hm⟩

def evaluate (row : Terms) (a : Nat → F) : F :=
  (row.map fun p => p.2 * a p.1).sum

def AffineConsequence (f : CNF Nat) (row : Terms) (rhs : F) : Prop :=
  ∀ b : Nat → Bool,f.evalOne b = true → evaluate row (bit ∘ b) = rhs

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (m : α → β → F) :
    (xs.map fun x => (ys.map (m x)).sum).sum =
      (ys.map fun y => (xs.map fun x => m x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,← List.sum_map_add]

theorem direction_evaluate (a : Boundary → Nat → Bool) (c : Circuit) (row : Terms) :
    evaluate row (direction a c) =
      (c.map fun p => p.2 * evaluate row (bit ∘ a p.1)).sum := by
  simp only [evaluate,direction,residual,Function.comp_apply,← List.sum_map_mul_left]
  calc
    _ = (row.map fun r => (c.map fun p => p.2 * (r.2 * bit (a p.1 r.1))).sum).sum := by
      refine congrArg List.sum (List.map_congr_left ?_)
      intro r _
      refine congrArg List.sum (List.map_congr_left ?_)
      intro p _
      ring
    _ = _ := sum_swap row c (fun r p => p.2 * (r.2 * bit (a p.1 r.1)))

private theorem weighted_read (c : Circuit) {a : Boundary → Nat → Bool} (k : Nat)
    (read : Boundary → Bool) (agree : ∀ p ∈ c,a p.1 k = read p.1) :
    direction a c k = residual c read := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  change p.2 * bit (a p.1 k) = p.2 * bit (read p.1)
  rw [agree p hp]

private theorem weighted_consequence
    {f : CNF Nat} {pole : F} {u v w : Nat} {a : Boundary → Nat → Bool}
    (witness : WitnessFamily f pole u v w a) {c : Circuit}
    (used : ∀ p ∈ c,Allowed pole p.1.1 p.1.2.1 p.1.2.2)
    {row : Terms} {rhs : F} (valid : AffineConsequence f row rhs) :
    evaluate row (direction a c) = (c.map Prod.snd).sum * rhs := by
  rw [direction_evaluate]
  have clean : (c.map fun p => p.2 * evaluate row (bit ∘ a p.1)) =
      c.map (fun p => p.2 * rhs) := by
    apply List.map_congr_left
    intro p hp
    rw [valid (a p.1) (witness p.1 (used p hp)).2.2.2]
  rw [clean,List.sum_map_mul_right]


theorem separates_within_boolean_hull
    {f : CNF Nat} (shape : f.IsExactThreeDistinct) (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    {a : Boundary → Nat → Bool} (witness : WitnessFamily f pole u v w a) :
    ∃ c ∈ circuits pole,∃ i ∈ columns (triples f),
      c.length ≤ (if pole = 0 then 4 else 5) ∧
      direction a c u = 0 ∧ direction a c v = 0 ∧ direction a c w = 0 ∧ direction a c i ≠ 0 ∧
      ∀ row rhs,AffineConsequence f row rhs → evaluate row (direction a c) = 0 := by
  obtain ⟨c,hc,i,hi,ne⟩ := separates_circuit shape positive exactBoundary witness
  obtain ⟨sum,hx,hy,hz,short,all⟩ := circuits_boundary pole c hc
  refine ⟨c,hc,i,hi,short,?_,?_,?_,ne,?_⟩
  · exact (weighted_read c u Prod.fst (fun p hp => (witness p.1 (all p hp)).1)).trans hx
  · exact (weighted_read c v (fun p => p.2.1) (fun p hp => (witness p.1 (all p hp)).2.1)).trans hy
  · exact (weighted_read c w (fun p => p.2.2) (fun p hp => (witness p.1 (all p hp)).2.2.1)).trans hz
  · intro row rhs valid
    rw [weighted_consequence witness all valid,sum,zero_mul]

def weights (pole x y z : F) : Circuit :=
  if pole = 0 then
    let q := x+y+z-1
    [((true,false,false),x-q),((false,true,false),y-q),((false,false,true),z),((true,true,false),q)]
  else if pole = 1 then
    let b := 2*(x+y-z)
    let c := 2*(x+z-y)
    let d := 2*(y+z-x)
    [((false,false,false),1-b-c-d),((true,true,false),b),((true,false,true),c),((false,true,true),d)]
  else
    [((false,false,false),1-x-y-z),((true,false,false),x),((false,true,false),y),((false,false,true),z)]

def BoundaryWeights (pole x y z : F) : Prop :=
  let c := weights pole x y z
  (c.map Prod.snd).sum = 1 ∧ residual c Prod.fst = x ∧
    residual c (fun p => p.2.1) = y ∧ residual c (fun p => p.2.2) = z ∧
    ∀ p ∈ c,Allowed pole p.1.1 p.1.2.1 p.1.2.2

instance (pole x y z : F) : Decidable (BoundaryWeights pole x y z) := by
  unfold BoundaryWeights
  exact inferInstance

theorem weights_exact : ∀ pole x y z : F,BoundaryWeights pole x y z := by
  decide +kernel

def Hull (f : CNF Nat) (a : Nat → F) : Prop :=
  ∀ row rhs,AffineConsequence f row rhs → evaluate row a = rhs

private theorem evaluate_translate (row : Terms) (a d : Nat → F) (c : F) :
    evaluate row (fun i => a i + c * d i) = evaluate row a + c * evaluate row d := by
  simp only [evaluate,mul_add,List.sum_map_add,← List.sum_map_mul_left]
  refine congrArg (fun s : F => (row.map (fun p => p.2 * a p.1)).sum + s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p _
  ring

/-- Every field boundary has an entire line satisfying even the full set of
affine consequences of the Boolean models. -/
theorem field_line_in_boolean_hull
    {f : CNF Nat} (shape : f.IsExactThreeDistinct) (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    (x y z : F) :
    ∃ i ∈ columns (triples f),∃ lifts : F → Nat → F,
      (∀ c,Hull f (lifts c) ∧ lifts c u = x ∧ lifts c v = y ∧ lifts c w = z) ∧
      Function.Injective (fun c => lifts c i) := by
  classical
  let a (p : Boundary) : Nat → Bool :=
    if valid : Allowed pole p.1 p.2.1 p.2.2 then Classical.choose ((exactBoundary _ _ _).mp valid)
    else fun _ => false
  have witness : WitnessFamily f pole u v w a := by
    intro p hp
    simpa only [a,dite_eq_left hp] using Classical.choose_spec ((exactBoundary _ _ _).mp hp)
  obtain ⟨c,_,i,hi,_,du,dv,dw,ne,hom⟩ := separates_within_boolean_hull shape positive exactBoundary witness
  let place := weights pole x y z
  have layout : BoundaryWeights pole x y z := weights_exact pole x y z
  obtain ⟨sum,hx,hy,hz,onlyAllowed⟩ := layout
  let base := direction a place
  have bx : base u = x :=
    (weighted_read place u Prod.fst (fun p hp => (witness p.1 (onlyAllowed p hp)).1)).trans hx
  have by' : base v = y :=
    (weighted_read place v (fun p => p.2.1) (fun p hp => (witness p.1 (onlyAllowed p hp)).2.1)).trans hy
  have bz : base w = z :=
    (weighted_read place w (fun p => p.2.2) (fun p hp => (witness p.1 (onlyAllowed p hp)).2.2.1)).trans hz
  have all : Hull f base := by
    intro row rhs valid
    rw [weighted_consequence witness onlyAllowed valid,sum,one_mul]
  refine ⟨i,hi,fun t j => base j + t * direction a c j,
    fun t => ⟨?_,by simp [bx,du],by simp [by',dv],by simp [bz,dw]⟩,?_⟩
  · intro row rhs valid
    rw [evaluate_translate,all row rhs valid,hom row rhs valid,mul_zero,add_zero]
  · intro t s same
    exact mul_right_cancel₀ ne (add_left_cancel same)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull
