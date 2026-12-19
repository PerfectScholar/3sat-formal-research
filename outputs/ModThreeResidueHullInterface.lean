import ModThreeResidueBooleanHull
import ModThreeResidueLocalGlueRank

/-! Separate the fate of a local Boolean-hull direction from affine relations
created by sharing a second boundary variable with an exterior formula. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (columns)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def Homogeneous (f : CNF Nat) (d : Nat → F) : Prop :=
  ∀ row rhs,AffineConsequence f row rhs → evaluate row d = 0

def stitch (f : CNF Nat) (a b : Nat → Bool) (i : Nat) : Bool :=
  if i ∈ f.vars then a i else b i

theorem stitch_left (f : CNF Nat) (a b : Nat → Bool) (i : Nat) (hi : i ∈ f.vars) :
    stitch f a b i = a i := by simp [stitch,hi]

theorem stitch_right {f g : CNF Nat} {a b : Nat → Bool}
    (matchPorts : ∀ i ∈ f.vars,i ∈ g.vars → a i = b i) {i : Nat} (hi : i ∈ g.vars) :
    stitch f a b i = b i := by
  by_cases h : i ∈ f.vars
  · exact (stitch_left f a b i h).trans (matchPorts i h hi)
  · simp [stitch,h]

theorem stitch_model {f g : CNF Nat} {a b : Nat → Bool}
    (ma : f.evalOne a = true) (mb : g.evalOne b = true)
    (matchPorts : ∀ i ∈ f.vars,i ∈ g.vars → a i = b i) :
    (f ++ g).evalOne (stitch f a b) = true := by
  rw [CNF.evalOne_append,Bool.and_eq_true]
  exact ⟨(CNF.evalOne_congr (stitch_left f a b)).trans ma,
    (CNF.evalOne_congr (fun _ hi => stitch_right matchPorts hi)).trans mb⟩

private theorem residual_congr {c : Circuit} {read s : Boundary → Bool}
    (same : ∀ p ∈ c,read p.1 = s p.1) : residual c read = residual c s := by
  unfold residual
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [same p hp]

private theorem bit_switch : ∀ x a b : Bool,
    bit (if x then b else a) = bit a + (bit b - bit a) * bit x := by
  decide +kernel

theorem residual_switch (c : Circuit) (read : Boundary → Bool) (a b : Bool) :
    residual c (fun p => if read p then b else a) =
      (c.map Prod.snd).sum * bit a + (bit b - bit a) * residual c read := by
  simp only [residual,bit_switch,mul_add,List.sum_map_add]
  rw [List.sum_map_mul_right,← List.sum_map_mul_left]
  refine congrArg (fun t : F => (c.map Prod.snd).sum * bit a + t) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p _
  ring

def interaction (out : Bool → Bool → Bool) : F :=
  bit (out true true) - bit (out true false) - bit (out false true) + bit (out false false)

private theorem two_bit_table : ∀ out : Bool → Bool → Bool,∀ x y : Bool,
    bit (out x y) = bit (out false false) +
      (bit (out true false) - bit (out false false)) * bit x +
      (bit (out false true) - bit (out false false)) * bit y +
      interaction out * bit (x && y) := by
  decide +kernel

private theorem scale_read (c : Circuit) (r : Boundary → Bool) (k : F) :
    (c.map fun p => p.2 * (k * bit (r p.1))).sum = k * residual c r := by
  rw [residual,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p _
  ring

/-- Once the constant and both individual readings vanish, the only possible
contribution of a two-port exterior read is its interaction times the mixed
moment of the circuit. -/
theorem residual_two_ports (c : Circuit) (r s : Boundary → Bool)
    (zero : (c.map Prod.snd).sum = 0) (hr : residual c r = 0) (hs : residual c s = 0)
    (out : Bool → Bool → Bool) :
    residual c (fun p => out (r p) (s p)) =
      interaction out * residual c (fun p => r p && s p) := by
  change (c.map fun p => p.2 * bit (out (r p.1) (s p.1))).sum = _
  have expanded : (c.map fun p => p.2 * bit (out (r p.1) (s p.1))) =
      (c.map fun p => p.2 * (bit (out false false) +
        (bit (out true false) - bit (out false false)) * bit (r p.1) +
        (bit (out false true) - bit (out false false)) * bit (s p.1) +
        interaction out * bit (r p.1 && s p.1))) := by
    apply List.map_congr_left
    intro p _
    exact congrArg (fun x => p.2 * x) (two_bit_table out (r p.1) (s p.1))
  rw [expanded]
  simp only [mul_add,List.sum_map_add]
  rw [List.sum_map_mul_right,scale_read c r,scale_read c s,
    scale_read c (fun p => r p && s p) (interaction out)]
  simp [zero,hr,hs]

theorem residual_two_ports_iff (c : Circuit) (r s : Boundary → Bool)
    (zero : (c.map Prod.snd).sum = 0) (hr : residual c r = 0) (hs : residual c s = 0) :
    (∀ out : Bool → Bool → Bool,residual c (fun p => out (r p) (s p)) = 0) ↔
      residual c (fun p => r p && s p) = 0 := by
  constructor
  · intro h
    exact h (· && ·)
  · intro hm out
    rw [residual_two_ports c r s zero hr hs,hm,mul_zero]

/-- A circuit with total weight zero lifts to a homogeneous direction for the
joint formula whenever the chosen local witnesses have compatible exterior
witnesses. Its values on each side are exactly the two weighted readings. -/
theorem stitch_circuit {f g : CNF Nat} {c : Circuit} {a b : Boundary → Nat → Bool}
    (zero : (c.map Prod.snd).sum = 0)
    (models : ∀ p ∈ c,
      f.evalOne (a p.1) = true ∧ g.evalOne (b p.1) = true ∧
        ∀ i ∈ f.vars,i ∈ g.vars → a p.1 i = b p.1 i) :
    let d := direction (fun p => stitch f (a p) (b p)) c
    Homogeneous (f ++ g) d ∧
      (∀ i ∈ f.vars,d i = direction a c i) ∧ (∀ i ∈ g.vars,d i = direction b c i) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro row rhs law
    rw [direction_evaluate]
    have cleaned :
        (c.map fun p => p.2 * evaluate row (bit ∘ stitch f (a p.1) (b p.1))) =
          c.map (fun p => p.2 * rhs) := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨left,right,same⟩ := models p hp
      rw [law _ (stitch_model left right same)]
    rw [cleaned,List.sum_map_mul_right,zero,zero_mul]
  · intro i hi
    apply residual_congr
    intro p _
    exact stitch_left f (a p.1) (b p.1) i hi
  · intro i hi
    apply residual_congr
    intro p hp
    exact stitch_right (models p hp).2.2 hi

theorem one_port_preserves_private_direction
    {f g : CNF Nat} (shape : f.IsExactThreeDistinct) (positive : OneSAT.positiveCheck f = true)
    {pole : F} {u v w : Nat} (exactBoundary : ExactBoundary f pole u v w)
    (onePort : ∀ i ∈ f.vars,i ∈ g.vars → i = u)
    (extend : ∀ b : Bool,∃ a : Nat → Bool,g.evalOne a = true ∧ a u = b) :
    ∃ d : Nat → F,Homogeneous (f ++ g) d ∧ (∀ i ∉ f.vars,d i = 0) ∧
      (∀ i ∈ g.vars,d i = 0) ∧ d u = 0 ∧ d v = 0 ∧ d w = 0 ∧
      ∃ i ∈ f.vars,d i ≠ 0 := by
  classical
  let a (p : Boundary) : Nat → Bool :=
    if hp : Allowed pole p.1 p.2.1 p.2.2 then Classical.choose ((exactBoundary _ _ _).mp hp)
    else fun _ => false
  have witness : WitnessFamily f pole u v w a := by
    intro p hp
    simpa only [a,dite_eq_left hp] using Classical.choose_spec ((exactBoundary _ _ _).mp hp)
  let b (s : Bool) : Nat → Bool := Classical.choose (extend s)
  have ext (s : Bool) : g.evalOne (b s) = true ∧ b s u = s := Classical.choose_spec (extend s)
  obtain ⟨c,hc,i,hi,ne⟩ := separates_circuit shape positive exactBoundary witness
  obtain ⟨zero,x,y,z,_,allowed⟩ := circuits_boundary pole c hc
  have outside (j : Nat) : direction (fun p => b p.1) c j = 0 := by
    have mux (t : Boundary) :
        b t.1 j = if t.1 then b true j else b false j := by cases t.1 <;> rfl
    have same := residual_congr (c := c) (read := fun p => b p.1 j)
      (s := fun p => if p.1 then b true j else b false j) (fun p _ => mux p.1)
    rw [residual_switch,zero,x,zero_mul,mul_zero,add_zero] at same
    exact same
  have models (p : Boundary × F) (hp : p ∈ c) :
      f.evalOne (a p.1) = true ∧ g.evalOne (b p.1.1) = true ∧
      ∀ j ∈ f.vars,j ∈ g.vars → a p.1 j = b p.1.1 j := by
    have localModel := witness p.1 (allowed p hp)
    refine ⟨localModel.2.2.2,(ext p.1.1).1,?_⟩
    intro j hf hg
    rw [onePort j hf hg,localModel.1,(ext p.1.1).2]
  let d := direction (fun p => stitch f (a p) (b p.1)) c
  obtain ⟨law,left,right⟩ := stitch_circuit (f := f) (g := g) (a := a) (b := fun p => b p.1) zero models
  have exterior (j : Nat) (hj : j ∉ f.vars) : d j = 0 := by
    calc
      d j = direction (fun p => b p.1) c j :=
        residual_congr (fun p _ => by simp [stitch,hj])
      _ = 0 := outside j
  have die (j : Nat) (read : Boundary → Bool)
      (agree : ∀ p,Allowed pole p.1 p.2.1 p.2.2 → a p j = read p)
      (zeroRead : residual c read = 0) : d j = 0 := by
    by_cases hj : j ∈ f.vars
    · exact (left j hj).trans ((residual_congr (fun p hp => agree p.1 (allowed p hp))).trans zeroRead)
    · exact exterior j hj
  have scope := (Glue.columns_match shape i).mp hi
  exact ⟨d,law,exterior,fun j hj => (right j hj).trans (outside j),
    die u Prod.fst (fun p hp => (witness p hp).1) x,
    die v (fun p => p.2.1) (fun p hp => (witness p hp).2.1) y,
    die w (fun p => p.2.2) (fun p hp => (witness p hp).2.2.1) z,
    i,scope,fun eq => ne ((left i scope).symm.trans eq)⟩

private def bias (r : Boundary → Bool) : F := bit (r (false,false,false))
private def sx (r : Boundary → Bool) : F := bit (r (true,false,false)) - bias r
private def sy (r : Boundary → Bool) : F := bit (r (false,true,false)) - bias r
private def sz (r : Boundary → Bool) : F := bit (r (false,false,true)) - bias r
private def mixed (r : Boundary → Bool) : F := bit (r (true,true,true)) - bias r - sx r - sy r - sz r

private theorem interpolate_with_product :
    ∀ r : Boundary → Bool,∀ p : Boundary,Allowed 2 p.1 p.2.1 p.2.2 →
      bit (r p) = bias r + sx r * bit p.1 + sy r * bit p.2.1 + sz r * bit p.2.2 +
        mixed r * bit (p.1 && p.2.1) := by
  decide +kernel

def UniqueOnBoundary (f : CNF Nat) (u v w : Nat) : Prop :=
  ∀ a b : Nat → Bool,f.evalOne a = true → f.evalOne b = true →
    a u = b u → a v = b v → a w = b w → ∀ i ∈ f.vars,a i = b i

def ReadsProduct (g : CNF Nat) (u v out : Nat) : Prop :=
  ∀ b : Nat → Bool,g.evalOne b = true → b out = (b u && b v)

/-- In a phase-two lift with a unique Boolean witness, adjoining the product
of the first two boundary bits makes all local coordinates affine in four
available readings. Fixing the three boundary bits and that exterior output
therefore kills every supported local direction in the joint Boolean hull. -/
theorem two_port_product_determines_local
    {f g : CNF Nat} {u v w out : Nat} (exactBoundary : ExactBoundary f 2 u v w)
    (unique : UniqueOnBoundary f u v w) (product : ReadsProduct g u v out)
    {d : Nat → F} (hom : Homogeneous (f ++ g) d)
    (du : d u = 0) (dv : d v = 0) (dw : d w = 0) (dout : d out = 0) :
    ∀ i ∈ f.vars,d i = 0 := by
  classical
  let a (p : Boundary) : Nat → Bool :=
    if hp : Allowed 2 p.1 p.2.1 p.2.2 then Classical.choose ((exactBoundary _ _ _).mp hp)
    else fun _ => false
  have witness : WitnessFamily f 2 u v w a := by
    intro p hp
    simpa only [a,dite_eq_left hp] using Classical.choose_spec ((exactBoundary _ _ _).mp hp)
  intro i hi
  let read (p : Boundary) := a p i
  let row : Terms := [(i,1),(u,-sx read),(v,-sy read),(w,-sz read),(out,-mixed read)]
  have valid : AffineConsequence (f ++ g) row (bias read) := by
    intro b hb
    rw [CNF.evalOne_append,Bool.and_eq_true] at hb
    let p : Boundary := (b u,b v,b w)
    have allowed : Allowed 2 p.1 p.2.1 p.2.2 :=
      (exactBoundary _ _ _).mpr ⟨b,rfl,rfl,rfl,hb.1⟩
    have fits := witness p allowed
    have eq : read p = b i := unique (a p) b fits.2.2.2 hb.1 fits.1 fits.2.1 fits.2.2.1 i hi
    have value := interpolate_with_product read p allowed
    rw [eq] at value
    change bit (b i) = bias read + sx read * bit (b u) + sy read * bit (b v) +
      sz read * bit (b w) + mixed read * bit (b u && b v) at value
    rw [← product b hb.2] at value
    simp only [evaluate,row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply]
    linear_combination value
  have fixed := hom row (bias read) valid
  simpa [evaluate,row,du,dv,dw,dout] using fixed

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface
