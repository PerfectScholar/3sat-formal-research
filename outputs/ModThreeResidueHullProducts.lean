import ModThreeResidueBooleanHull
import ModThreeResidueLocalGlueNative

/-! Affine reconstruction on the accepted Boolean boundary and exact
affine recognition on the whole Boolean cube require different readouts. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

structure Chart where
  bias : F
  x : F
  y : F
  z : F
  xy : F
  xz : F

def chart (pole : F) (r : Boundary → Bool) : Chart :=
  if pole = 0 then
    let a := bit (r (true,false,false))
    let b := bit (r (false,true,false))
    let c := bit (r (false,false,true))
    let k := b+c-bit (r (false,true,true))
    ⟨k,a-k,b-k,c-k,bit (r (true,true,false))-a-b+k,bit (r (true,false,true))-a-c+k⟩
  else if pole = 1 then
    let k := bit (r (false,false,false))
    let d := bit (r (true,true,false))
    let z := bit (r (true,true,true))-d
    let x := bit (r (true,false,true))-k-z
    let y := bit (r (false,true,true))-k-z
    ⟨k,x,y,z,d-k-x-y,0⟩
  else
    let k := bit (r (false,false,false))
    let x := bit (r (true,false,false))-k
    let y := bit (r (false,true,false))-k
    let z := bit (r (false,false,true))-k
    ⟨k,x,y,z,bit (r (true,true,true))-k-x-y-z,0⟩

def Chart.read (a : Chart) (b : Boundary) : F :=
  a.bias + a.x * bit b.1 + a.y * bit b.2.1 + a.z * bit b.2.2 +
    a.xy * bit (b.1 && b.2.1) + a.xz * bit (b.1 && b.2.2)

theorem chart_exact :
    ∀ pole : F,∀ r : Boundary → Bool,∀ b : Boundary,
      Allowed pole b.1 b.2.1 b.2.2 → (chart pole r).read b = bit (r b) := by
  decide +kernel

theorem chart_one_product {pole : F} (notNae : pole ≠ 0) (r : Boundary → Bool) :
    (chart pole r).xz = 0 := by
  by_cases h : pole = 1 <;> simp [chart,notNae,h]

/-- Boundary names 0–2, followed in order by xy, xz and yz. -/
def features (p : Boundary) (i : Nat) : Bool :=
  [p.1,p.2.1,p.2.2,p.1 && p.2.1,p.1 && p.2.2,p.2.1 && p.2.2].getD i false

def face (missingPair : Fin 3) (x y z : Bool) : Boundary :=
  ![(x,y,z),(x,z,y),(z,x,y)] missingPair

def falseCorner (pole : F) (missingPair : Fin 3) : Boundary :=
  face missingPair (pole == 2) (pole == 2) (pole == 1)

def faceWeights (pole : F) (missingPair : Fin 3) : Circuit :=
  if pole = 2 then
    [(face missingPair false false false,-1),(face missingPair true false false,1),(face missingPair false true false,1)]
  else
    let fixed := pole == 1
    [(face missingPair false true fixed,1),(face missingPair true false fixed,1),(face missingPair true true fixed,-1)]

def FaceCertificate (pole : F) (missingPair : Fin 3) : Prop :=
  let b := falseCorner pole missingPair
  let c := faceWeights pole missingPair
  ¬Allowed pole b.1 b.2.1 b.2.2 ∧ (c.map Prod.snd).sum = 1 ∧
    (∀ s ∈ c,Allowed pole s.1.1 s.1.2.1 s.1.2.2) ∧
    ∀ j : Fin 6,j.val ≠ 3 + missingPair.val → direction features c j = bit (features b j)

instance (pole : F) (missingPair : Fin 3) : Decidable (FaceCertificate pole missingPair) := by
  unfold FaceCertificate
  exact inferInstance

theorem face_certificates : ∀ pole : F,∀ missingPair : Fin 3,FaceCertificate pole missingPair := by
  decide +kernel

private theorem weighted_face_read {pole : F} {missingPair : Fin 3} (i : Nat)
    (kept : i ≠ 3 + missingPair.val) :
    direction features (faceWeights pole missingPair) i = bit (features (falseCorner pole missingPair) i) := by
  by_cases fit : i < 6
  · exact (face_certificates pole missingPair).2.2.2 ⟨i,fit⟩ kept
  · have off (p : Boundary) : features p i = false := by
      let rs := [p.1,p.2.1,p.2.2,p.1 && p.2.1,p.1 && p.2.2,p.2.1 && p.2.2]
      have gone : rs[i]? = none := List.getElem?_eq_none (by change 6 ≤ i; exact Nat.le_of_not_gt fit)
      change rs.getD i false = false
      simp only [List.getD_eq_getElem?_getD,gone,Option.getD_none]
    simp [direction,residual,off,bit]

/-- The same forbidden corner passes every affine equation valid on all
allowed points if the system omits the specified product. -/
theorem omitted_product_passes_affine_consequences (pole : F) (missingPair : Fin 3) :
    let b := falseCorner pole missingPair
    ¬Allowed pole b.1 b.2.1 b.2.2 ∧
      ∀ (row : Terms) (rhs : F),
        (∀ t ∈ row,t.1 ≠ 3 + missingPair.val) →
        (∀ p : Boundary,Allowed pole p.1 p.2.1 p.2.2 → evaluate row (bit ∘ features p) = rhs) →
        evaluate row (bit ∘ features b) = rhs := by
  dsimp only
  have cert := face_certificates pole missingPair
  refine ⟨cert.1,?_⟩
  intro row rhs kept valid
  let c := faceWeights pole missingPair
  have visible : evaluate row (direction features c) =
      evaluate row (bit ∘ features (falseCorner pole missingPair)) := by
    unfold evaluate
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [weighted_face_read p.1 (kept p hp)]
    rfl
  rw [← visible,direction_evaluate]
  have evaluated :
      (c.map fun p => p.2 * evaluate row (bit ∘ features p.1)) = c.map (fun p => p.2 * rhs) := by
    apply List.map_congr_left
    intro p hp
    rw [valid p.1 (cert.2.2.1 p hp)]
  rw [evaluated,List.sum_map_mul_right,cert.2.1,one_mul]

theorem quadratic_accepts :
    ∀ pole : F,∀ x y z : Bool,
      ((1-2*pole) * bit x + (1-2*pole) * bit y + (1-2*pole) * bit z +
        2*bit (x && y) + 2*bit (x && z) + 2*bit (y && z) = 1-pole*pole) ↔
      Allowed pole x y z := by
  decide +kernel

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products
