import ResidualAffineCoverAliasThreePin
import ResidualScopeGuardStarTriangleFreePadding

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.Fixture

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape singleton_cap)

set_option maxRecDepth 11000
set_option maxHeartbeats 1700000

private def AtMostOne (inside : Nat → Prop) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ x ∈ support r, ∀ y ∈ support r, inside x → inside y → x = y

/-- Each row can see at most one name shared by the two pieces. -/
private theorem append_shape {f g : CNF Nat} {inside : Nat → Prop} (left : Shape f) (right : Shape g)
    (leftOne : AtMostOne inside f) (rightOne : AtMostOne inside g)
    (cross : ∀ r ∈ f, ∀ s ∈ g, ∀ x ∈ support r ∩ support s, inside x) : Shape (f ++ g) := by
  have mixed {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ g) : (support r ∩ support s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact leftOne r hr x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      (cross r hr s hs x hx) (cross r hr s hs y hy)
  have cross' {r s : Clause Nat} {x : Nat} (hr : r ∈ g) (hs : s ∈ f)
      (hx : x ∈ support r ∩ support s) : inside x :=
    cross s hs r hr x (by simpa only [Finset.inter_comm] using hx)
  constructor
  · constructor
    · intro r hr
      exact (List.mem_append.mp hr).elim (left.1.1 r) (right.1.1 r)
    · intro r hr s hs apart
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
      · exact left.1.2 r hr s hs apart
      · exact mixed hr hs
      · rw [Finset.inter_comm]
        exact mixed hs hr
      · exact right.1.2 r hr s hs apart
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    obtain ⟨xr,xs⟩ := Finset.mem_inter.mp hx
    obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
    obtain ⟨zt,zr⟩ := Finset.mem_inter.mp hz
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs <;>
      rcases List.mem_append.mp ht with ht | ht
    · exact left.2 r hr s hs t ht rs st tr x hx y hy z hz
    · exact Or.inr (Or.inl (rightOne t ht y yt z zt (cross s hs t ht y hy) (cross' ht hr hz)))
    · exact Or.inl (rightOne s hs x xs y ys (cross r hr s hs x hx) (cross' hs ht hy))
    · exact Or.inr (Or.inr (leftOne r hr z zr x xr (cross' ht hr hz) (cross r hr s hs x hx)))
    · exact Or.inr (Or.inr (rightOne r hr z zr x xr (cross t ht r hr z hz) (cross' hr hs hx)))
    · exact Or.inl (leftOne s hs x xs y ys (cross' hr hs hx) (cross s hs t ht y hy))
    · exact Or.inr (Or.inl (leftOne t ht y yt z zt (cross' hs ht hy) (cross t ht r hr z hz)))
    · exact right.2 r hr s hs t ht rs st tr x hx y hy z hz

def template : CNF Nat :=
  [[(0,true),(3,false),(4,true)],[(1,true),(4,false),(5,true)],
   [(2,true),(5,false),(6,true)],[(0,true),(6,false),(7,true)],
   [(1,true),(7,false),(8,true)],[(2,true),(8,false),(3,false)]]

private theorem template_shape : Shape template := by
  unfold Shape HornPair.LinearThree NoTriangle
  decide +kernel

private theorem template_guard : AtMostOne (fun v => v < 3) template := by
  unfold AtMostOne
  decide +kernel

private theorem template_names : ∀ r ∈ template,∀ v ∈ support r,v ≤ 8 := by decide +kernel

def shift (i v : Nat) : Nat := if v < 3 then v else v + (7+6*i)

theorem shift_injective (i : Nat) : Function.Injective (shift i) := by
  intro u v same
  by_cases hu : u < 3 <;> by_cases hv : v < 3 <;> simp [shift,hu,hv] at same <;> omega

def root (i : Nat) : Nat := 10+6*i

def block (i : Nat) : CNF Nat := template.relabel (shift i)

def scaffold (n : Nat) : CNF Nat := (List.range n).flatMap block

theorem scaffold_mem {n : Nat} {r : Clause Nat} : r ∈ scaffold n ↔ ∃ i < n, r ∈ block i := by
  simp only [scaffold,List.mem_flatMap,List.mem_range]

private theorem block_name {i : Nat} {r : Clause Nat} (used : r ∈ block i) {v : Nat}
    (hv : v ∈ support r) : v < 3 ∨ (root i ≤ v ∧ v < root i + 6) := by
  obtain ⟨old,hr,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  have bound := template_names old hr u hu
  by_cases guard : u < 3
  · simp [shift,guard]
  · simp [shift,guard,root]
    omega

private theorem block_guard (i : Nat) : AtMostOne (fun v => v < 3) (block i) := by
  intro r hr x hx y hy lowX lowY
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hx hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have pull (w : Nat) (low : shift i w < 3) : w < 3 := by
    by_contra late
    rw [shift,ite_eq_right late] at low
    omega
  exact congrArg (shift i) (template_guard old used u hu v hv (pull u lowX) (pull v lowY))

theorem scaffold_shape (n : Nat) : Shape (scaffold n) := by
  induction n with
  | zero =>
    change Shape []
    simp [Shape,HornPair.LinearThree,NoTriangle]
  | succ n ih =>
    have next : scaffold (n+1) = scaffold n ++ block n := by
      simp [scaffold,List.range_succ,List.flatMap_append]
    rw [next]
    apply append_shape (inside := fun v => v < 3) ih (template_shape.relabel (shift_injective n))
    · intro r hr
      obtain ⟨i,_,used⟩ := scaffold_mem.mp hr
      exact block_guard i r used
    · exact block_guard n
    · intro r hr s hs x hx
      obtain ⟨i,lower,used⟩ := scaffold_mem.mp hr
      obtain ⟨inR,inS⟩ := Finset.mem_inter.mp hx
      have first := block_name used inR
      have second := block_name hs inS
      unfold root at first second
      omega

def target (flipped : Bool) : CNF Nat :=
  [[(3,false),(4,true)],[(4,false),(5,true)],[(5,false),(6,true)],[(6,false),(3,false)],
   [(3,true),(7,true)],[(7,false),(8,true)],[(8,false),(9,true)],[(9,false),(3,!flipped)]]

def attach (row : Clause Nat × Nat) : Clause Nat := (root row.2,true) :: row.1

def payload (flipped : Bool) : CNF Nat := (target flipped).zipIdx.map attach

def input (flipped : Bool) : CNF Nat := scaffold 8 ++ payload flipped

theorem target_width (flipped : Bool) : ∀ r ∈ target flipped,r.length = 2 := by
  cases flipped <;> decide +kernel

theorem target_names (flipped : Bool) :
    ∀ r ∈ target flipped,∀ v ∈ support r,3 ≤ v ∧ v < 10 := by
  cases flipped <;> decide +kernel

private theorem payload_shape (flipped : Bool) : Shape (payload flipped) := by
  unfold Shape HornPair.LinearThree NoTriangle
  cases flipped <;> decide +kernel

private def IsRoot (v : Nat) : Prop := ∃ i,v = root i

private theorem payload_split {flipped : Bool} {s : Clause Nat} {x : Nat} (hs : s ∈ payload flipped)
    (hx : x ∈ support s) : IsRoot x ∨ (3 ≤ x ∧ x < 10) := by
  obtain ⟨⟨r,i⟩,indexed,rfl⟩ := List.mem_map.mp hs
  obtain ⟨l,used,rfl⟩ := support_mem.mp hx
  rcases List.mem_cons.mp used with rfl | old
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (target_names flipped r (List.fst_mem_of_mem_zipIdx indexed) _ (support_mem.mpr ⟨l,old,rfl⟩))

private theorem scaffold_root (n : Nat) : AtMostOne IsRoot (scaffold n) := by
  intro r hr x hx y hy
  rintro ⟨j,rfl⟩ ⟨k,rfl⟩
  obtain ⟨i,_,used⟩ := scaffold_mem.mp hr
  have first := block_name used hx
  have second := block_name used hy
  unfold root at first second ⊢
  omega

private theorem payload_root (flipped : Bool) : AtMostOne IsRoot (payload flipped) := by
  intro s hs x hx y hy
  obtain ⟨⟨r,i⟩,indexed,rfl⟩ := List.mem_map.mp hs
  have sole {v : Nat} (hv : v ∈ support (attach (r,i))) (rooted : IsRoot v) : v = root i := by
    obtain ⟨l,vl,rfl⟩ := support_mem.mp hv
    rcases List.mem_cons.mp vl with rfl | old
    · rfl
    · obtain ⟨j,hj⟩ := rooted
      have small := (target_names flipped r (List.fst_mem_of_mem_zipIdx indexed) _ (support_mem.mpr ⟨l,old,rfl⟩)).2
      unfold root at hj
      omega
  exact fun a b => (sole hx a).trans (sole hy b).symm

theorem input_shape (flipped : Bool) : Shape (input flipped) := by
  apply append_shape (scaffold_shape 8) (payload_shape flipped) (scaffold_root 8) (payload_root flipped)
  intro r hr s hs x hx
  obtain ⟨i,_,used⟩ := scaffold_mem.mp hr
  obtain ⟨inR,inS⟩ := Finset.mem_inter.mp hx
  have h := block_name used inR
  rcases payload_split hs inS with rootHit | small
  · exact rootHit
  · unfold root at h
    omega

theorem input_length (flipped : Bool) : (input flipped).length = 56 := by
  cases flipped <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.Fixture
