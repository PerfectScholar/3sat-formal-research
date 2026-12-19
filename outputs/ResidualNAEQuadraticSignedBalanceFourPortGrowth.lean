import ResidualNAEQuadraticSignedBalanceFourPortAggregateNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Growth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open BoundaryAgreement (support)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def Bounded (width bits : Nat) (rs : Balances) : Prop :=
  ∀ r∈rs,r.length≤width ∧ ∀ l∈r,(encNat l.1).length≤bits

def delta : Nat := (encNat 9).length+1

theorem name_bound (width bits : Nat) (rs : Balances) (good : Bounded width bits rs)
    {x : Nat} (xm : x∈support rs) : (encNat x).length≤bits := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  obtain ⟨l,lm,rfl⟩ := List.mem_map.mp xr
  exact (good r rm).2 l lm

theorem weaken {w b w' b' : Nat} {rs : Balances}
    (good : Bounded w b rs) (hw : w≤w') (hb : b≤b') : Bounded w' b' rs :=
  fun r rm=>⟨(good r rm).1.trans hw,fun l lm=>((good r rm).2 l lm).trans hb⟩

theorem max_bits (xs : List Nat) (a bits : Nat) (start : (encNat a).length≤bits)
    (bound : ∀ x∈xs,(encNat x).length≤bits) : (encNat (xs.foldl max a)).length≤bits := by
  induction xs generalizing a with
  | nil => exact start
  | cons x xs ih =>
    apply ih (max a x)
    · rcases le_total a x with le|le
      · rw [max_eq_right le]
        exact bound x List.mem_cons_self
      · rwa [max_eq_left le]
    · exact fun y ym=>bound y (List.mem_cons_of_mem _ ym)

theorem new_name_bits (t : Ports) (rs : Balances) (w b : Nat) (good : Bounded w b rs)
    (isPort : ∀ x∈ports t,x∈support rs) (atLeast : (encNat 0).length≤b)
    (x : Nat) (hx : x<Aggregate.base t rs+8) : (encNat x).length≤b+delta := by
  let names := ports t++support rs
  let top := names.foldl max 0
  have htop : (encNat top).length≤b := by
    apply max_bits names 0 b atLeast
    intro y ym
    rcases List.mem_append.mp ym with port|existing
    · exact name_bound w b rs good (isPort y port)
    · exact name_bound w b rs good existing
  have le : x≤top+9 := by
    change x<top+1+8 at hx
    omega
  have mono := length_encNat_mono le
  have add := length_encNat_add_le_add top 9
  unfold delta
  omega

theorem output_bounded (k : Nat) (t : Ports) (rs : Balances) (w b : Nat)
    (good : Bounded w b rs) (width : 5≤w) (atLeast : (encNat 0).length≤b)
    (isPort : ∀ x∈ports t,x∈support rs) :
    Bounded w (b+delta) (Aggregate.output k t rs) := by
  intro r rm
  rcases Aggregate.output_row k t rs r rm with old|⟨sz,names⟩
  · exact (weaken good le_rfl (Nat.le_add_right _ _)) r old
  · refine ⟨sz ▸ width,?_⟩
    intro l lm
    rcases names l lm with port|⟨_,high⟩
    · exact (name_bound w b rs good (isPort _ port)).trans (Nat.le_add_right _ _)
    · exact new_name_bits t rs w b good isPort atLeast l.1 high

def initialWidth (rs : Balances) : Nat := (encBalances rs).length+5
def initialBits (rs : Balances) : Nat := (encBalances rs).length+1

theorem initial_bounded (rs : Balances) : Bounded (initialWidth rs) (initialBits rs) rs := by
  intro r rm
  have hr := BoundaryProjection.Closure.row_bits rs rm
  change (encVertices r).length≤(encBalances rs).length at hr
  refine ⟨(length_le_length_encList (encPair encNat encBool) r).trans (hr.trans (Nat.le_add_right _ _)),?_⟩
  intro l lm
  have xm : l.1∈support rs := List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem lm⟩
  have hb := BoundaryProjection.Closure.name_bits rs l.1 xm
  change (encNat l.1).length≤(encBalances rs).length at hb
  exact hb.trans (Nat.le_add_right _ _)

theorem zero_bits : (encNat 0).length≤1 := by decide +kernel

theorem row_bits (r : Vertices) (w b : Nat) (width : r.length≤w)
    (bound : ∀ l∈r,(encNat l.1).length≤b) :
    (encVertices r).length≤w*(4*b+5) := by
  rw [length_encList]
  calc
    _≤(r.map (fun _=>4*b+5)).sum := by
      apply List.sum_le_sum
      intro l lm
      have h := bound l lm
      simp only [length_encPair,encBool_apply,List.length_singleton]
      change 2*(2*(encNat l.1).length+1+1)+1≤4*b+5
      omega
    _=r.length*(4*b+5) := by simp [List.map_const',List.sum_replicate]
    _≤w*(4*b+5) := Nat.mul_le_mul_right _ width

theorem bank_bits (rs : Balances) (w b m : Nat) (good : Bounded w b rs) (rows : rs.length≤m) :
    (encBalances rs).length≤m*(2*(w*(4*b+5))+1) := by
  rw [length_encList]
  calc
    _≤(rs.map (fun _=>2*(w*(4*b+5))+1)).sum := by
      apply List.sum_le_sum
      intro r rm
      obtain ⟨width,bound⟩ := good r rm
      have h := row_bits r w b width bound
      change 2*(encVertices r).length+1≤2*(w*(4*b+5))+1
      omega
    _=rs.length*(2*(w*(4*b+5))+1) := by simp [List.map_const',List.sum_replicate]
    _≤m*(2*(w*(4*b+5))+1) := Nat.mul_le_mul_right _ rows

#print axioms new_name_bits
#print axioms output_bounded
#print axioms initial_bounded
#print axioms bank_bits

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Growth
