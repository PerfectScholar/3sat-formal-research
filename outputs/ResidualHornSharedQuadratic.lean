import ResidualHornSharedJoinNative

/-! Represent each Boolean coordinate and each squarefree quadratic product
by a separate name. Affine equations and all their products by a coordinate,
along with the width-two clause denials, become one XOR feasibility test. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedJoinHardness (Frames Joint)

set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

def single (v : Nat) : Nat := 2*v

def product (u v : Nat) : Nat :=
  if u = v then single u else
    if u ≤ v then 2*Nat.pair u v+1 else 2*Nat.pair v u+1

def moments (a : Assignment) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v/2) else
    let p := Nat.unpair (v/2)
    a p.1 * a p.2

theorem moments_single (a : Assignment) (v : Nat) : moments a (single v) = a v := by
  have even : single v % 2 = 0 := by dsimp [single]; omega
  have half : single v / 2 = v := by dsimp [single]; omega
  simp [moments,even,half]

private theorem moments_odd (a : Assignment) (u v : Nat) : moments a (2*Nat.pair u v+1) = a u * a v := by
  have half : (2*Nat.pair u v+1) / 2 = Nat.pair u v := by omega
  simp [moments,half,Nat.unpair_pair]

theorem moments_product (a : Assignment) (u v : Nat) : moments a (product u v) = a u * a v := by
  by_cases eq : u = v
  · subst v
    simp only [product,ite_true,moments_single]
    cases a u <;> rfl
  · by_cases order : u ≤ v
    · simp [product,eq,order,moments_odd]
    · simpa only [product,eq,order,ite_false] using (moments_odd a v u).trans (mul_comm (a v) (a u))

def readback (z : Assignment) : Assignment := fun v => z (single v)

def coordinateNames (p : Frames) : Names := (p.1.vars ++ XORSAT.labels p.2).dedup

theorem ordinary_names {p : Frames} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ p.1) (hl : l ∈ r) :
    l.1 ∈ coordinateNames p :=
  List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))

theorem affine_names {p : Frames} {e : Eqn} {v : Nat} (he : e ∈ p.2) (hv : v ∈ e.vars) :
    v ∈ coordinateNames p :=
  List.mem_dedup.mpr (List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))

def linearRow (e : Eqn) : Eqn := ⟨e.vars.map single,e.rhs⟩

def multiple (v : Nat) (e : Eqn) : Eqn :=
  ⟨(e.vars.map (product v)) ++ (if e.rhs then [single v] else []),false⟩

def bitTerm (active : Bool) (v : Nat) : List Nat := if active then [single v] else []

def binaryRow (l k : Literal Nat) : Eqn :=
  ⟨product l.1 k.1 :: bitTerm l.2 k.1 ++ bitTerm k.2 l.1,l.2 && k.2⟩

def clauseRow (r : Clause Nat) : Eqn :=
  match r with
  | [] => ⟨[],true⟩
  | [l] => ⟨[single l.1],l.2⟩
  | l::k::_ => binaryRow l k

def lift (p : Frames) : Equations :=
  p.2.map linearRow ++ p.1.map clauseRow ++
    (coordinateNames p).flatMap fun v => p.2.map (multiple v)

theorem lift_length (p : Frames) : (lift p).length =
    p.2.length + p.1.length + (coordinateNames p).length*p.2.length := by
  have count (ns : Names) : (ns.flatMap fun v => p.2.map (multiple v)).length = ns.length*p.2.length := by
    induction ns with
    | nil => simp
    | cons v vs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [lift,count,Nat.add_assoc]

def Thin (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 2

def Coupled (ns : Names) (z : Assignment) : Prop :=
  ∀ u ∈ ns,∀ v ∈ ns,z (product u v) = z (single u) * z (single v)

theorem moments_coupled (ns : Names) (a : Assignment) : Coupled ns (moments a) := by
  intro u _ v _
  rw [moments_product,moments_single,moments_single]

theorem linear_exact (e : Eqn) (z : Assignment) : (linearRow e).Holds z ↔ e.Holds (readback z) := by
  simp only [linearRow,AffineEquation.Holds,List.map_map]
  rfl

theorem readback_moments (a : Assignment) : readback (moments a) = a := funext (moments_single a)

theorem multiple_holds (v : Nat) {e : Eqn} {a : Assignment} (model : e.Holds a) :
    (multiple v e).Holds (moments a) := by
  have mulSum : ((e.vars.map (product v)).map (moments a)).sum = a v*(e.vars.map a).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun u _ => moments_product a v u
  have total : (e.vars.map a).sum = e.rhs := model
  simp only [multiple,AffineEquation.Holds,List.map_append,List.sum_append,mulSum,total]
  cases e.rhs <;> cases k : a v <;> simp [k,moments_single,Bool.add_eq_xor,Bool.mul_eq_and]

private theorem binary_truth (x y k l : Bool) :
    ((x*y) + (if k then y else false) + (if l then x else false) = (k && l)) ↔
    (x == k || y == l) = true := by
  cases x <;> cases y <;> cases k <;> cases l <;> decide

private theorem bitTerm_sum (z : Assignment) (bit : Bool) (v : Nat) :
    ((bitTerm bit v).map z).sum = if bit then z (single v) else false := by
  cases bit <;> simp [bitTerm,Bool.zero_eq_false]

theorem binary_exact (z : Assignment) (l k : Literal Nat)
    (couples : z (product l.1 k.1) = z (single l.1)*z (single k.1)) :
    (binaryRow l k).Holds z ↔ Clause.eval (readback z) [l,k] = true := by
  simp only [binaryRow,AffineEquation.Holds,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    bitTerm_sum,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,readback,couples]
  exact binary_truth ..

theorem clause_exact (z : Assignment) (r : Clause Nat) (short : r.length ≤ 2)
    (couples : ∀ l ∈ r, ∀ k ∈ r, z (product l.1 k.1) = z (single l.1)*z (single k.1)) :
    (clauseRow r).Holds z ↔ r.eval (readback z) = true := by
  rcases r with _ | ⟨l,_ | ⟨k,rest⟩⟩
  · simp [clauseRow,AffineEquation.Holds,Clause.eval_nil,Bool.zero_eq_false]
  · simp [clauseRow,AffineEquation.Holds,Clause.eval_cons,Literal.eval,readback]
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
    subst rest
    exact binary_exact z l k (couples l (by simp) k (by simp))

theorem lift_sound {p : Frames} (thin : Thin p.1) {a : Assignment}
    (ordinary : p.1.eval a = true) (affine : p.2.Holds a) : (lift p).Holds (moments a) := by
  intro e he
  simp only [lift,List.mem_append,List.mem_map,List.mem_flatMap] at he
  rcases he with (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | ⟨v,_,r,hr,rfl⟩
  · rw [linear_exact,readback_moments]; exact affine r hr
  · rw [clause_exact (moments a) r (thin r hr) (fun l _ k _ => by rw [moments_product,moments_single,moments_single]),
      readback_moments]
    exact (CNF.eval_eq_true_iff ..).mp ordinary r hr
  · exact multiple_holds v (affine r hr)

theorem lift_coupled_model {p : Frames} (thin : Thin p.1) {z : Assignment} (found : (lift p).Holds z)
    (couples : Coupled (coordinateNames p) z) : p.1.eval (readback z) = true ∧ p.2.Holds (readback z) := by
  refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
  · intro r hr
    exact (clause_exact z r (thin r hr) (fun l hl k hk =>
      couples l.1 (ordinary_names hr hl) k.1 (ordinary_names hr hk))).mp
        (found _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))))
  · intro e he
    exact (linear_exact e z).mp (found _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))))

theorem joint_iff_coupled_lift {p : Frames} (thin : Thin p.1) :
    Joint p ↔ ∃ z,(lift p).Holds z ∧ Coupled (coordinateNames p) z :=
  ⟨fun ⟨a,ha,hb⟩ => ⟨moments a,lift_sound thin ha hb,moments_coupled _ a⟩,
    fun ⟨z,hz,couples⟩ => ⟨readback z,lift_coupled_model thin hz couples⟩⟩

def slice (z : Assignment) (v : Nat) : Assignment := fun w =>
  if z (single v) then z (product v w) else z (product v w) + readback z w

/-- This slice satisfies an affine row exactly when its multiplied row holds,
    once the linear readout satisfies the original row. -/
theorem multiple_iff_slice (z : Assignment) (v : Nat) (e : Eqn) (plain : e.Holds (readback z)) :
    (multiple v e).Holds z ↔ e.Holds (slice z v) := by
  let q := (e.vars.map (fun w => z (product v w))).sum
  have base : (e.vars.map (readback z)).sum = e.rhs := plain
  have rhs (b : Bool) : ((if b then [single v] else []).map z).sum = (b && z (single v)) := by
    cases b <;> simp [Bool.zero_eq_false]
  have left : (multiple v e).Holds z ↔ q + (e.rhs && z (single v)) = false := by
    simp only [multiple,AffineEquation.Holds,List.map_append,List.sum_append,List.map_map,rhs,q]
    rfl
  rw [left]
  cases h : z (single v)
  · have form : slice z v = fun w => z (product v w) + readback z w :=
      funext (fun w => by simp [slice,h])
    have value : (e.vars.map (slice z v)).sum = q + e.rhs := by
      rw [form,List.sum_map_add,base]
    rw [AffineEquation.Holds,value]
    cases e.rhs <;> cases q <;> decide
  · have form : slice z v = fun w => z (product v w) := funext (fun w => by simp [slice,h])
    have value : (e.vars.map (slice z v)).sum = q := by rw [form]
    rw [AffineEquation.Holds,value]
    cases e.rhs <;> cases q <;> decide

theorem lift_affine_consequence {p : Frames} {z : Assignment} (model : (lift p).Holds z)
    {e : Eqn} (entailed : ∀ a,p.2.Holds a → e.Holds a) : (linearRow e).Holds z ∧
      ∀ v ∈ coordinateNames p,(multiple v e).Holds z := by
  have onBase : p.2.Holds (readback z) := fun r hr => (linear_exact r z).mp
    (model _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr))))
  refine ⟨(linear_exact e z).mpr (entailed _ onBase),fun v hv => ?_⟩
  have legal : p.2.Holds (slice z v) := by
    intro r hr
    exact (multiple_iff_slice z v r (onBase r hr)).mp (model _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩)))
  exact (multiple_iff_slice z v e (entailed _ onBase)).mpr (entailed _ legal)

def binaryCheck (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def refute (p : Frames) : Option Bool :=
  if p.1.all binaryCheck then
    if XORSAT.solve (lift p) then none else some false
  else none

theorem refute_exact {p : Frames} {b : Bool} (hit : refute p = some b) : b = true ↔ Joint p := by
  by_cases allowed : p.1.all binaryCheck = true
  · have thin : Thin p.1 := fun r hr => of_decide_eq_true (List.all_eq_true.mp allowed r hr)
    by_cases feasible : XORSAT.solve (lift p) = true
    · simp [refute,allowed,feasible] at hit
    · have value : b = false := by simpa [refute,allowed,feasible,eq_comm] using hit
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,ha,hb⟩
      exact feasible ((XORSAT.solve_eq_true_iff _).mpr ⟨moments a,lift_sound thin ha hb⟩)
  · simp [refute,allowed] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic
