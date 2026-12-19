import ResidualNAEQuadraticCliqueOddTriplesStructure
import ResidualNAEQuadraticCliqueCubicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Iteration (Feasible)

set_option maxHeartbeats 4200000

def anchor (v : Nat) : Nat := 2*v
def mate (v : Nat) : Nat := 2*v+1

def owners (es : List Coupling) : List Nat := List.range 16 ++ (liveNames es).map (· + 16)

def magnitude (es : List Coupling) : Int := 1 + (Budget.edgeMass es : Int)

def lockWeight (es : List Coupling) : Int :=
  4 * magnitude es * (((pairs (owners es)).length : Int) + 1)

def signBand (v : Nat) : Bool := decide (8 ≤ v ∧ v < 16)

def bandWeight (k : Int) (u v : Nat) : Int := if signBand u && signBand v then -k else k

def lockRow (m : Int) (v : Nat) : Coupling := ((anchor v,mate v),-m)

def neutralPair (k : Int) (p : Key) : List Coupling :=
  let w := bandWeight k p.1 p.2
  [uniformRow w (anchor p.1,anchor p.2),uniformRow (-w) (anchor p.1,mate p.2),
    uniformRow (-w) (mate p.1,anchor p.2),uniformRow w (mate p.1,mate p.2)]

def neutralRows (k : Int) (ns : List Nat) : List Coupling := (pairs ns).flatMap (neutralPair k)

def sourceRow (r : Coupling) : Coupling := ((anchor (r.1.1+16),anchor (r.1.2+16)),r.2)

def raw (e : Energy) : Energy :=
  let ns := owners e.2
  let k := magnitude e.2
  let m := lockWeight e.2
  (e.1 - m * (ns.length : Int),
    e.2.map sourceRow ++ ns.map (lockRow m) ++ neutralRows k ns)

def pad (e : Energy) : Energy := Budget.normalize (raw (Budget.normalize e))

def project (a : Nat → Bool) (v : Nat) : Bool := a (anchor (v+16))

def lift (a : Nat → Bool) (x : Nat) : Bool := a (x/2-16)

def defects (a : Nat → Bool) (ns : List Nat) : Nat := ns.countP (fun v => a (anchor v) != a (mate v))

theorem magnitude_positive (es : List Coupling) : 0 < magnitude es := by
  unfold magnitude
  positivity

theorem lift_agrees (a : Nat → Bool) (v : Nat) : lift a (anchor v) = lift a (mate v) := by
  have h : (2*v)/2 = (2*v+1)/2 := by omega
  simp [lift,anchor,mate,h]

theorem project_lift (a : Nat → Bool) : project (lift a) = a := by
  funext v
  simp [project,lift,anchor]

private theorem append_cost (a : Nat → Bool) (es fs : List Coupling) :
    energyCost a (es ++ fs) = energyCost a es + energyCost a fs := by
  simp [energyCost]

private theorem source_cost (a : Nat → Bool) (es : List Coupling) :
    energyCost a (es.map sourceRow) = energyCost (project a) es := by
  simp only [energyCost,List.map_map]
  rfl

private theorem pair_cost (a : Nat → Bool) (k : Int) (p : Key) :
    energyCost a (neutralPair k p) = (bandWeight k p.1 p.2 : ℚ) *
      (spin (a (anchor p.1)) - spin (a (mate p.1))) *
      (spin (a (anchor p.2)) - spin (a (mate p.2))) := by
  simp only [neutralPair,energyCost,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,uniformRow,
    couplingCost,edge_value,Int.cast_neg]
  ring

private theorem pair_floor (a : Nat → Bool) (k : Int) (hk : 0 ≤ k) (p : Key) :
    -4*(k : ℚ) ≤ energyCost a (neutralPair k p) := by
  have pos : (0 : ℚ) ≤ k := by exact_mod_cast hk
  rw [pair_cost]
  let w : ℚ := bandWeight k p.1 p.2
  let x := spin (a (anchor p.1)) - spin (a (mate p.1))
  let y := spin (a (anchor p.2)) - spin (a (mate p.2))
  change -4*(k : ℚ) ≤ w*x*y
  have unit (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]
  have diff (b c : Bool) : |spin b - spin c| ≤ 2 := by
    calc
      _ ≤ |spin b| + |spin c| := abs_sub _ _
      _ = _ := by norm_num [unit]
  have hw : |w| = (k : ℚ) := by
    dsimp [w,bandWeight]
    split <;> simp [abs_of_nonneg pos]
  have hx : |x| ≤ 2 := diff _ _
  have hy : |y| ≤ 2 := diff _ _
  have size : |w*x*y| ≤ (k : ℚ)*2*2 := by
    rw [abs_mul,abs_mul,hw]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx pos) hy (abs_nonneg _) (by positivity)
  have lower := neg_abs_le (w*x*y)
  linarith only [size,lower]

private theorem pairs_floor (a : Nat → Bool) (k : Int) (hk : 0 ≤ k) (ps : List Key) :
    -4*(k : ℚ)*ps.length ≤ energyCost a (ps.flatMap (neutralPair k)) := by
  induction ps with
  | nil => norm_num [energyCost]
  | cons p ps ih =>
    have step := pair_floor a k hk p
    simp only [List.flatMap_cons,append_cost,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [step,ih]

private theorem pair_members {ns : List Nat} {p : Key} (h : p ∈ pairs ns) : p.1 ∈ ns ∧ p.2 ∈ ns := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    rw [pairs_cons,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy⟩
    · obtain ⟨u,v⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ v⟩

private theorem neutral_zero (a : Nat → Bool) (k : Int) (ns : List Nat)
    (agree : ∀ v ∈ ns, a (anchor v) = a (mate v)) : energyCost a (neutralRows k ns) = 0 := by
  have zero (ps : List Key) (allowed : ps ⊆ pairs ns) :
      energyCost a (ps.flatMap (neutralPair k)) = 0 := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hit := pair_members (allowed List.mem_cons_self)
      simp only [List.flatMap_cons,append_cost,ih (fun _ h => allowed (List.mem_cons_of_mem p h)),pair_cost,
        agree _ hit.1,sub_self,mul_zero,zero_mul,add_zero]
  exact zero _ (fun _ h => h)

private theorem lock_cost (a : Nat → Bool) (m : Int) (ns : List Nat) :
    energyCost a (ns.map (lockRow m)) =
      (m : ℚ) * (2*(defects a ns : ℚ) - ns.length) := by
  induction ns with
  | nil => norm_num [energyCost,defects]
  | cons v vs ih =>
    simp only [List.map_cons,energyCost,List.sum_cons] at ih ⊢
    rw [ih]
    cases h : a (anchor v) <;> cases h' : a (mate v) <;>
      simp [lockRow,couplingCost,product,spin,defects,h,h'] <;> ring

theorem lifting_cost (a : Nat → Bool) (e : Energy) :
    energyCost (lift a) (raw e).2 =
      energyCost a e.2 - (lockWeight e.2 : ℚ) * (owners e.2).length := by
  let ns := owners e.2
  have no : defects (lift a) ns = 0 := by
    simp [defects,lift_agrees]
  simp only [raw,append_cost,source_cost,project_lift,lock_cost,neutral_zero _ _ _ (fun v _ => lift_agrees a v)]
  change energyCost a e.2 + (lockWeight e.2 : ℚ) * (2 * (defects (lift a) ns : ℚ) - ns.length) + 0 = _
  rw [no]
  push_cast
  ring

theorem projection_cost (a : Nat → Bool) (e : Energy) :
    energyCost (project a) e.2 - (lockWeight e.2 : ℚ) * (owners e.2).length ≤ energyCost a (raw e).2 := by
  let ns := owners e.2
  let k := magnitude e.2
  let m := lockWeight e.2
  simp only [raw,append_cost,source_cost,lock_cost]
  change energyCost (project a) e.2 - (m : ℚ)*ns.length ≤
    energyCost (project a) e.2 + (m : ℚ)*(2*(defects a ns : ℚ)-ns.length) + energyCost a (neutralRows k ns)
  by_cases good : defects a ns = 0
  · have every : ∀ v ∈ ns, a (anchor v) = a (mate v) := by
      intro v hv
      have none := List.countP_eq_zero.mp good v hv
      simpa using none
    rw [neutral_zero _ _ _ every,good]
    push_cast
    linarith
  · have one : (1 : ℚ) ≤ (defects a ns : ℚ) := by exact_mod_cast (show 1 ≤ defects a ns by omega)
    have kpos : (0 : ℚ) ≤ k := by exact_mod_cast (magnitude_positive e.2).le
    have coef : (m : ℚ) = 4*(k : ℚ)*((pairs ns).length+1) := by simp [m,k,ns,lockWeight]
    have mass : 0 ≤ (m : ℚ) := by rw [coef]; positivity
    have own := mul_le_mul_of_nonneg_left one mass
    have floor := pairs_floor a k (magnitude_positive e.2).le (pairs ns)
    change -4*(k : ℚ)*(pairs ns).length ≤ energyCost a (neutralRows k ns) at floor
    have save : 4*(k : ℚ)*(pairs ns).length ≤ (m : ℚ) := by linarith only [coef,kpos]
    linarith only [own,floor,save,mass]

theorem raw_exact (e : Energy) : Feasible (raw e) ↔ Feasible e := by
  constructor
  · rintro ⟨a,bound⟩
    refine ⟨project a,?_⟩
    have p := projection_cost a e
    change energyCost a (raw e).2 ≤ ((e.1-lockWeight e.2*(owners e.2).length : Int) : ℚ) at bound
    change energyCost (project a) e.2 ≤ (e.1 : ℚ)
    push_cast at bound
    linarith only [p,bound]
  · rintro ⟨a,bound⟩
    refine ⟨lift a,?_⟩
    change energyCost (lift a) (raw e).2 ≤ ((e.1-lockWeight e.2*(owners e.2).length : Int) : ℚ)
    rw [lifting_cost]
    push_cast
    exact sub_le_sub_right bound _

theorem pad_exact (e : Energy) : Feasible (pad e) ↔ Feasible e :=
  (Budget.normalize_feasible _).trans ((raw_exact _).trans (Budget.normalize_feasible e))

#print axioms lifting_cost
#print axioms projection_cost
#print axioms raw_exact
#print axioms pad_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
