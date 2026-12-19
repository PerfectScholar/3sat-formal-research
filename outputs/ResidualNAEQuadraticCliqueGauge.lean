import ResidualNAEQuadraticCliqueCompilerReach

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge

open Cslib.Logic.PL Cslib.Complexity
open Iteration (Feasible evalInteger_exact)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 2400000

def demand (negative : Bool) (r : Coupling) : Bool := Budget.preferred r == negative

def checks (negative : Bool) (es : List Coupling) : Pins := es.map (fun r => (r.1,demand negative r))

def switchable (negative : Bool) (es : List Coupling) : Bool := XORSAT.solve (equations (checks negative es))

def Switches (negative : Bool) (es : List Coupling) (g : Nat → Bool) : Prop :=
  ∀ r ∈ es, edgeBit g r.1 = demand negative r

theorem switchable_exact (negative : Bool) (es : List Coupling) :
    switchable negative es = true ↔ ∃ g, Switches negative es g := by
  rw [switchable,XORSAT.solve_eq_true_iff]
  apply exists_congr
  intro g
  rw [pins_hold]
  constructor
  · intro h r hr
    exact h _ (List.mem_map_of_mem hr)
  · intro h p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact h r hr

def magnitudeRow (r : Coupling) : Coupling := (r.1,(r.2.natAbs : Int))

def magnitudes (es : List Coupling) : List Coupling := es.map magnitudeRow

def switchAssignment (g a : Nat → Bool) : Nat → Bool := fun x => a x ^^ g x

theorem switch_twice (g a : Nat → Bool) : switchAssignment g (switchAssignment g a) = a := by
  funext x
  change ((a x ^^ g x) ^^ g x) = a x
  cases a x <;> cases g x <;> rfl

@[simp] theorem magnitude_keys (es : List Coupling) : (magnitudes es).map Prod.fst = es.map Prod.fst := by
  simp [magnitudes,magnitudeRow,List.map_map,Function.comp_def]

@[simp] theorem live_magnitudes (es : List Coupling) : liveNames (magnitudes es) = liveNames es := by
  simp [liveNames,magnitudes,magnitudeRow,List.flatMap_map]

@[simp] theorem magnitude_mass (es : List Coupling) : absoluteMass (magnitudes es) = absoluteMass es := by
  simp only [absoluteMass,magnitudes,magnitudeRow,List.map_map,Function.comp_def,Int.natAbs_natCast]

theorem magnitude_canonical {es : List Coupling} (h : Fixed.Canonical es) : Fixed.Canonical (magnitudes es) := by
  refine ⟨by simpa using h.1,?_⟩
  intro p seen
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
  obtain ⟨ordered,nonzero⟩ := h.2 r hr
  refine ⟨ordered,?_⟩
  simpa [magnitudeRow] using nonzero

private theorem sign_read (r : Coupling) : (r.2 : ℚ) = spin (Budget.preferred r) * (r.2.natAbs : ℚ) := by
  by_cases h : 0 < r.2
  · have eq : (r.2.natAbs : Int) = r.2 := Int.natAbs_of_nonneg h.le
    have same : (r.2.natAbs : ℚ) = (r.2 : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun w : Int => (w : ℚ)) eq
    simp [Budget.preferred,h,spin,same]
  · have eq : (r.2.natAbs : Int) = -r.2 := by
      rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega)]
    have same : (r.2.natAbs : ℚ) = -(r.2 : ℚ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun w : Int => (w : ℚ)) eq
    simp [Budget.preferred,h,spin,same]

private theorem spin_xor (a b : Bool) : spin (a ^^ b) = spin a * spin (!b) := by
  cases a <;> cases b <;> norm_num [spin]

private theorem switched_sign (p negative x y : Bool) (h : (x ^^ y) = (p == negative)) :
    spin p = spin (!negative) * (spin (!x) * spin (!y)) := by
  cases p <;> cases negative <;> cases x <;> cases y <;> simp_all [spin]

theorem switch_energy {negative : Bool} {es : List Coupling} {g : Nat → Bool}
    (h : Switches negative es g) (a : Nat → Bool) :
    energyCost a es = spin (!negative) * energyCost (switchAssignment g a) (magnitudes es) := by
  have row (r : Coupling) (hr : r ∈ es) : couplingCost a r =
      spin (!negative) * couplingCost (switchAssignment g a) (magnitudeRow r) := by
    have sign := switched_sign (Budget.preferred r) negative (g r.1.1) (g r.1.2) (h r hr)
    simp only [couplingCost,product,switchAssignment,magnitudeRow,spin_xor,Int.cast_natCast]
    rw [sign_read,sign]
    ring
  induction es with
  | nil => simp [energyCost,magnitudes]
  | cons r rs ih =>
    have sub : Switches negative rs g := fun x hx => h x (List.mem_cons_of_mem _ hx)
    change couplingCost a r + energyCost a rs = spin (!negative) *
      (couplingCost (switchAssignment g a) (magnitudeRow r) + energyCost (switchAssignment g a) (magnitudes rs))
    rw [row r List.mem_cons_self, ih sub (fun x hx => row x (List.mem_cons_of_mem _ hx))]
    ring

theorem feasible_magnitudes {e : Energy} {g : Nat → Bool} (h : Switches false e.2 g) :
    Feasible (e.1,magnitudes e.2) ↔ Feasible e := by
  have equal (a : Nat → Bool) : energyCost a e.2 = energyCost (switchAssignment g a) (magnitudes e.2) := by
    simpa [spin] using switch_energy h a
  constructor
  · rintro ⟨a,ok⟩
    refine ⟨switchAssignment g a,?_⟩
    simpa only [equal,switch_twice] using ok
  · rintro ⟨a,ok⟩
    exact ⟨switchAssignment g a,(equal a) ▸ ok⟩

theorem all_preferred_floor {e : Energy} {a : Nat → Bool} (h : Switches true e.2 a) :
    Feasible e ↔ Budget.floor e.2 ≤ e.1 := by
  constructor
  · intro existsModel
    exact le_of_not_gt (fun bad => Budget.floor_rejects bad existsModel)
  · intro enough
    have zero : (e.2.map (Budget.defect a)).sum = 0 := by
      have agree (r : Coupling) (hr : r ∈ e.2) : Budget.defect a r = 0 := by
        have eq : edgeBit a r.1 = Budget.preferred r := by simpa [demand] using h r hr
        simp [Budget.defect,eq]
      have zeroes : e.2.map (Budget.defect a) = e.2.map (fun _ => 0) := List.map_congr_left agree
      simp [zeroes,List.map_const',List.sum_replicate]
    have score : Iteration.evalInteger e.2 a ≤ e.1 := by
      rw [Budget.score_decomposition,zero]
      simpa using enough
    refine ⟨a,?_⟩
    rw [← evalInteger_exact]
    exact_mod_cast score

private theorem bit_at_edge (g : Nat → Bool) (u v : Nat) : edgeBit g (edge u v) = (g u ^^ g v) := by
  by_cases h : u ≤ v <;> simp [edge,h,edgeBit,Bool.xor_comm]

theorem triangle_sign {negative : Bool} {es : List Coupling} {g : Nat → Bool}
    (h : Switches negative es g) {u v z : Nat} {a b c : Int}
    (ab : (edge u v,a) ∈ es) (bc : (edge v z,b) ∈ es) (ca : (edge z u,c) ∈ es) :
    (Budget.preferred (edge u v,a) ^^ Budget.preferred (edge v z,b) ^^ Budget.preferred (edge z u,c)) = !negative := by
  have x := h _ ab
  have y := h _ bc
  have w := h _ ca
  rw [bit_at_edge] at x y w
  simp only [demand] at x y w
  generalize g u = gu at x y w
  generalize g v = gv at x y w
  generalize g z = gz at x y w
  generalize Budget.preferred (edge u v,a) = p at x ⊢
  generalize Budget.preferred (edge v z,b) = q at y ⊢
  generalize Budget.preferred (edge z u,c) = r at w ⊢
  cases negative <;> cases gu <;> cases gv <;> cases gz <;> cases p <;> cases q <;> cases r <;> simp_all

#print axioms switchable_exact
#print axioms switch_energy
#print axioms feasible_magnitudes
#print axioms all_preferred_floor
#print axioms triangle_sign

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge
