import ResidualAffineNonnegativeSupport
import ResidualAffineCoverMultiplicity
import ResidualAffineCoverPhaseBudget

/-! Recover affine laws of the surviving assignments from a nonnegative
quadratic in the denial count. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineCoverLeaf (Query SAT bottom)
open AffineRelativeBasis (holds_append)
open AffineCoverMultiplicity (pairs tally hits hits_zero tally_pair_square)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

set_option maxHeartbeats 2600000
set_option maxRecDepth 14500

def table (k : Nat) (q : Query) : Table :=
  (q.1,(k : Int)*((k : Int)+1)) ::
    (q.2.map fun d => (d ++ q.1,-2*(k : Int))) ++
    ((pairs q.2).map fun d => ((d.1 ++ d.2) ++ q.1,2))

private theorem atom_value (a : Assignment) (F : Equations) (c : Int)
    (ds : List α) (sys : α → Equations) :
    value a (ds.map fun d => (sys d ++ F,c)) =
      indicator F a * ((tally (fun d => by classical exact decide ((sys d).Holds a)) ds : Int) * c) := by
  classical
  induction ds with
  | nil => simp [value,tally]
  | cons x xs ih =>
    have expose : value a ((sys x ++ F,c) :: (xs.map fun d => (sys d ++ F,c))) =
        indicator (sys x ++ F) a*c + value a (xs.map fun d => (sys d ++ F,c)) := rfl
    rw [List.map_cons,expose,ih,Gram.indicator_append]
    by_cases h : (sys x).Holds a <;>
      simp only [indicator,h,ite_true,ite_false,tally,List.map_cons,List.sum_cons,decide_eq_true_eq,
        Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;> ring

theorem table_value (k : Nat) (q : Query) (a : Assignment) :
    value a (table k q) =
      indicator q.1 a * (((hits a q.2 : Int)-(k : Int))*((hits a q.2 : Int)-(k : Int)-1)) := by
  classical
  have head : value a (table k q) = indicator q.1 a*((k : Int)*((k : Int)+1)) +
      value a ((q.2.map fun d => (d ++ q.1,-2*(k : Int))) ++
        ((pairs q.2).map fun d => ((d.1 ++ d.2) ++ q.1,2))) := rfl
  rw [head,Gram.value_append,atom_value,atom_value]
  have same (p : Equations × Equations) :
      decide ((p.1 ++ p.2).Holds a) = (decide (p.1.Holds a) && decide (p.2.Holds a)) := by
    simp [holds_append]
  simp only [same]
  have id := tally_pair_square (fun d : Equations => decide (d.Holds a)) q.2
  have cast : 2*(tally (fun d : Equations × Equations => decide (d.1.Holds a) && decide (d.2.Holds a))
      (pairs q.2) : Int) + (hits a q.2 : Int) = (hits a q.2 : Int)^2 := by
    unfold hits
    exact_mod_cast id
  rw [show tally (fun d : Equations => decide (d.Holds a)) q.2 = hits a q.2 from rfl]
  have expand : 2*(tally (fun d : Equations × Equations => decide (d.1.Holds a) && decide (d.2.Holds a))
      (pairs q.2) : Int) = (hits a q.2 : Int)^2-(hits a q.2 : Int) := by omega
  rw [mul_comm (tally _ _ : Int) (2 : Int),expand]
  ring

theorem table_nonnegative (k : Nat) (q : Query) : Nonnegative.NonnegativeValues (table k q) := by
  classical
  intro a
  rw [table_value]
  have first : 0 ≤ indicator q.1 a := by by_cases h : q.1.Holds a <;> simp [indicator,h]
  apply mul_nonneg first
  by_cases le : (hits a q.2 : Int) ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem model_has_slack {k : Nat} (positive : 0 < k) {q : Query} {a : Assignment}
    (model : AffineCoverClosure.Holds q a) : value a (table k q) ≠ 0 := by
  classical
  rw [table_value,(hits_zero a q.2).mpr model.2]
  have kpos : (0 : Int) < k := by exact_mod_cast positive
  simp only [indicator,model.1,ite_true,one_mul,Nat.cast_zero,zero_sub]
  exact mul_ne_zero (by omega) (by omega)

def envelope (k : Nat) (q : Query) : Equations :=
  (Nonnegative.hull (table k q)).getD bottom

private theorem bottom_never (a : Assignment) : ¬ bottom.Holds a := by
  simp [bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

theorem envelope_contains {k : Nat} {q : Query} {a : Assignment}
    (nonzero : value a (table k q) ≠ 0) : (envelope k q).Holds a := by
  simp only [envelope,Nonnegative.hull_eq (table_nonnegative k q)]
  cases found : hull (table k q) with
  | none => exact (nonzero ((hull_none _).mp found a)).elim
  | some h => exact (hull_exact found).1 a nonzero

theorem envelope_least (k : Nat) (q : Query) {g : Equations} (guard : Closed (table k q,g)) :
    ∀ a : Assignment,(envelope k q).Holds a → g.Holds a := by
  intro a model
  simp only [envelope,Nonnegative.hull_eq (table_nonnegative k q)] at model
  cases h : hull (table k q) with
  | none => exact (bottom_never a (by simpa only [h,Option.getD_none] using model)).elim
  | some found => exact (hull_exact h).2.1 g guard a (by simpa only [h,Option.getD_some] using model)

theorem envelope_refines (k : Nat) (q : Query) {a : Assignment}
    (learned : (envelope k q).Holds a) : q.1.Holds a := by
  refine envelope_least k q (fun x nonzero => ?_) a learned
  classical
  by_contra no
  exact nonzero (by simp [table_value,indicator,no])

theorem no_gain_of_spanning {q : Query} {k : Nat} (positive : 0 < k)
    (spans : ∀ g : Equations, (∀ x : Assignment,AffineCoverClosure.Holds q x → g.Holds x) →
      ∀ x : Assignment,q.1.Holds x → g.Holds x) (a : Assignment) :
    (envelope k q).Holds a ↔ q.1.Holds a :=
  ⟨envelope_refines k q,
    spans (envelope k q) (fun _ model => envelope_contains (model_has_slack positive model)) a⟩

def tightenAt (k : Nat) (q : Query) : Query := (envelope k q,q.2)

theorem tightenAt_exact {k : Nat} (positive : 0 < k) (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (tightenAt k q) a ↔ AffineCoverClosure.Holds q a := by
  constructor
  · intro h
    exact ⟨envelope_refines k q h.1,h.2⟩
  · intro original
    exact ⟨envelope_contains (model_has_slack positive original),original.2⟩

def index (q : Query) : Nat := max 1 (AffineCoverMultiplicity.single q / AffineCoverMultiplicity.scale q)

def tighten (q : Query) : Query := tightenAt (index q) q

theorem tighten_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (tighten q) a ↔ AffineCoverClosure.Holds q a :=
  tightenAt_exact (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)) q a

def run (q : Query) : Option Bool :=
  let residual := tighten q
  (AffineCoverMultiplicity.run residual).orElse (fun _ => AffineCoverPhaseBudget.run residual)

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q := by
  suffices b = true ↔ SAT (tighten q) from this.trans (exists_congr (tighten_exact q))
  cases first : AffineCoverMultiplicity.run (tighten q) with
  | none => exact AffineCoverPhaseBudget.run_exact (by simpa only [run,first,Option.orElse_none] using hit)
  | some bit =>
    obtain rfl := Option.some.inj (by simpa only [run,first,Option.orElse_some] using hit)
    exact AffineCoverMultiplicity.run_exact first

#print axioms table_value
#print axioms table_nonnegative
#print axioms model_has_slack
#print axioms envelope_contains
#print axioms envelope_least
#print axioms envelope_refines
#print axioms no_gain_of_spanning
#print axioms tightenAt_exact
#print axioms tighten_exact
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull
