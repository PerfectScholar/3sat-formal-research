import ResidualInterfaceSplit
import ResidualBatchSeparatorSchedule

/-! Two certified sides are independent calls, with no branching on the interface. -/
namespace CanonicalResidual.InterfaceSplit

open Cslib Cslib.Complexity Cslib.Logic.PL

def solveUsing (selector : Key → Option (Key × Key)) (k cap : Nat) : Nat → Key → Bool
  | 0, f => BatchSeparators.solve k cap f
  | fuel+1, f =>
    match selector f with
    | none => BatchSeparators.solve k cap f
    | some (g,h) => solveUsing selector k cap fuel g && solveUsing selector k cap fuel h

theorem solveUsing_correct {selector : Key → Option (Key × Key)}
    (sound : ∀ {f g h}, selector f = some (g,h) → (Sat f ↔ Sat g ∧ Sat h))
    (k cap fuel : Nat) (f : Key) : solveUsing selector k cap fuel f = true ↔ Sat f := by
  induction fuel generalizing f with
  | zero => exact BatchSeparators.solve_correct k cap f
  | succ fuel ih =>
    cases chosen : selector f with
    | none => simpa only [solveUsing,chosen] using BatchSeparators.solve_correct k cap f
    | some pair =>
      obtain ⟨g,h⟩ := pair
      simpa only [solveUsing,chosen,Bool.and_eq_true,ih] using (sound chosen).symm

def solveWith (marks : Key → Row) (k cap : Nat) : Nat → Key → Bool := solveUsing (chooseWith marks cap) k cap

theorem solveWith_correct {marks : Key → Row} (names : ∀ key, Obligation.names (marks key) ⊆ vars key)
    (k cap fuel : Nat) (f : Key) : solveWith marks k cap fuel f = true ↔ Sat f :=
  solveUsing_correct (fun chosen => (chooseWith_sound names chosen).1) k cap fuel f

def solve := solveWith SignedPlan.plan

theorem solve_correct (k cap fuel : Nat) (f : Key) : solve k cap fuel f = true ↔ Sat f :=
  solveWith_correct plan_vars k cap fuel f

def visitsWith (marks : Key → Row) (cap : Nat) : Nat → Key → Nat
  | 0, _ => 1
  | fuel+1, f =>
    match chooseWith marks cap f with
    | none => 1
    | some (g,h) => 1+visitsWith marks cap fuel g+visitsWith marks cap fuel h

theorem visit_boundWith {marks : Key → Row} (names : ∀ key, Obligation.names (marks key) ⊆ vars key)
    (cap fuel : Nat) (f : Key) : visitsWith marks cap fuel f ≤ (vars f).card+1 := by
  induction fuel generalizing f with
  | zero => exact Nat.one_le_iff_ne_zero.mpr (by simp)
  | succ fuel ih =>
    cases chosen : chooseWith marks cap f with
    | none => simp [visitsWith,chosen]
    | some pair =>
      obtain ⟨g,h⟩ := pair
      have sum := (chooseWith_sound names chosen).2
      have l := ih g
      have r := ih h
      simp only [visitsWith,chosen]
      omega

def visits := visitsWith SignedPlan.plan

theorem visit_bound (cap fuel : Nat) (f : Key) : visits cap fuel f ≤ (vars f).card+1 :=
  visit_boundWith plan_vars cap fuel f

def scansWith (marks : Key → Row) (cap : Nat) : Nat → Key → Nat
  | 0, _ => 0
  | fuel+1, f =>
    match chooseWith marks cap f with
    | none => (seeds f).length
    | some (g,h) => (seeds f).length+scansWith marks cap fuel g+scansWith marks cap fuel h

theorem scan_boundWith {marks : Key → Row} (names : ∀ key, Obligation.names (marks key) ⊆ vars key)
    (cap fuel n : Nat) (f : Key) (size : (vars f).card ≤ n) :
    scansWith marks cap fuel f ≤ 2*n^2 * visitsWith marks cap fuel f := by
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    have localBound := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left size 2)
    cases chosen : chooseWith marks cap f with
    | none => simpa only [scansWith,visitsWith,chosen,seed_count,Nat.mul_one] using localBound
    | some pair =>
      obtain ⟨g,h⟩ := pair
      have sum := (chooseWith_sound names chosen).2
      have l := ih g (by omega)
      have r := ih h (by omega)
      simpa only [scansWith,visitsWith,chosen,seed_count,Nat.mul_add,Nat.mul_one] using
        Nat.add_le_add (Nat.add_le_add localBound l) r

def scans := scansWith SignedPlan.plan

theorem scan_bound (cap fuel n : Nat) (f : Key) (size : (vars f).card ≤ n) :
    scans cap fuel f ≤ 2*n^2 * visits cap fuel f := scan_boundWith plan_vars cap fuel n f size

theorem root_scansWith {marks : Key → Row} (names : ∀ key, Obligation.names (marks key) ⊆ vars key)
    (cap : Nat) (f : Key) : scansWith marks cap (vars f).card f ≤ 2*(vars f).card^2*((vars f).card+1) :=
  (scan_boundWith names _ _ _ _ le_rfl).trans (Nat.mul_le_mul_left _ (visit_boundWith names _ _ _))

theorem root_scans (cap : Nat) (f : Key) :
    scans cap (vars f).card f ≤ 2*(vars f).card^2*((vars f).card+1) := root_scansWith plan_vars cap f

def decideWith (marks : Key → Row) (k cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let f := encode (Obligation.preprocess rows)
    solveWith marks k cap (vars f).card f

theorem decideWith_correct {marks : Key → Row} (names : ∀ key, Obligation.names (marks key) ⊆ vars key)
    (k cap : Nat) (rows : CNF Nat) : decideWith marks k cap rows = true ↔ rows ∈ ThreeSAT := by
  change decideWith marks k cap rows = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [decideWith,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,solveWith_correct names,
    sat_encode,Obligation.preprocess_sat]

def decideWithInterface := decideWith SignedPlan.plan

theorem decideWithInterface_correct (k cap : Nat) (rows : CNF Nat) :
    decideWithInterface k cap rows = true ↔ rows ∈ ThreeSAT := decideWith_correct plan_vars k cap rows

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.root_scans
#print axioms CanonicalResidual.InterfaceSplit.decideWithInterface_correct
