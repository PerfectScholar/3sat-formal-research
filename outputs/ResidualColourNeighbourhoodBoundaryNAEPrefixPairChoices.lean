import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyCoverage

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices

open Cslib.Logic.PL
open RetainedBoundary (Boundary)

set_option maxRecDepth 18000
set_option maxHeartbeats 1750000

inductive Choice where
  | firstSecond
  | firstThird
  | secondThird
  deriving DecidableEq

def orientRow (choice : Choice) (r : Row) : Row :=
  match choice, r with
  | .firstThird, a :: b :: c :: t => a :: c :: b :: t
  | .secondThird, a :: b :: c :: t => c :: b :: a :: t
  | _, _ => r

def orient (choice : Choice) (f : Formula) : Formula := f.map (orientRow choice)

theorem row_perm (choice : Choice) (r : Row) : (orientRow choice r).Perm r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩
  all_goals cases choice <;> try exact List.Perm.refl _
  · exact .cons _ (.swap _ _ _)
  · exact (List.Perm.swap b c (a::t)).trans ((List.Perm.cons b (.swap a c t)).trans (.swap a b (c::t)))

theorem row_involutive (choice : Choice) (r : Row) : orientRow choice (orientRow choice r) = r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ <;> cases choice <;> rfl

theorem orient_involutive (choice : Choice) (f : Formula) : orient choice (orient choice f) = f := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change orientRow choice (orientRow choice r) :: orient choice (orient choice f) = r :: f
    rw [row_involutive,ih]

theorem row_relabel (choice : Choice) (name : Nat → Nat) (r : Row) :
    orientRow choice (r.relabel name) = (orientRow choice r).relabel name := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ <;> cases choice <;> rfl

theorem orient_relabel (choice : Choice) (name : Nat → Nat) (f : Formula) :
    orient choice (f.relabel name) = (orient choice f).relabel name := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change orientRow choice (r.relabel name) :: orient choice (CNF.relabel name f) =
      (orientRow choice r).relabel name :: CNF.relabel name (orient choice f)
    rw [row_relabel,ih]

theorem orient_nae (choice : Choice) (f : Formula) (a : Nat → Bool) :
    (orient choice f).evalNAE a = f.evalNAE a := by
  have rowEq (r : Row) (b : Nat → Bool) : (orientRow choice r).eval b = r.eval b := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,(row_perm choice r).mem_iff]
  have eval (b : Nat → Bool) : (orient choice f).eval b = f.eval b := by
    induction f with
    | nil => rfl
    | cons r f ih =>
      change CNF.eval b (orientRow choice r :: orient choice f) = CNF.eval b (r::f)
      rw [CNF.eval_cons,CNF.eval_cons,rowEq,ih]
  rw [CNF.evalNAE,CNF.evalNAE,eval,eval]

theorem vars_orient {choice : Choice} {f : Formula} {x : Nat} :
    x ∈ (orient choice f).vars ↔ x ∈ f.vars := by
  constructor
  · intro used
    obtain ⟨r,listed,b,found⟩ := CNF.mem_vars.mp used
    obtain ⟨src,inside,rfl⟩ := List.mem_map.mp listed
    exact CNF.mem_vars.mpr ⟨src,inside,b,(row_perm choice src).mem_iff.mp found⟩
  · intro used
    obtain ⟨r,listed,b,found⟩ := CNF.mem_vars.mp used
    exact CNF.mem_vars.mpr ⟨orientRow choice r,List.mem_map_of_mem listed,b,(row_perm choice r).mem_iff.mpr found⟩

def reduceWith (choice : Choice) (f : Formula) : Formula := orient choice (reduce (orient choice f))

theorem reduce_with_projects (choice : Choice) (f : Formula) (a : Nat → Bool) :
    (reduceWith choice f).evalNAE a = true ↔ Boundary f (mask (orient choice f)) a := by
  rw [reduceWith,orient_nae,reduce_projects]
  simp only [Boundary,orient_nae]

theorem reduce_with_sat (choice : Choice) (f : Formula) : (reduceWith choice f).NAESatisfiable ↔ f.NAESatisfiable := by
  simp only [reduceWith,CNF.NAESatisfiable,orient_nae]
  exact (reduce_sat (orient choice f)).trans (exists_congr (fun a => by rw [orient_nae]))

theorem reduce_with_sublist (choice : Choice) (f : Formula) : (reduceWith choice f).Sublist f := by
  have sub := (reduce_sublist (orient choice f)).map (orientRow choice)
  change (reduceWith choice f).Sublist (orient choice (orient choice f)) at sub
  rwa [orient_involutive] at sub

theorem reduce_with_idempotent (choice : Choice) (f : Formula) :
    reduceWith choice (reduceWith choice f) = reduceWith choice f := by
  simp only [reduceWith,orient_involutive,reduce_idempotent]

def sweep (choices : List Choice) (f : Formula) : Formula := choices.foldl (fun g c => reduceWith c g) f

theorem schedule_fixed {f : Formula} (fixed : ∀ c, reduceWith c f = f) (choices : List Choice) : sweep choices f = f := by
  induction choices with
  | nil => rfl
  | cons c more ih =>
    change sweep more (reduceWith c f) = f
    rw [fixed c,ih]

#print axioms reduce_with_projects
#print axioms reduce_with_sublist
#print axioms reduce_with_idempotent
#print axioms schedule_fixed

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices
