import ResidualColourNeighbourhoodBoundaryNAEPrefixPairChoices
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyPadding

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices

open Cslib.Logic.PL Cslib.Complexity
open JointFixed (atSite home)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def template : Formula :=
  [[(4,true),(0,true),(1,true)],[(5,true),(1,true),(7,true)],[(8,true),(6,true),(1,true)],
   [(2,true),(7,true),(4,true)],[(5,true),(2,true),(8,true)],[(2,true),(0,true),(6,true)],
   [(4,true),(8,true),(3,true)],[(0,true),(3,true),(5,true)],[(6,true),(3,true),(7,true)]]

def patch (x : Nat) : Formula := template.relabel (atSite x)

def padded (f : Formula) : Formula := f.relabel home ++ f.distinctVars.flatMap patch

theorem template_repair : List.Forall₂ List.Perm template JointFixed.pattern := by
  unfold template JointFixed.pattern
  repeat' apply List.Forall₂.cons
  all_goals first | exact List.Forall₂.nil | decide +kernel

private theorem repair_relabel (name : Nat → Nat) {f g : Formula} (same : List.Forall₂ List.Perm f g) :
    List.Forall₂ List.Perm (f.relabel name) (g.relabel name) := by
  induction same with
  | nil => exact .nil
  | cons row _ ih => exact .cons (row.map _) ih

theorem padded_repair (f : Formula) : List.Forall₂ List.Perm (padded f) (JointFixed.padded f) := by
  have shells (names : List Nat) : List.Forall₂ List.Perm (names.flatMap patch) (JointFixed.extra names) := by
    induction names with
    | nil => exact .nil
    | cons x xs ih =>
      exact List.rel_append (repair_relabel (atSite x) template_repair) ih
  exact List.rel_append (List.forall₂_refl _) (shells f.distinctVars)

theorem eval_of_row_perms {f g : Formula} (rows : List.Forall₂ List.Perm f g) (a : Nat → Bool) :
    f.evalNAE a = g.evalNAE a := by
  have usual (b : Nat → Bool) : f.eval b = g.eval b := by
    induction rows with
    | nil => rfl
    | @cons r s _ _ row _ ih =>
      have same : r.eval b = s.eval b := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff,row.mem_iff]
      rw [CNF.eval_cons,CNF.eval_cons,same,ih]
  rw [CNF.evalNAE,CNF.evalNAE,usual,usual]

theorem padded_project (f : Formula) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ home = a ∧ (padded f).evalNAE b = true) ↔ f.evalNAE a = true := by
  simp only [eval_of_row_perms (padded_repair f)]
  exact JointFixed.padded_project f a

theorem padded_sat (f : Formula) : (padded f).NAESatisfiable ↔ f.NAESatisfiable :=
  (exists_congr (fun a => by rw [eval_of_row_perms (padded_repair f)])).trans (JointFixed.padded_sat f)

theorem template_exact : template.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)

theorem padded_exact {f : Formula} (shape : f.IsExactThreeDistinct) : (padded f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with main | added
  · exact JointFixed.relabel_ternary home JointFixed.home_injective shape r main
  · obtain ⟨x,_,here⟩ := List.mem_flatMap.mp added
    exact JointFixed.relabel_ternary (atSite x) (JointFixed.indices_left x) template_exact r here

private theorem slots_bounded : ∀ r ∈ template, ∀ v ∈ r.map Prod.fst, v < 9 := by
  unfold template
  decide +kernel

theorem of_padded_var {f : Formula} {v : Nat} (used : v ∈ (padded f).vars) :
    ∃ x ∈ f.distinctVars, ∃ j : Fin 9, v = atSite x j := by
  rw [padded,vars_append] at used
  rcases List.mem_append.mp used with main | shell
  · rw [JointFixed.variable_relabel] at main
    obtain ⟨x,source,rfl⟩ := List.mem_map.mp main
    exact ⟨x,CNF.mem_distinctVars.mpr source,0,rfl⟩
  · obtain ⟨r,inShell,b,inRow⟩ := CNF.mem_vars.mp shell
    obtain ⟨x,live,there⟩ := List.mem_flatMap.mp inShell
    obtain ⟨src,placed,rfl⟩ := List.mem_map.mp there
    have named := List.mem_map_of_mem (f := Prod.fst) inRow
    rw [JointFixed.names_relabel] at named
    obtain ⟨k,inside,eq⟩ := List.mem_map.mp named
    exact ⟨x,live,⟨k,slots_bounded src placed k inside⟩,eq.symm⟩

theorem padded_repair_reduces (f : Formula) :
    (reduce (JointFixed.padded f)).Sublist (f.relabel home) := by
  have sub := renamed_padding_removed (name := id) (fun _ _ e => e) f
  simpa only [CNF.relabel_id] using sub

#print axioms template_repair
#print axioms padded_project
#print axioms padded_exact
#print axioms padded_repair_reduces

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices
