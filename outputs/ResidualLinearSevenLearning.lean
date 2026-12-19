import ResidualLinearSevenProbe
import ResidualTwoClauseBinaryConsequences

namespace CanonicalResidual.LinearTwoPinMinimum.SevenProbe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (candidates candidates_exact denial denial_exact)

set_option maxHeartbeats 650000

def learned (f : CNF Nat) : CNF Nat :=
  (candidates f).filter fun r => refutes (f,denial r)

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

private theorem assign_same (ps : Row) (a : Nat → Bool) (ok : ∀ l ∈ ps,a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun m hm => ok m (List.mem_cons_of_mem _ hm)),
      ← ok l List.mem_cons_self,Function.update_eq_self]

theorem refutes_entails {f : CNF Nat} {r : Row} (yes : refutes (f,denial r) = true) :
    ∀ a : Nat → Bool, f.eval a = true → r.eval a = true := by
  intro a model
  cases h : r.eval a
  · exact False.elim (refutes_sound yes ⟨a,by
      rw [CNF.eval_restrictList,assign_same _ _ ((denial_exact a r).mpr h)]
      exact model⟩)
  · rfl

theorem learned_width {f : CNF Nat} {r : Row} (used : r ∈ learned f) : r.length ≤ 2 :=
  (candidates_exact.mp (List.mem_filter.mp used).1).1

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    refutes_entails (List.mem_filter.mp hr).2 a h⟩⟩

theorem learned_of_seven_source {f g : CNF Nat} (shape : HornPair.LinearThree f) (sub : g ⊆ f)
    (few : g.length ≤ 7) {u v : Nat} {a b : Bool} (apart : u ≠ v)
    (scopeU : u ∈ f.vars) (scopeV : v ∈ f.vars)
    (entails : ∀ w : Nat → Bool, g.eval w = true → Clause.eval w [(u,a),(v,b)] = true) :
    [(u,a),(v,b)] ∈ learned f := by
  let r : Row := [(u,a),(v,b)]
  have scope : r ∈ candidates f := candidates_exact.mpr ⟨by simp [r],by
    intro l used
    rcases List.mem_pair.mp used with rfl | rfl
    · exact scopeU
    · exact scopeV⟩
  have pins : denial r = twoPins u v (!a) (!b) := rfl
  have no : ¬ (g.restrictList (denial r)).Satisfiable := by
    have distinct : ((denial r).map Prod.fst).Nodup := by simp [pins,twoPins,apart]
    intro model
    obtain ⟨w,vals,holds⟩ := (CNF.satisfiable_restrictList_iff g distinct).mp model
    exact Bool.false_ne_true (((denial_exact w r).mp vals).symm.trans (entails w holds))
  apply List.mem_filter.mpr
  refine ⟨scope,?_⟩
  change refutes (f,denial r) = true
  rw [pins] at no ⊢
  exact refutes_of_seven_source shape sub few no

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit

theorem learned_poly : ComputableInPolyTime learned C C := by
  let input := fst C R
  let row := snd C R
  let lits := (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let negative : ComputableInPolyTime denial R R := map lits
  let catalog : ComputableInPolyTime candidates C C :=
    (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly
  exact filterWithInput (test := fun f r => refutes (f,denial r)) catalog
    (refutes_poly.comp (input.prod (negative.comp row)))

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenProbe
