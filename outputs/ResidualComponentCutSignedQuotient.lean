import ResidualComponentCutSignedQuotientBinary
import ResidualSemanticSupportBinaryQuotient

/-! Rewrite literals one at a time using two-variable representative facts. -/
namespace CanonicalResidual.ComponentCutSignedQuotient

open Cslib.Logic.PL Finset
open SemanticSupport
open SignedPropagationSubstitution (Substitution signedValue)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

def representativeFact (s : Substitution Nat) (v : Nat) : Fact Nat where
  scope := {v,(s v).1}
  holds a := SignedPropagationSubstitution.restore s a v = a v
  equalOn same := by
    unfold SignedPropagationSubstitution.restore
    rw [same _ (by simp),same _ (by simp)]

theorem alias_width (s : Substitution Nat) (v : Nat) : (representativeFact s v).scope.card ≤ 2 := by
  change (insert v ({(s v).1} : Finset Nat)).card ≤ 2
  exact (card_insert_le ..).trans (by simp)

theorem representative_fact {input : Fact Nat → Prop} {f : CNF Nat} {w v : Nat}
    (two : 2 ≤ w) (rows : RowsFrom input w f) (live : v ∈ f.vars) :
    Derivation input 2 w (representativeFact (HornPair.assignmentAt f (BinaryQuotient.edges f)) v) := by
  let core := SignedSaturation.smallRows f
  let s := HornPair.assignmentAt f (BinaryQuotient.edges f)
  have width : RowBound core 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have implies' : ∀ a, core.eval a = true → (representativeFact s v).holds a := by
    intro a model
    exact HornPair.assignmentAt_forced live (fun _ used => BinaryQuotient.edge_core_sound a model used)
  exact transfer_rows two (binary_consequence width (representativeFact s v) (alias_width s v) implies')
    (fun r used => rows r (List.mem_filter.mp used).1)

private theorem renamed_holds (s : Substitution Nat) (l : Literal Nat) (a : Nat → Bool)
    (same : (representativeFact s l.1).holds a) (literal : a l.1 = l.2) :
    a (SignedPropagationSubstitution.rename s l).1 = (SignedPropagationSubstitution.rename s l).2 := by
  change signedValue (a (s l.1).1) (s l.1).2 = a l.1 at same
  change a (s l.1).1 = signedValue l.2 (s l.1).2
  rw [← literal,← same]
  cases (s l.1).2 <;> cases a (s l.1).1 <;> rfl

private theorem rename_suffix {input : Fact Nat → Prop} {w : Nat} (s : Substitution Nat)
    (head suffix : Clause Nat) (width : (head ++ suffix).length ≤ w)
    (row : Derivation input 2 w (clauseFact (head ++ suffix)))
    (aliases : ∀ l ∈ suffix, Derivation input 2 w (representativeFact s l.1)) :
    Derivation input 2 w (clauseFact (head ++ suffix.map (SignedPropagationSubstitution.rename s))) := by
  induction suffix generalizing head with
  | nil => exact row
  | cons l tail ih =>
    let next := head ++ [SignedPropagationSubstitution.rename s l]
    have length : (next ++ tail).length ≤ w := by
      simpa only [next,List.append_assoc,List.singleton_append,List.length_append,List.length_cons]
        using width
    have adjusted : Derivation input 2 w (clauseFact (next ++ tail)) := by
      apply infer_two ((clause_width _).trans length) row (aliases l List.mem_cons_self)
      intro a clause sign
      obtain ⟨hit,inside,model⟩ := (Clause.eval_eq_true_iff ..).mp clause
      apply (Clause.eval_eq_true_iff ..).mpr
      rcases List.mem_append.mp inside with old | current
      · exact ⟨hit,List.mem_append_left _ (List.mem_append_left _ old),model⟩
      · rcases List.mem_cons.mp current with atHead | later
        · subst hit
          exact ⟨SignedPropagationSubstitution.rename s l,List.mem_append_left _ (List.mem_append_right _ (by simp)),
            renamed_holds s l a sign model⟩
        · exact ⟨hit,List.mem_append_right _ later,model⟩
    simpa only [next,List.append_assoc,List.singleton_append,List.map_cons] using
      ih next length adjusted (fun x hx => aliases x (List.mem_cons_of_mem _ hx))

theorem rename_row {input : Fact Nat → Prop} {w : Nat} (s : Substitution Nat)
    (r : Clause Nat) (width : r.length ≤ w) (row : Derivation input 2 w (clauseFact r))
    (aliases : ∀ l ∈ r, Derivation input 2 w (representativeFact s l.1)) :
    Derivation input 2 w (clauseFact (r.map (SignedPropagationSubstitution.rename s))) :=
  rename_suffix s [] r width row aliases

theorem quotient_rows {input : Fact Nat → Prop} {f : CNF Nat} {w : Nat}
    (two : 2 ≤ w) (width : RowBound f w) (rows : RowsFrom input w f) :
    RowsFrom input w (BinaryQuotient.prepare f) := by
  let s := HornPair.assignmentAt f (BinaryQuotient.edges f)
  intro r used
  change r ∈ (HornPair.clean (SignedPropagationSubstitution.rewrite s f)).dedup at used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨src,original,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  have renamed := rename_row s src (width src original) (rows src original) (fun l hl =>
    representative_fact two rows (CNF.mem_vars.mpr ⟨src,original,l.2,hl⟩))
  have len : ((src.map (SignedPropagationSubstitution.rename s)).dedup).length ≤ w :=
    (List.dedup_sublist _).length_le.trans (by simpa using width src original)
  apply infer_one ((clause_width _).trans len) renamed
  intro a model
  obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp model
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr hl,val⟩

end CanonicalResidual.ComponentCutSignedQuotient
