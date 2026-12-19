import ResidualConditionalPartitionResidualProfile

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL

set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

def tidy (f : CNF Nat) : CNF Nat := f.map List.dedup

private theorem clause_dedup_eval (r : Clause Nat) (a : Assignment) :
    Clause.eval a r.dedup = r.eval a := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem tidy_eval (f : CNF Nat) (a : Assignment) : (tidy f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [tidy,List.forall_mem_map,clause_dedup_eval]

theorem tidy_sat (f : CNF Nat) : (tidy f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [tidy_eval])

def widths (s : Switch) (b : Bool) (f : CNF Nat) : List Nat :=
  ((f.restrict s.1 b).map (blockRow s b) |>.filter
    (fun r => !SignedPropagationSubstitution.tautology r)).map (fun r => r.dedup.length)

private theorem widths_before_join {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    (rs : CNF Nat) (off : ∀ r ∈ rs,∀ l ∈ r,l.1 ≠ s.1) :
    ((SignedPropagationSubstitution.rewrite (substAt s ks b) rs).map (fun r => r.dedup.length)) =
      ((rs.map (blockRow s b)).filter (fun r => !SignedPropagationSubstitution.tautology r)).map
        (fun r => r.dedup.length) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun q h => off q (List.mem_cons_of_mem _ h))
    have head := off r List.mem_cons_self
    have taut := image_taut_iff_block_taut ok head
    have length := image_width_from_blocks ok head
    change ((rs.map (imageRow s ks b)).filter (fun t => !SignedPropagationSubstitution.tautology t)).map
      (fun r => r.dedup.length) = _ at tail
    change ((((imageRow s ks b r) :: rs.map (imageRow s ks b)).filter
        (fun t => !SignedPropagationSubstitution.tautology t)).map (fun r => r.dedup.length)) =
      (((blockRow s b r :: rs.map (blockRow s b)).filter
        (fun t => !SignedPropagationSubstitution.tautology t)).map (fun r => r.dedup.length))
    cases same : SignedPropagationSubstitution.tautology (blockRow s b r) <;>
      simp [same,taut,length,tail]

theorem normalized_width_profile {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    (f : CNF Nat) :
    (tidy (image s ks b f)).map List.length = widths s b f := by
  unfold tidy image widths
  rw [List.map_map]
  apply widths_before_join ok
  intro r used l member eq
  have present : l.1 ∈ (f.restrict s.1 b).vars := CNF.mem_vars.mpr ⟨r,used,l.2,member⟩
  rw [eq] at present
  exact CNF.notMem_vars_restrict f s.1 b present

theorem normalized_profile_independent {s : Switch} {b : Bool} {ks js : Keys}
    (one : PhaseKeys s b ks) (two : PhaseKeys s b js) (f : CNF Nat) :
    (tidy (image s ks b f)).map List.length = (tidy (image s js b f)).map List.length :=
  (normalized_width_profile one f).trans (normalized_width_profile two f).symm

theorem normalized_binary_iff {s : Switch} {b : Bool} {ks : Keys} (ok : PhaseKeys s b ks)
    (f : CNF Nat) : binary (tidy (image s ks b f)) = true ↔ ∀ k ∈ widths s b f,k ≤ 2 := by
  rw [binary_exact,← normalized_width_profile ok f]
  simp only [List.forall_mem_map]

def narrowOn (s : Switch) (b : Bool) (f : CNF Nat) : Bool :=
  (widths s b f).all fun k => decide (k ≤ 2)

theorem narrowOn_exact {s : Switch} {b : Bool} {ks : Keys} (ok : PhaseKeys s b ks)
    (f : CNF Nat) : narrowOn s b f = true ↔ binary (tidy (image s ks b f)) = true := by
  rw [normalized_binary_iff ok f]
  simp [narrowOn,List.all_eq_true]

private theorem cannot_have_complement {r : Clause Tag}
    (live : SignedPropagationSubstitution.tautology r = false) {l m : Literal Tag}
    (hl : l ∈ r) (hm : m ∈ r) (names : l.1 = m.1) : l = m := by
  by_cases sign : l.2 = m.2
  · exact Prod.ext names sign
  · have flipped : m.2 = !l.2 := by
      cases x : l.2 <;> cases y : m.2 <;> simp_all
    have opposite : PropagationRepair.opposite l = m := Prod.ext names flipped.symm
    have yes : SignedPropagationSubstitution.tautology r = true :=
      List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (opposite.symm ▸ hm)⟩
    exact (Bool.false_ne_true (live.symm.trans yes)).elim

theorem surviving_width_counts_blocks (r : Clause Tag)
    (live : SignedPropagationSubstitution.tautology r = false) :
    r.dedup.length = (r.map Prod.fst).dedup.length := by
  have one : (r.dedup.map Prod.fst).Nodup :=
    List.Nodup.map_on (fun l hl m hm equal => cannot_have_complement live
      (List.mem_dedup.mp hl) (List.mem_dedup.mp hm) equal) (List.nodup_dedup _)
  have same : (r.dedup.map Prod.fst).Perm (r.map Prod.fst).dedup := by
    apply (List.perm_ext_iff_of_nodup one (List.nodup_dedup _)).mpr
    intro x
    simp [List.mem_map]
  simpa only [List.length_map] using same.length_eq

end CanonicalResidual.ConditionalPartitionParity.Transversal
