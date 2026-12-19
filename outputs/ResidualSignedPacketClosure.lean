import ResidualSignedPacket
import ResidualSemanticSupportBinaryQuotient

/-! Newly contracted packets can supply binary equations for the next quotient. -/
namespace CanonicalResidual.SignedPacket.Closure

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport

private theorem map_budget (transform : Row → Row)
    (fits : ∀ r, (transform r).length ≤ r.length ∧
      ((transform r).length = r.length → transform r = r)) (f : CNF Nat) :
    (CNF.vars (f.map transform)).length ≤ f.vars.length ∧
      ((CNF.vars (f.map transform)).length = f.vars.length → f.map transform = f) := by
  induction f with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons r rs ih =>
    have head := fits r
    simp only [List.map_cons,CNF.length_vars,List.sum_cons] at ih ⊢
    refine ⟨by omega,fun equal => ?_⟩
    rw [head.2 (by omega),ih.2 (by omega)]

theorem sweep_bound (f : CNF Nat) : HornPair.RoundBound f (sweep f) := by
  refine ⟨?_,(map_budget _ (shorten_budget f) f).1,by simp [sweep]⟩
  intro v hv
  obtain ⟨s,hs,b,used⟩ := CNF.mem_vars.mp hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact CNF.mem_vars.mpr ⟨r,hr,b,shorten_subset f r used⟩

theorem sweep_strict {f : CNF Nat} (changed : sweep f ≠ f) :
    (sweep f).vars.length < f.vars.length :=
  (map_budget _ (shorten_budget f) f).1.lt_of_ne
    (fun equal => changed ((map_budget _ (shorten_budget f) f).2 equal))

private theorem sweep_width_le {f : CNF Nat} {w : Nat} (width : ∀ r ∈ f,r.length ≤ w) :
    ∀ r ∈ sweep f,r.length ≤ w := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact (shorten_budget f r).1.trans (width r hr)

theorem quotient_bound (f : CNF Nat) : HornPair.RoundBound f (BinaryQuotient.prepare f) := by
  let g := HornPair.clean (HornPair.quotientWith f (BinaryQuotient.edges f))
  have prior := (HornPair.quotientWith_bound f (BinaryQuotient.edges f)).trans
    (HornPair.clean_bound (HornPair.quotientWith f (BinaryQuotient.edges f)))
  refine prior.trans (show HornPair.RoundBound g g.dedup from
    ⟨SignedSaturation.dedup_names g,?_,(List.dedup_sublist g).length_le⟩)
  have occurrences := ((List.dedup_sublist g).flatMap (fun r => r.map Prod.fst)).length_le
  simpa [CNF.vars,List.length_flatMap,List.length_flatten,Function.comp_def] using occurrences

def setup (f : CNF Nat) : CNF Nat := sweep (BinaryQuotient.prepare f)

def advance (f : CNF Nat) : CNF Nat :=
  let es := BinaryQuotient.edges f
  if es.isEmpty then sweep f else BinaryQuotient.contract f es

def rank (f : CNF Nat) : Nat := f.numVars + f.vars.length

def finish (f : CNF Nat) : CNF Nat := advance^[rank f] (setup f)

theorem setup_sat (f : CNF Nat) : (setup f).Satisfiable ↔ f.Satisfiable := by
  unfold setup
  simp only [CNF.Satisfiable,sweep_model]
  exact BinaryQuotient.prepare_sat f

theorem advance_sat (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · simp only [CNF.Satisfiable,sweep_model]
  · exact BinaryQuotient.prepare_sat f

theorem advance_bound (f : CNF Nat) : HornPair.RoundBound f (advance f) := by
  unfold advance
  dsimp only
  split
  · exact sweep_bound f
  · exact quotient_bound f

theorem advance_width {f : CNF Nat} {w : Nat} (width : ∀ r ∈ f,r.length ≤ w) :
    ∀ r ∈ advance f,r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact sweep_width_le width
  · exact BinaryQuotient.prepare_width width

private theorem rank_le {f g : CNF Nat} (h : HornPair.RoundBound f g) : rank g ≤ rank f :=
  Nat.add_le_add (SignedSaturation.vars_bound h.names) h.occurrences

theorem advance_rank {f : CNF Nat} (changed : advance f ≠ f) : rank (advance f) < rank f := by
  by_cases none : BinaryQuotient.edges f = []
  · have state : advance f = sweep f := by simp [advance,none]
    rw [state] at changed ⊢
    exact Nat.add_lt_add_of_le_of_lt (SignedSaturation.vars_bound (sweep_bound f).names) (sweep_strict changed)
  · have state : advance f = BinaryQuotient.prepare f := by simp [advance,BinaryQuotient.prepare,List.isEmpty_iff,none]
    rw [state]
    exact Nat.add_lt_add_of_lt_of_le (BinaryQuotient.prepare_strict none) (quotient_bound f).occurrences

theorem fixed_exact (f : CNF Nat) :
    advance f = f ↔ BinaryQuotient.edges f = [] ∧ sweep f = f := by
  by_cases none : BinaryQuotient.edges f = []
  · simp [advance,none]
  · have state : advance f = BinaryQuotient.prepare f := by simp [advance,BinaryQuotient.prepare,List.isEmpty_iff,none]
    have strict := BinaryQuotient.prepare_strict none
    simp [state,ne_of_apply_ne CNF.numVars strict.ne,none]

theorem finish_fixed (f : CNF Nat) : advance (finish f) = finish f := by
  have bounded (n : Nat) (g : CNF Nat) (cap : rank g ≤ n) :
      advance (advance^[n] g) = advance^[n] g := by
    induction n generalizing g with
    | zero =>
      change advance g = g
      by_contra changed
      have strict := advance_rank changed
      omega
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      by_cases done : advance g = g
      · rw [done,Function.iterate_fixed done,done]
      · exact ih _ (by have strict := advance_rank done; omega)
  exact bounded _ _ (rank_le ((quotient_bound f).trans (sweep_bound _)))

theorem finish_sat (f : CNF Nat) : (finish f).Satisfiable ↔ f.Satisfiable := by
  have passes (n : Nat) : (advance^[n] (setup f)).Satisfiable ↔ (setup f).Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]
  exact (passes _).trans (setup_sat f)

theorem finish_width {f : CNF Nat} {w : Nat} (width : ∀ r ∈ setup f,r.length ≤ w) :
    ∀ r ∈ finish f,r.length ≤ w := by
  have passes (n : Nat) : ∀ r ∈ advance^[n] (setup f),r.length ≤ w := by
    induction n with
    | zero => exact width
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_width ih
  exact passes _

end CanonicalResidual.SignedPacket.Closure
