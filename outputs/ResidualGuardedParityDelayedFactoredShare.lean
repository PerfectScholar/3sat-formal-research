import ResidualGuardedParityDelayedFactoredMerge
import Mathlib.Data.List.Perm.Basic

/-! Extract common factors with multiplicity before expanding either remainder. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open Cofactor (Assignment)

def share : Body → Body → Body × Body × Body
  | [], ys => ([],[],ys)
  | f::fs, ys =>
    if f ∈ ys then
      let (common,left,right) := share fs (ys.erase f)
      (f::common,left,right)
    else
      let (common,left,right) := share fs ys
      (common,f::left,right)

theorem share_perm (xs ys : Body) :
    let (common,left,right) := share xs ys
    (common++left).Perm xs ∧ (common++right).Perm ys := by
  induction xs generalizing ys with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons f fs ih =>
    by_cases seen : f ∈ ys
    · rw [share,ite_eq_left seen]
      specialize ih (ys.erase f)
      cases all : share fs (ys.erase f) with
      | mk common rest =>
        obtain ⟨left,right⟩ := rest
        rw [all] at ih
        exact ⟨ih.1.cons f,(ih.2.cons f).trans (List.perm_cons_erase seen).symm⟩
    · rw [share,ite_eq_right seen]
      specialize ih ys
      cases all : share fs ys with
      | mk common rest =>
        obtain ⟨left,right⟩ := rest
        rw [all] at ih
        exact ⟨List.perm_middle.trans (ih.1.cons f),ih.2⟩

theorem share_apart (xs ys : Body) :
    let (_,left,right) := share xs ys
    ∀ f ∈ left, f ∉ right := by
  induction xs generalizing ys with
  | nil => simp [share]
  | cons f fs ih =>
    by_cases seen : f ∈ ys
    · rw [share,ite_eq_left seen]
      specialize ih (ys.erase f)
      cases all : share fs (ys.erase f) with
      | mk common rest =>
        obtain ⟨left,right⟩ := rest
        simpa only [all] using ih
    · rw [share,ite_eq_right seen]
      specialize ih ys
      have perm := (share_perm fs ys)
      cases all : share fs ys with
      | mk common rest =>
        obtain ⟨left,right⟩ := rest
        rw [all] at ih perm
        intro g hg hRight
        rcases List.mem_cons.mp hg with rfl | hLeft
        · exact seen (perm.2.subset (List.mem_append_right _ hRight))
        · exact ih g hLeft hRight

theorem share_front (common xs ys : Body) :
    share (common++xs) (common++ys) =
      let (both,left,right) := share xs ys
      (common++both,left,right) := by
  induction common with
  | nil => simp only [List.nil_append]
  | cons f fs ih =>
    simp only [List.cons_append,share,ite_eq_left (List.mem_cons_self (a := f)),List.erase_cons_head,ih]

theorem share_no_matches (xs ys : Body) (apart : ∀ f ∈ xs, f ∉ ys) :
    share xs ys = ([],xs,ys) := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    rw [share,ite_eq_right (apart f List.mem_cons_self),
      ih (fun g hg => apart g (List.mem_cons_of_mem _ hg))]

private theorem share_suffix (common : Body) (g : Factor) :
    share common (g::common) = (common,[],[g]) := by
  induction common with
  | nil => rfl
  | cons h hs ih =>
    have used : h ∈ g::h::hs := List.mem_cons_of_mem _ List.mem_cons_self
    have erased : (g::h::hs).erase h = g::hs := by
      by_cases same : g = h
      · subst g
        exact List.erase_cons_head _ _
      · simp [same]
    rw [share,ite_eq_left used,erased,ih]

theorem share_last (common : Body) (f g : Factor) (ne : f ≠ g) (missing : f ∉ common) :
    share (f::common) (g::common) = (common,[f],[g]) := by
  have no : f ∉ g::common := fun seen => (List.mem_cons.mp seen).elim ne missing
  rw [share,ite_eq_right no,share_suffix]

theorem holds_perm {xs ys : Body} (same : xs.Perm ys) (a : Assignment) :
    Holds xs a ↔ Holds ys a := by
  unfold Holds
  exact forall_congr' fun f => iff_of_eq (congrArg (· → Local f a) (propext (same.mem_iff)))

theorem valid_perm {xs ys : Body} (same : xs.Perm ys) : Valid xs ↔ Valid ys := by
  unfold Valid
  have symm {f g : Factor} (h : Apart f g) : Apart g f := fun _ hg hf => h hf hg
  exact and_congr (forall_congr' fun f =>
    iff_of_eq (congrArg (· → Scoped f) (propext same.mem_iff))) (same.pairwise_iff symm)

def mergeAll (cap : Nat) (xs ys : Body) : Option Body :=
  let (common,left,right) := share xs ys
  merge cap (common++left) (common++right)

theorem mergeAll_exact {cap : Nat} {xs ys out : Body} (made : mergeAll cap xs ys = some out)
    (a : Assignment) : Holds out a ↔ Holds xs a ∨ Holds ys a := by
  unfold mergeAll at made
  have perm := share_perm xs ys
  cases shape : share xs ys with
  | mk common rest =>
    obtain ⟨left,right⟩ := rest
    rw [shape] at made perm
    exact (merge_exact made a).trans (or_congr (holds_perm perm.1 a) (holds_perm perm.2 a))

theorem mergeAll_valid {cap : Nat} {xs ys out : Body} (made : mergeAll cap xs ys = some out)
    (left : Valid xs) (right : Valid ys) : Valid out := by
  unfold mergeAll at made
  have perm := share_perm xs ys
  cases shape : share xs ys with
  | mk common rest =>
    obtain ⟨ls,rs⟩ := rest
    rw [shape] at made perm
    exact merge_valid made ((valid_perm perm.1).mpr left) ((valid_perm perm.2).mpr right)

theorem mergeAll_fits (cap : Nat) (xs ys : Body)
    (enough : alternativeCount (share xs ys).2.1 + alternativeCount (share xs ys).2.2 ≤ cap) :
    (mergeAll cap xs ys).isSome = true := by
  unfold mergeAll
  have apart := share_apart xs ys
  cases shape : share xs ys with
  | mk common rest =>
    obtain ⟨ls,rs⟩ := rest
    rw [shape] at apart enough
    change (merge cap (common++ls) (common++rs)).isSome = true
    rw [merge_shared]
    cases ls with
    | nil => simp [merge]
    | cons f fs =>
      cases rs with
      | nil => simp [merge]
      | cons g gs =>
        have ne : f ≠ g := fun eq => apart f List.mem_cons_self (eq ▸ List.mem_cons_self)
        simp only [merge,ne,ite_false,ite_eq_left enough,Option.map_some,Option.isSome_some]

theorem mergeAll_last (cap : Nat) (common : Body) (f g : Factor) (ne : f ≠ g)
    (missing : f ∉ common) (fits : f.2.length + g.2.length ≤ cap) :
    mergeAll cap (f::common) (g::common) = some (common++[suffixUnion [f] [g]]) := by
  rw [mergeAll,share_last common f g ne missing]
  change merge cap (common++[f]) (common++[g]) = _
  rw [merge_shared]
  have enough : alternativeCount [f] + alternativeCount [g] ≤ cap := by
    simpa only [alternativeCount,Nat.mul_one] using fits
  simp only [merge,ne,ite_false,ite_eq_left enough,Option.map_some]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.share_perm
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.share_apart
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.mergeAll_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.mergeAll_fits
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.mergeAll_last
