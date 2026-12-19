import ResidualPhaseProductSeedsDecision
import ResidualAffineCertificate

namespace CanonicalResidual.ProjectionWidth.NarrowAffine

open Cslib.Logic.PL
open Unate (flip clause_failed)
open SharedProduct (removeLiteral)

def resolved (p q : Clause Nat) (l : Literal Nat) : Clause Nat :=
  (removeLiteral p l ++ removeLiteral q (flip l)).dedup

def pairRows (p q : Clause Nat) : CNF Nat :=
  ((p.filter (fun l => q.contains (flip l))).map (resolved p q)).filter
    (fun r => decide (r.length ≤ 3))

def narrow (f : CNF Nat) : CNF Nat := f.flatMap (fun p => f.flatMap (pairRows p))

theorem resolve_sound {p q : Clause Nat} (l : Literal Nat) {a : Nat → Bool}
    (hp : p.eval a = true) (hq : q.eval a = true) : (resolved p q l).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro rejected
  obtain ⟨m,hm,good⟩ := (Clause.eval_eq_true_iff ..).mp hp
  have left : m = l := by
    by_contra other
    have inP : m ∈ removeLiteral p l := List.mem_filter.mpr ⟨hm,by simp [other]⟩
    have inRow : m ∈ resolved p q l := List.mem_dedup.mpr (List.mem_append_left _ inP)
    have never := clause_failed.mp rejected m inRow
    simp [Literal.eval,good] at never
  obtain ⟨m,hm,good'⟩ := (Clause.eval_eq_true_iff ..).mp hq
  have right : m = flip l := by
    by_contra other
    have inQ : m ∈ removeLiteral q (flip l) := List.mem_filter.mpr ⟨hm,by simp [other]⟩
    have inRow : m ∈ resolved p q l := List.mem_dedup.mpr (List.mem_append_right _ inQ)
    have never := clause_failed.mp rejected m inRow
    simp [Literal.eval,good'] at never
  rw [left] at good
  rw [right] at good'
  have yes₀ : l.eval a = true := by simp [Literal.eval,good]
  have yes₁ : (flip l).eval a = true := by simp [Literal.eval,good']
  simp [Unate.eval_flip,yes₀] at yes₁

theorem pairRows_mem {p q r : Clause Nat} :
    r ∈ pairRows p q ↔ r.length ≤ 3 ∧ ∃ l ∈ p, flip l ∈ q ∧ resolved p q l = r := by
  simp only [pairRows,List.mem_filter,List.mem_map,List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,⟨hp,hq⟩,same⟩,small⟩
    exact ⟨small,l,hp,hq,same⟩
  · rintro ⟨small,l,hp,hq,same⟩
    exact ⟨⟨l,⟨hp,hq⟩,same⟩,small⟩

theorem narrow_mem {f : CNF Nat} {r : Clause Nat} :
    r ∈ narrow f ↔ ∃ p ∈ f, ∃ q ∈ f, r ∈ pairRows p q := by
  simp only [narrow,List.mem_flatMap]

theorem narrow_sound {f : CNF Nat} {a : Nat → Bool} (ha : f.eval a = true) :
    (narrow f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨p,hp,q,hq,fromPair⟩ := narrow_mem.mp hr
  obtain ⟨_,l,_,_,rfl⟩ := pairRows_mem.mp fromPair
  exact resolve_sound l ((CNF.eval_eq_true_iff ..).mp ha p hp) ((CNF.eval_eq_true_iff ..).mp ha q hq)

theorem narrow_width {f : CNF Nat} {r : Clause Nat} (h : r ∈ narrow f) : r.length ≤ 3 := by
  obtain ⟨_,_,_,_,hp⟩ := narrow_mem.mp h
  exact (pairRows_mem.mp hp).1

private theorem sum_le_constant {α : Type} (xs : List α) (size : α → Nat) (bound : Nat)
    (limit : ∀ x ∈ xs, size x ≤ bound) : (xs.map size).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have head := limit x List.mem_cons_self
    have tail := ih (fun z hz => limit z (List.mem_cons_of_mem _ hz))
    omega

theorem pair_count (p q : Clause Nat) : (pairRows p q).length ≤ p.length := by
  unfold pairRows
  apply (List.length_filter_le ..).trans
  rw [List.length_map]
  exact List.length_filter_le ..

theorem narrow_count {f : CNF Nat} (shape : ∀ r ∈ f,r.length ≤ 3) :
    (narrow f).length ≤ 3 * f.length^2 := by
  have inner (p : Clause Nat) (hp : p ∈ f) :
      (f.flatMap (pairRows p)).length ≤ f.length * 3 := by
    rw [List.length_flatMap]
    exact sum_le_constant f _ _ (fun q _ => (pair_count p q).trans (shape p hp))
  unfold narrow
  rw [List.length_flatMap]
  exact (sum_le_constant f _ _ inner).trans (le_of_eq (by ring))

def strengthen (f : CNF Nat) : CNF Nat := f ++ narrow f

theorem strengthen_exact (f : CNF Nat) (a : Nat → Bool) :
    (strengthen f).eval a = true ↔ f.eval a = true := by
  rw [strengthen,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun ha => ⟨ha,narrow_sound ha⟩⟩

def reject (f : CNF Nat) : Bool := AffineCertificate.reject (strengthen f)

theorem reject_sound {f : CNF Nat} (h : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  exact AffineCertificate.reject_sound h ⟨a,(strengthen_exact f a).mpr ha⟩

def refute (f : CNF Nat) : Option Bool :=
  if reject f then some true else ProductSeeds.refuteCNF f

theorem partial_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  unfold refute at done
  split at done
  · rename_i yes
    cases Option.some.inj done
    exact ⟨fun _ => reject_sound yes,fun _ => rfl⟩
  · exact ProductSeeds.refuteCNF_exact done

theorem partial_preserves {f : CNF Nat} {b : Bool} (done : ProductSeeds.refuteCNF f = some b) :
    refute f = some b := by
  unfold refute
  split
  · rename_i yes
    have result := (ProductSeeds.refuteCNF_exact done).mpr (reject_sound yes)
    simp [result]
  · exact done

end CanonicalResidual.ProjectionWidth.NarrowAffine

#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.strengthen_exact
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.narrow_count
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.partial_exact
#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.partial_preserves
