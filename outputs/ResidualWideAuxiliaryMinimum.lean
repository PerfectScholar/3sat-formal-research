import ResidualPairProjectionFive
import ResidualTripleBoundaryRead

/-! The six-literal boundary relation needs at least three existential variables in any 3-CNF encoding. -/
namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL
open ComplementaryTriple.Boundary (wide wideClause wide_exact width_six_required wideRaw)

def ExtendsBy (f : CNF Nat) (aux : Finset Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v ∉ aux, b v = a v) ∧ f.eval b = true

def Represents (f : CNF Nat) (aux : Finset Nat) (target : Clause Nat) : Prop :=
  ∀ a, ExtendsBy f aux a ↔ Clause.eval a target = true

private def boundary : Finset Nat := (wideClause.map Prod.fst).toFinset

private theorem essential {f : CNF Nat} {aux : Finset Nat} (exact : Represents f aux wideClause) :
    ∀ v ∈ aux, v ∉ boundary := by
  intro v internal outside
  obtain ⟨l,used,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp outside)
  have positive : l.2 = true := (show ∀ l ∈ wideClause, l.2 = true from by decide) l used
  have one : Clause.eval (fun n => n == v) wideClause = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [eq,positive]⟩
  obtain ⟨b,agrees,model⟩ := (exact (fun n => n == v)).mpr one
  have atZero : ExtendsBy f aux (fun _ => false) := by
    refine ⟨b,fun n hn => ?_,model⟩
    have different : n ≠ v := fun h => hn (h.symm ▸ internal)
    have off : (n == v) = false := Bool.eq_false_iff.mpr (fun h => different (beq_iff_eq.mp h))
    exact (agrees n hn).trans off
  have impossible := (exact (fun _ => false)).mp atZero
  exact (show ¬ Clause.eval (fun _ => false) wideClause = true from by decide) impossible

private theorem two_support {aux : Finset Nat} (cap : aux.card ≤ 2) (outside : ∀ v ∈ aux, v ∉ boundary) :
    ∃ u v, u ≠ v ∧ u ∉ boundary ∧ v ∉ boundary ∧ ∀ n ∈ aux, n = u ∨ n = v := by
  have fresh (u : Nat) : ∃ v, u ≠ v ∧ v ∉ boundary := by
    obtain ⟨v,unused⟩ := Infinite.exists_notMem_finset (insert u boundary)
    exact ⟨v,fun h => unused (by simp [h]),fun h => unused (Finset.mem_insert_of_mem h)⟩
  by_cases nonempty : aux.Nonempty
  · obtain ⟨u,used⟩ := nonempty
    have one : (aux.erase u).card ≤ 1 := by rw [Finset.card_erase_of_mem used]; omega
    by_cases rest : (aux.erase u).Nonempty
    · obtain ⟨v,remaining⟩ := rest
      obtain ⟨different,seen⟩ := Finset.mem_erase.mp remaining
      refine ⟨u,v,different.symm,outside u used,outside v seen,?_⟩
      intro n inA
      by_cases eq : n = u
      · exact Or.inl eq
      · exact Or.inr (Finset.card_le_one_iff.mp one (Finset.mem_erase.mpr ⟨eq,inA⟩) remaining)
    · obtain ⟨v,different,unused⟩ := fresh u
      refine ⟨u,v,different,outside u used,unused,?_⟩
      intro n inA
      apply Or.inl
      by_contra neq
      exact rest ⟨n,Finset.mem_erase.mpr ⟨neq,inA⟩⟩
  · obtain ⟨u,unused⟩ := Infinite.exists_notMem_finset boundary
    obtain ⟨v,different,absent⟩ := fresh u
    exact ⟨u,v,different,unused,absent,fun n used => (nonempty ⟨n,used⟩).elim⟩

private theorem wide_unchanged {a b : Nat → Bool} {u v : Nat} (left : u ∉ boundary) (right : v ∉ boundary)
    (same : ∀ w, w ≠ u → w ≠ v → b w = a w) :
    Clause.eval b wideClause = true ↔ Clause.eval a wideClause = true := by
  have agrees (l : Literal Nat) (used : l ∈ wideClause) : b l.1 = a l.1 := by
    have mem : l.1 ∈ boundary := List.mem_toFinset.mpr (List.mem_map_of_mem used)
    exact same _ (fun h => left (h ▸ mem)) (fun h => right (h ▸ mem))
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact exists_congr (fun l => and_congr_right (fun used => by rw [agrees l used]))

private theorem encoded_width {f : CNF Nat} (limit : ∀ r ∈ f, r.length ≤ 5) : ∀ r ∈ encode f, r.card ≤ 5 := by
  intro r used
  obtain ⟨c,inF,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp used).1
  exact (List.toFinset_card_le c).trans (limit c (List.mem_toFinset.mp inF))

theorem at_least_three_auxiliaries {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux wideClause) : 3 ≤ aux.card := by
  by_contra small
  obtain ⟨u,v,apart,freeU,freeV,support⟩ := two_support (by omega) (essential exact)
  let p : PairProjection.Input := (f,(u,v))
  let g := PairProjection.TwoCover.projectFive p
  have representation (a : Nat → Bool) : g.eval a = true ↔ Clause.eval a wideClause = true := by
    rw [PairProjection.TwoCover.projectFive_exact p apart width]
    constructor
    · rintro ⟨b,agrees,model⟩
      have atModel : Clause.eval b wideClause = true := (exact b).mp ⟨b,fun _ _ => rfl,model⟩
      exact (wide_unchanged freeU freeV agrees).mp atModel
    · intro yes
      obtain ⟨b,agrees,model⟩ := (exact a).mpr yes
      refine ⟨b,?_ ,model⟩
      intro w lu rv
      exact agrees w (fun used => (support w used).elim lu rv)
  have answer (a : Nat → Bool) : Holds a (encode g) ↔ ComplementaryTriple.Boundary.Extends wide a :=
    (holds_encode g a).trans ((representation a).trans (wide_exact a).symm)
  obtain ⟨r,used,low⟩ := width_six_required (encode g) answer
  have high := encoded_width (PairProjection.TwoCover.projectFive_width p width) r used
  omega

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.at_least_three_auxiliaries
