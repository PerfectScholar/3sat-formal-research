import ResidualScopeGuardWitnessObligationsBounds
import ResidualPrivateXORProjectionLower

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.PrivateXORProjection (GroupTrue product_clause_lower)
open CanonicalResidual.PairProjection (disjoin disjoin_eval disjoin_length)
open scoped BigOperators

namespace ThreeGroups

def name {n : Nat} (i : Fin 3) (j : Fin n) : Nat := 3 * (j.val + 1) + i.val

def scope : List Nat := [0,1,2]

def groups (n : Nat) (i : Fin 3) : Finset Nat := Finset.univ.image (name (n := n) i)

def links (n : Nat) (i : Fin 3) : CNF Nat := (List.finRange n).map fun j => [(i.val,false),(name i j,true)]

def source (n : Nat) : CNF Nat := [[(0,true),(1,true),(2,true)]] ++ (List.finRange 3).flatMap (links n)

private theorem gate (i : Fin 3) : i.val ∈ scope := by
  have bound := i.isLt
  interval_cases h : i.val <;> simp [scope]

private theorem visible {n : Nat} (i : Fin 3) (j : Fin n) : name i j ∉ scope := by
  have lower : 3 ≤ name i j := by simp [name]; omega
  simp [scope]
  omega

private theorem names_injective {n : Nat} {i k : Fin 3} {j l : Fin n} (eq : name i j = name k l) :
    i = k ∧ j = l := by
  have first := i.isLt
  have second := k.isLt
  unfold name at eq
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem groups_card (n : Nat) (i : Fin 3) : (groups n i).card = n := by
  unfold groups
  rw [Finset.card_image_of_injective _ (fun _ _ eq => (names_injective eq).2)]
  simp

private theorem groups_disjoint (n : Nat) {i j : Fin 3} (ne : i ≠ j) : Disjoint (groups n i) (groups n j) := by
  apply Finset.disjoint_left.mpr
  intro k hi hj
  obtain ⟨a,_,left⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,right⟩ := Finset.mem_image.mp hj
  exact ne (names_injective (left.trans right.symm)).1

private theorem link_used (n : Nat) (i : Fin 3) (j : Fin n) :
    [(i.val,false),(name i j,true)] ∈ source n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩)

theorem source_size (n : Nat) : (source n).length = 3*n+1 := by
  simp [source,links,List.finRange_succ]
  omega

theorem source_width (n : Nat) : ∀ r ∈ source n, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with head | tail
  · obtain rfl := List.mem_singleton.mp head
    decide
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp tail
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    change 2 ≤ 3
    decide

theorem source_covered (n : Nat) : ready (source n,scope) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_append.mp hr with head | tail
  · obtain rfl := List.mem_singleton.mp head
    exact Bool.or_eq_true_iff.mpr (.inl (by simp [keep,backward,context]))
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp tail
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact check_of_link (p := (source n,scope)) (link_used n i j) (gate i) (.inl (visible i j)) (by simp) (by simp)

theorem source_projection (n : Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (∀ v, v ∉ scope → b v = a v) ∧ (source n).eval b = true) ↔
      ∃ i, GroupTrue (groups n i) a := by
  constructor
  · rintro ⟨b,agree,model⟩
    have head : [(0,true),(1,true),(2,true)] ∈ source n := List.mem_append_left _ List.mem_cons_self
    have anyGate : b 0 = true ∨ b 1 = true ∨ b 2 = true := by
      simpa [Clause.eval_cons,Clause.eval_nil,or_assoc] using (CNF.eval_eq_true_iff ..).mp model _ head
    have someGate : ∃ i : Fin 3, b i.val = true := by
      rcases anyGate with h | h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨i,on⟩ := someGate
    refine ⟨i,?_⟩
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    have linked := (CNF.eval_eq_true_iff ..).mp model _ (link_used n i j)
    simpa [Clause.eval_cons,Clause.eval_nil,on,agree _ (visible i j)] using linked
  · rintro ⟨i,all⟩
    let b (v : Nat) := if v ∈ scope then decide (v = i.val) else a v
    refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with one | many
    · obtain rfl := List.mem_singleton.mp one
      have used : (i.val,true) ∈ ([(0,true),(1,true),(2,true)] : Clause Nat) := by
        have h := gate i
        simpa [scope] using h
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(i.val,true),used,by simp [b,gate i]⟩
    · obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp many
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      by_cases same : k = i
      · subst k
        have trueAt := all (name i j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(name i j,true),by simp,by simpa [b,visible i j] using trueAt⟩
      · have off : k.val ≠ i.val := fun h => same (Fin.ext h)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(k.val,false),by simp,by simp [b,gate k,off]⟩

theorem cubic_lower (n : Nat) (g : CNF Nat)
    (exact : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, v ∉ scope → b v = a v) ∧ (source n).eval b = true) : n^3 ≤ g.length := by
  have lower := product_clause_lower (groups n) g (fun _ _ ne => groups_disjoint n ne)
    (fun a => (exact a).trans (source_projection n a))
  simpa [groups_card] using lower

def unitGroup (n : Nat) (i : Fin 3) : CNF Nat := (List.finRange n).map fun j => [(name i j,true)]

def direct (n : Nat) : CNF Nat := disjoin (unitGroup n 0) (disjoin (unitGroup n 1) (unitGroup n 2))

private theorem group_eval (n : Nat) (i : Fin 3) (a : Nat → Bool) :
    (unitGroup n i).eval a = true ↔ GroupTrue (groups n i) a := by
  simp only [unitGroup,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval_eq_true_iff]
  constructor
  · intro h v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact h j (List.mem_finRange j)
  · intro h j _
    exact h _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem direct_projection (n : Nat) (a : Nat → Bool) : (direct n).eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, v ∉ scope → b v = a v) ∧ (source n).eval b = true := by
  rw [source_projection]
  simp only [direct,disjoin_eval,group_eval]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem direct_size (n : Nat) : (direct n).length = n^3 := by
  simp [direct,unitGroup,disjoin_length,pow_succ,Nat.mul_assoc]

theorem materialized_lower (n : Nat) : ∃ g, project (source n,scope) = some g ∧ n^3 ≤ g.length := by
  have width : widthOK (source n) = true := List.all_eq_true.mpr (fun r hr => decide_eq_true (source_width n r hr))
  have sourceReady : (source n).all (check (context (source n,scope))) = true := source_covered n
  have accepted : project (source n,scope) = some (emit (context (source n,scope),source n)) := by
    simp [project,finish,width,sourceReady]
  exact ⟨_,accepted,cubic_lower n _ (project_exact accepted)⟩

end ThreeGroups

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations
