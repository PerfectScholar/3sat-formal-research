import ResidualPhaseChoicePairInput
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import Mathlib.Logic.Equiv.Set

/-! A distinct representative for each list is a padded bipartite perfect matching. -/
namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Complexity

abbrev Choice := ProjectionWidth.ChoicePair.Choice
abbrev Lists := List (List Choice)

def Matchable (rows : Lists) : Prop :=
  ∃ select : Fin rows.length → Choice, Function.Injective select ∧ ∀ i, select i ∈ rows[i.val]

def palette (rows : Lists) : List Choice := rows.flatten.dedup

def dimension (p : Lists × List Choice) : Nat := p.1.length + p.2.length

def cell (p : Lists × List Choice) (i j : Nat) : Bool :=
  if i < p.1.length then decide (j < p.2.length) && (p.1.getD i []).contains (p.2.getD j (0,0,false))
  else true

def word (p : Lists × List Choice) : List Bool :=
  let n := dimension p
  (List.range (n*n)).map fun k => cell p (k/n) (k%n)

theorem word_length (p : Lists × List Choice) : (word p).length = dimension p * dimension p := by
  simp [word]

theorem word_cell (p : Lists × List Choice) (i j : Fin (dimension p)) :
    BipartitePerfectMatching.graph (word p) (dimension p) (i,j) = cell p i.val j.val := by
  let n := dimension p
  have positive : 0 < n := Nat.zero_lt_of_lt i.isLt
  have index : j.val+n*i.val < n*n := (finProdFinEquiv (i,j)).isLt
  have bound : j.val+n*i.val < (word p).length := by rwa [word_length]
  rw [BipartitePerfectMatching.graph,BipartitePerfectMatching.adj,List.getD_eq_getElem _ _ bound]
  simp only [word,List.getElem_map,List.getElem_range]
  change cell p ((j.val+n*i.val)/n) ((j.val+n*i.val)%n) = cell p i.val j.val
  rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

private theorem extend_perm {n m : Nat} (le : m ≤ n) (f : Fin m ↪ Fin n) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin m, p (Fin.castLE le i) = f i := by
  classical
  let source : {i : Fin n // i.val < m} ≃ Fin m :=
    ⟨fun i => ⟨i.1.val,i.2⟩,fun i => ⟨Fin.castLE le i,i.2⟩,fun _ => rfl,fun _ => rfl⟩
  let e : {i : Fin n // i.val < m} ≃ {j : Fin n // j ∈ Set.range f} :=
    source.trans (Equiv.ofInjective f f.injective)
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ i.isLt]
  rfl

theorem capacity {rows : Lists} (matchable : Matchable rows) : rows.length ≤ (palette rows).length := by
  obtain ⟨pick,injective,used⟩ := matchable
  let ids : Finset (Fin rows.length) := Finset.univ
  have inside : ids.image pick ⊆ (palette rows).toFinset := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_flatten.mpr ⟨rows[i.val],List.getElem_mem i.isLt,used i⟩))
  have count := Finset.card_le_card inside
  have unique : (palette rows).Nodup := List.nodup_dedup _
  rw [Finset.card_image_of_injective _ injective,List.toFinset_card_of_nodup unique] at count
  simpa [ids] using count

def decideMatch (rows : Lists) : Bool :=
  let colors := palette rows
  if colors.length < rows.length then false else BipartitePerfectMatching.decider (word (rows,colors))

private theorem matrix_exact (rows : Lists) :
    BipartitePerfectMatching.decider (word (rows,palette rows)) = true ↔ Matchable rows := by
  classical
  let cols := palette rows
  let p := (rows,cols)
  have left : rows.length ≤ dimension p := Nat.le_add_right ..
  have right : cols.length ≤ dimension p := Nat.le_add_left ..
  have unique : cols.Nodup := List.nodup_dedup _
  have real (i : Fin rows.length) (j : Fin (dimension p)) :
      cell p i.val j.val = true ↔ ∃ hj : j.val < cols.length, cols[j.val] ∈ rows[i.val] := by
    unfold cell
    dsimp only [p]
    rw [ite_eq_left i.isLt,List.getD_eq_getElem _ _ i.isLt]
    by_cases available : j.val < cols.length
    · simp [available]
    · simp [available]
  change BipartitePerfectMatching.decider (word p) = true ↔ _
  rw [BipartitePerfectMatching.decider_eq_true_iff,
    BipartitePerfectMatching.mem_iff_of_length_eq (word_length p)]
  constructor
  · rintro ⟨perm,edges⟩
    let chosen (i : Fin rows.length) : Fin (dimension p) := perm (Fin.castLE left i)
    have live (i : Fin rows.length) : ∃ hj : (chosen i).val < cols.length, cols[(chosen i).val] ∈ rows[i.val] := by
      apply (real i (chosen i)).mp
      have seen := edges (Fin.castLE left i)
      rwa [word_cell] at seen
    let color (i : Fin rows.length) : Choice := cols[(chosen i).val]'(Classical.choose (live i))
    refine ⟨color,?_,fun i => Classical.choose_spec (live i)⟩
    intro i j same
    have eq : (chosen i).val = (chosen j).val :=
      unique.getElem_inj_iff.mp same
    exact Fin.ext (congrArg (fun a : Fin (dimension p) => a.val) (perm.injective (Fin.ext eq)))
  · rintro ⟨pick,injective,used⟩
    have appears (i : Fin rows.length) : pick i ∈ cols := List.mem_dedup.mpr
      (List.mem_flatten.mpr ⟨rows[i.val],List.getElem_mem i.isLt,used i⟩)
    have lookup (i : Fin rows.length) : ∃ j : Fin cols.length, cols[j.val] = pick i := by
      obtain ⟨j,hj,value⟩ := List.mem_iff_getElem.mp (appears i)
      exact ⟨⟨j,hj⟩,value⟩
    let index (i : Fin rows.length) := Classical.choose (lookup i)
    have value (i : Fin rows.length) : cols[(index i).val] = pick i := Classical.choose_spec (lookup i)
    let embedding : Fin rows.length ↪ Fin (dimension p) := ⟨fun i => Fin.castLE right (index i),by
      intro i j eq
      apply injective
      have same : index i = index j := Fin.ext (congrArg (fun a : Fin (dimension p) => a.val) eq)
      exact (value i).symm.trans ((congrArg (fun v : Fin cols.length => cols[v.val]) same).trans (value j))⟩
    obtain ⟨perm,agrees⟩ := extend_perm left embedding
    refine ⟨perm,fun i => ?_⟩
    rw [word_cell]
    by_cases row : i.val < rows.length
    · let actual : Fin rows.length := ⟨i.val,row⟩
      have ideq : Fin.castLE left actual = i := Fin.ext rfl
      have mate := agrees actual
      rw [ideq] at mate
      rw [mate]
      apply (real actual (embedding actual)).mpr
      exact ⟨(index actual).isLt,(value actual).symm ▸ used actual⟩
    · simp [cell,p,row]

theorem decideMatch_exact (rows : Lists) : decideMatch rows = true ↔ Matchable rows := by
  unfold decideMatch
  dsimp only
  split
  · rename_i insufficient
    have no : ¬ Matchable rows := fun h => Nat.not_lt_of_ge (capacity h) insufficient
    simp [no]
  · exact matrix_exact rows

end CanonicalResidual.SemanticSupport.ChoiceMatching
