import AffineConditionalSyndromeMixedMatching
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb

open Cslib Cslib.BitString Cslib.Algorithms.Lean.MaxFlow
open Cslib.Complexity

set_option maxHeartbeats 1650000

section Cover

variable {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]

def Covers (G : L × R → Bool) (demand : Finset L) : Prop :=
  ∃ M, IsMatching G M ∧ demand ⊆ matchedLeft M

def Forced (G : L × R → Bool) (u : L) : Prop :=
  ∀ M, IsMaxMatching G M → u ∈ matchedLeft M

theorem max_extends {G : L × R → Bool} {M : Finset (L × R)} (valid : IsMatching G M) :
    ∃ B, IsMaxMatching G B ∧ matchedLeft M ⊆ matchedLeft B := by
  classical
  suffices extend : ∀ d (M : Finset (L × R)), Fintype.card L-M.card = d → IsMatching G M →
      ∃ B, IsMaxMatching G B ∧ matchedLeft M ⊆ matchedLeft B from extend _ M rfl valid
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M deficit ok
    by_cases already : IsMaxMatching G M
    · exact ⟨M,already,Finset.Subset.refl _⟩
    have existsPath : ∃ p, IsAugmentingPath G M p := by
      by_contra! no
      exact already ((isMaxMatching_iff_forall_not_isAugmentingPath).mpr ⟨ok,no⟩)
    obtain ⟨p,good⟩ := existsPath
    let M' := augment M p.toFinset
    have match' : IsMatching G M' := good.isMatching_augment ok
    have grew : M.card < M'.card := good.card_augment ok
    have strict : Fintype.card L-M'.card < d := by
      have max := match'.card_le_card_left
      omega
    obtain ⟨B,largest,inB⟩ := ih _ strict M' rfl match'
    refine ⟨B,largest,?_⟩
    have kept : matchedLeft M ⊆ matchedLeft M' := by
      change matchedLeft M ⊆ matchedLeft (augment M p.toFinset)
      rw [matchedLeft_augment]
      exact Finset.subset_union_right
    exact kept.trans inB

theorem covers_congr {G : L × R → Bool} {a b : Finset L}
    (same : ∀ u, (u ∈ a ↔ u ∈ b) ∨ Forced G u) :
    Covers G a ↔ Covers G b := by
  have transport (s t : Finset L) (transfer : ∀ u ∈ t, u ∈ s ∨ Forced G u) :
      Covers G s → Covers G t := by
    rintro ⟨M,used,covered⟩
    obtain ⟨best,maximum,kept⟩ := max_extends used
    refine ⟨best,maximum.1,?_⟩
    intro u hu
    exact (transfer u hu).elim (fun seen => kept (covered seen)) (fun force => force best maximum)
  exact ⟨transport a b (fun u h => (same u).imp (fun eq => eq.mpr h) id),
    transport b a (fun u h => (same u).imp (fun eq => eq.mp h) id)⟩

def eraseLeft (G : L × R → Bool) (u : L) (e : L × R) : Bool :=
  decide (e.1 ≠ u) && G e

omit [DecidableEq R] [Fintype L] [Fintype R] in
theorem erase_matching {G : L × R → Bool} {u : L} {M : Finset (L × R)} :
    IsMatching (eraseLeft G u) M ↔ IsMatching G M ∧ u ∉ matchedLeft M := by
  constructor
  · rintro ⟨edges,l,r⟩
    refine ⟨⟨fun e he => ?_,l,r⟩,?_⟩
    · exact (Bool.and_eq_true_iff.mp (edges e he)).2
    · rintro present
      obtain ⟨v,hv⟩ := mem_matchedLeft.mp present
      have h := (Bool.and_eq_true_iff.mp (edges (u,v) hv)).1
      exact (of_decide_eq_true h) rfl
  · rintro ⟨⟨edges,l,r⟩,absent⟩
    refine ⟨fun e he => ?_,l,r⟩
    have off : e.1 ≠ u := by
      intro eq
      have same : (e.1,e.2) = (u,e.2) := Prod.ext eq rfl
      exact absent (mem_matchedLeft.mpr ⟨e.2,same ▸ (show (e.1,e.2) ∈ M from he)⟩)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true off,edges e he⟩

theorem forced_iff_gap {G : L × R → Bool} {u : L} {all erased : Finset (L × R)}
    (big : IsMaxMatching G all) (small : IsMaxMatching (eraseLeft G u) erased) :
    erased.card < all.card ↔ Forced G u := by
  constructor
  · intro gap M maxM
    by_contra missed
    have rivals : M.card ≤ erased.card := small.2 _ (erase_matching.mpr ⟨maxM.1,missed⟩)
    have board : all.card ≤ M.card := maxM.2 _ big.1
    omega
  · intro force
    have ok := (erase_matching.mp small.1).1
    have limit := big.2 _ ok
    by_contra! equal
    have still : IsMaxMatching G erased := ⟨ok,fun N valid => (big.2 N valid).trans equal⟩
    exact (erase_matching.mp small.1).2 (force erased still)

end Cover

abbrev Board := Nat × Blocks

def side (p : Board) : Nat := p.1 + p.2.length

def cell (p : Board) (removed : List Nat) (i j : Nat) : Bool :=
  decide (i < p.1) && decide (j < p.2.length) && !removed.contains i &&
    (p.2.getD j []).any (fun w => w.getD i false)

def matrix (p : Board) (removed : List Nat) : Bits :=
  let n := side p
  (List.range (n*n)).map fun k => cell p removed (k/n) (k%n)

def graph (p : Board) (removed : List Nat) (e : Fin (side p) × Fin (side p)) : Bool :=
  cell p removed e.1.val e.2.val

theorem matrix_graph (p : Board) (removed : List Nat) (i j : Fin (side p)) :
    BipartitePerfectMatching.graph (matrix p removed) (side p) (i,j) = graph p removed (i,j) := by
  let n := side p
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have atPos : j.val+n*i.val < (matrix p removed).length := by
    have h : j.val+n*i.val < n*n := (finProdFinEquiv (i,j)).isLt
    simpa only [matrix,List.length_map,List.length_range] using h
  rw [BipartitePerfectMatching.graph,BipartitePerfectMatching.adj,List.getD_eq_getElem _ _ atPos]
  simp only [matrix,List.getElem_map,List.getElem_range,graph]
  change cell p removed ((j.val+n*i.val)/n) ((j.val+n*i.val)%n) = cell p removed i.val j.val
  rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem graph_erase (p : Board) (i : Fin (side p)) :
    graph p [i.val] = eraseLeft (graph p []) i := by
  funext e
  simp only [graph,cell,eraseLeft,List.contains_nil,Bool.not_false,Bool.and_true]
  by_cases h : e.1 = i
  · simp [h]
  · have off : e.1.val ≠ i.val := fun same => h (Fin.ext same)
    simp [h,off]

def maximum (p : Board) (removed : List Nat) : List (Nat × Nat) :=
  BipartitePerfectMatching.maximumMatching (matrix p removed) (side p)

def rank (p : Board) (removed : List Nat) : Nat :=
  ((maximum p removed).map Prod.fst).dedup.length

theorem maximum_correct (p : Board) (removed : List Nat) :
    IsMaxMatching (graph p removed) (BipartitePerfectMatching.edgeSet (side p) (maximum p removed)) := by
  have same : BipartitePerfectMatching.graph (matrix p removed) (side p) = graph p removed :=
    funext (fun ⟨i,j⟩ => matrix_graph p removed i j)
  exact same ▸ BipartitePerfectMatching.isMaxMatching_maximumMatching (matrix p removed) (side p)

theorem rank_correct (p : Board) (removed : List Nat) :
    rank p removed = (BipartitePerfectMatching.edgeSet (side p) (maximum p removed)).card := by
  let n := side p
  let selected := maximum p removed
  let real := BipartitePerfectMatching.edgeSet n selected
  have image : (matchedLeft real).map Fin.valEmbedding = (selected.map Prod.fst).toFinset := by
    ext u
    simp only [Finset.mem_map,mem_matchedLeft,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,⟨j,used⟩,rfl⟩
      exact ⟨(i.val,j.val),BipartitePerfectMatching.mem_edgeSet.mp used,rfl⟩
    · rintro ⟨⟨i,j⟩,used,rfl⟩
      obtain ⟨hi,hj⟩ := BipartitePerfectMatching.lt_of_mem_maximumMatching used
      exact ⟨⟨i,hi⟩,⟨⟨j,hj⟩,BipartitePerfectMatching.mem_edgeSet.mpr used⟩,rfl⟩
  change (selected.map Prod.fst).dedup.length = real.card
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [List.toFinset_dedup,← image,Finset.card_map]
  exact card_matchedLeft (maximum_correct p removed).1

def absorbed (p : Board) : List Nat :=
  let full := rank p []
  (List.range p.1).filter fun i => decide (rank p [i] < full)

theorem mem_absorbed {p : Board} (i : Fin (side p)) (valid : i.val < p.1) :
    i.val ∈ absorbed p ↔ Forced (graph p []) i := by
  simp only [absorbed,List.mem_filter,List.mem_range,valid,true_and,decide_eq_true_eq]
  rw [rank_correct p [i.val],rank_correct p []]
  apply forced_iff_gap (maximum_correct p [])
  rw [← graph_erase]
  exact maximum_correct p [i.val]

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb
