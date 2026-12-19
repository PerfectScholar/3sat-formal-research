import ResidualFanoRectanglePairForestRank
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2850000
set_option maxRecDepth 7800

theorem forest_of_subset {small large : List Edge} (nd : small.Nodup)
    (subset : small ⊆ large) (forest : Forest large) : Forest small := by
  apply freeLabels_forest nd
  intro labels
  obtain ⟨a,good⟩ := forest_realizes forest labels
  exact ⟨a,fun e he => good e (subset he)⟩

private theorem forest_length_le_basis {candidate full tree : List Edge}
    (forest : Forest candidate) (subset : candidate ⊆ full)
    (basis : Spanning full tree) : candidate.length ≤ tree.length := by
  let restrict : RealizableProfiles full → RealizableProfiles candidate := fun p =>
    ⟨fun e => p.1 ⟨e.1,List.mem_toFinset.mpr (subset (List.mem_toFinset.mp e.2))⟩,by
      obtain ⟨a,encoded⟩ := p.2
      exact ⟨a,fun e => encoded ⟨e.1,List.mem_toFinset.mpr (subset (List.mem_toFinset.mp e.2))⟩⟩⟩
  have onto : Function.Surjective restrict := by
    rintro ⟨values,⟨a,values_eq⟩⟩
    refine ⟨⟨fun e => edgeBit a e.1,⟨a,fun _ => rfl⟩⟩,?_⟩
    exact Subtype.ext (funext values_eq)
  have self : Spanning candidate candidate :=
    ⟨List.Sublist.refl _,forest,fun e used => Relation.EqvGen.rel e.1 e.2 used⟩
  let : Finite (RealizableProfiles full) := Finite.of_equiv _ (profileEquiv basis).symm
  have sizes := Nat.card_le_card_of_surjective restrict onto
  rw [profile_count self,profile_count basis] at sizes
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp sizes

private def above (w : Edge → Nat) (k : Nat) (e : Edge) : Bool := decide (k ≤ w e)

private theorem greedy_above (w : Edge → Nat) (k : Nat) {es : List Edge}
    (ordered : es.Pairwise (fun e d => w e ≤ w d)) (nd : es.Nodup) :
    (greedyTree es).filter (above w k) = greedyTree (es.filter (above w k)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨larger,order⟩ := List.pairwise_cons.mp ordered
    have tailDistinct := (List.nodup_cons.mp nd).2
    by_cases high : k ≤ w e
    · have allHigh : ∀ d ∈ e :: es, above w k d = true := by
        intro d hd
        apply decide_eq_true
        rcases List.mem_cons.mp hd with rfl | used
        · exact high
        · exact high.trans (larger d used)
      rw [List.filter_eq_self.mpr allHigh]
      exact List.filter_eq_self.mpr (fun d hd => allHigh d ((greedyTree_spans nd).subset.subset hd))
    · have skip : above w k e = false := decide_eq_false high
      rw [List.filter_cons_of_neg (by simp [skip])]
      change (keepEdge (greedyTree es) e).filter (above w k) = _
      unfold keepEdge
      split <;> simpa [skip] using ih order tailDistinct

private theorem threshold_le (w : Edge → Nat) {es candidate : List Edge}
    (ordered : es.Pairwise (fun e d => w e ≤ w d)) (nd : es.Nodup)
    (other : Forest candidate) (subset : candidate ⊆ es) (k : Nat) :
    (candidate.filter (above w k)).length ≤ ((greedyTree es).filter (above w k)).length := by
  rw [greedy_above w k ordered nd]
  apply forest_length_le_basis _ _ (greedyTree_spans (nd.filter _))
  · exact forest_of_subset ((forest_nodup other).filter _) (fun _ h => (List.mem_filter.mp h).1) other
  · intro e used
    obtain ⟨candidateHas,high⟩ := List.mem_filter.mp used
    exact List.mem_filter.mpr ⟨subset candidateHas,high⟩

private def truncated (w : Edge → Nat) (k : Nat) (es : List Edge) : Nat :=
  (es.map fun e => min k (w e)).sum

private theorem truncated_succ (w : Edge → Nat) (k : Nat) (es : List Edge) :
    truncated w (k+1) es = truncated w k es + (es.filter (above w (k+1))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have step : min (k+1) (w e) = min k (w e) + if k+1 ≤ w e then 1 else 0 := by
      split <;> omega
    by_cases high : k+1 ≤ w e <;> simp [truncated,above,high] at step ih ⊢ <;> omega

private theorem truncated_mono (w : Edge → Nat) (left right : List Edge)
    (dominates : ∀ k, (left.filter (above w k)).length ≤ (right.filter (above w k)).length)
    (k : Nat) : truncated w k left ≤ truncated w k right := by
  induction k with
  | zero => simp [truncated]
  | succ k ih =>
    rw [truncated_succ, truncated_succ]
    exact Nat.add_le_add ih (dominates (k+1))

theorem build_max_weight (f : CNF Nat) {candidate : List Edge}
    (other : Forest candidate) (included : candidate ⊆ deck f) :
    (candidate.map (deck f).count).sum ≤ ((build f).map (deck f).count).sum := by
  let bank := deck f
  have threshold := threshold_le bank.count (ranked_order bank) (ranked_nodup bank)
    other (fun _ used => ranked_mem.mpr (included used))
  have top := truncated_mono bank.count candidate (build f) threshold bank.length
  simpa [truncated,List.count_le_length] using top

theorem forest_score (f : CNF Nat) {tree : List Edge} (nd : tree.Nodup)
    (inside : tree ⊆ deck f) :
    (tree.map (deck f).count).sum = (f.map fun c => (triangle c).countP tree.contains).sum := by
  let bank := deck f
  have elems : (bank.dedup.filter tree.contains).Perm tree := by
    apply List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) nd |>.mpr
    intro e
    simp only [List.mem_filter,List.mem_dedup,List.contains_iff_mem]
    exact ⟨And.right,fun used => ⟨inside used,used⟩⟩
  have weight := (elems.map bank.count).sum_eq
  change (tree.map bank.count).sum = _
  rw [← weight,List.sum_map_count_dedup_filter_eq_countP]
  exact List.countP_flatMap


private theorem support_pair (x y z : Literal Nat) (e : Edge) :
    e ∈ supportEdges [[observe x y,observe x z]] ↔ e = edge x.1 y.1 ∨ e = edge x.1 z.1 := by
  simp [supportEdges,activeRows,constantTrue,observe,edgeOf,edge]

private theorem available_pair (tree : List Edge) (x y z : Literal Nat) :
    available tree [observe x y,observe x z] = true ↔ edge x.1 y.1 ∈ tree ∧ edge x.1 z.1 ∈ tree := by
  simp only [available,List.all_eq_true,List.contains_iff_mem,support_pair]
  exact ⟨fun h => ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩,fun h _ seen => seen.elim
    (fun same => same ▸ h.1) (fun same => same ▸ h.2)⟩

theorem choose_iff_two (tree : List Edge) (c : Clause Nat) :
    (choose tree c).isSome = true ↔ 2 ≤ (triangle c).countP tree.contains := by
  let x := c.getD 0 (0,false)
  let y := c.getD 1 (0,false)
  let z := c.getD 2 (0,false)
  change (([[observe x y,observe x z],[observe y x,observe y z],[observe z x,observe z y]] :
      List Row).find? (available tree)).isSome = true ↔
    2 ≤ [edge x.1 y.1,edge x.1 z.1,edge y.1 z.1].countP tree.contains
  simp only [List.isSome_find?,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true_iff,available_pair,
    edge_symm y.1 x.1,edge_symm z.1 x.1,edge_symm z.1 y.1]
  by_cases p : edge x.1 y.1 ∈ tree <;> by_cases q : edge x.1 z.1 ∈ tree <;>
    by_cases r : edge y.1 z.1 ∈ tree <;> simp [p,q,r]

theorem covers_iff_two (tree : List Edge) (f : CNF Nat) :
    covers tree f = true ↔ ∀ c ∈ f, 2 ≤ (triangle c).countP tree.contains := by
  simp only [covers,List.all_eq_true,choose_iff_two]

private theorem edge_sum (x y : Nat) : (edge x y).1 + (edge x y).2 = x + y + 2 := by
  change min x y + 1 + (max x y + 1) = x + y + 2
  omega

private theorem edge_cancel {x y z : Nat} (same : edge x z = edge x y) : z = y := by
  have sums := congrArg (fun e : Edge => e.1 + e.2) same
  change (edge x z).1 + (edge x z).2 = (edge x y).1 + (edge x y).2 at sums
  rw [edge_sum,edge_sum] at sums
  omega

private theorem not_all_triangle {tree : List Edge} (forest : Forest tree) (x y z : Nat)
    (xy : edge x y ∈ tree) (xz : edge x z ∈ tree) (yz : edge y z ∈ tree) : False := by
  by_cases same : edge x z = edge x y
  · have equalVerts := edge_cancel same
    subst z
    have ⟨a,got⟩ := forest_realizes forest (fun _ => true)
    simpa [edge,edgeBit] using got _ yz
  · by_cases other : edge y z = edge x y
    · have equalVerts : z = x := by
        rw [edge_symm x y] at other
        exact edge_cancel other
      subst z
      have ⟨a,got⟩ := forest_realizes forest (fun _ => true)
      simpa [edge,edgeBit] using got _ xz
    · have ⟨a,got⟩ := forest_realizes forest (unitLabel (edge x y))
      have p : edgeBit a (edge x y) = true := by simpa [unitLabel] using got _ xy
      have q : edgeBit a (edge x z) = false := by simpa [unitLabel,same] using got _ xz
      have r : edgeBit a (edge y z) = false := by simpa [unitLabel,other] using got _ yz
      have canon (u v : Nat) : edgeBit a (edge u v) = (a (u+1) ^^ a (v+1)) := by
        rcases le_total u v with order | order
        · simp [edge,edgeBit,min_eq_left order,max_eq_right order]
        · simp [edge,edgeBit,min_eq_right order,max_eq_left order,Bool.xor_comm]
      rw [canon] at p q r
      cases a (x+1) <;> cases a (y+1) <;> cases a (z+1) <;> simp_all

theorem forest_row_cap {tree : List Edge} (forest : Forest tree) (c : Clause Nat) :
    (triangle c).countP tree.contains ≤ 2 := by
  let x := (c.getD 0 (0,false)).1
  let y := (c.getD 1 (0,false)).1
  let z := (c.getD 2 (0,false)).1
  change [edge x y,edge x z,edge y z].countP tree.contains ≤ 2
  by_cases p : edge x y ∈ tree <;> by_cases q : edge x z ∈ tree <;>
    by_cases r : edge y z ∈ tree
  · exact (not_all_triangle forest x y z p q r).elim
  all_goals simp [p,q,r]

private theorem score_cap {tree : List Edge} (forest : Forest tree) (f : CNF Nat) :
    (f.map fun c => (triangle c).countP tree.contains).sum ≤ 2 * f.length := by
  induction f with
  | nil => simp
  | cons c cs ih =>
    have head := forest_row_cap forest c
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem covers_iff_score {tree : List Edge} (forest : Forest tree) (f : CNF Nat) :
    covers tree f = true ↔ (f.map fun c => (triangle c).countP tree.contains).sum = 2 * f.length := by
  rw [covers_iff_two]
  induction f with
  | nil => simp
  | cons c cs ih =>
    have head := forest_row_cap forest c
    have tail := score_cap forest cs
    rw [List.forall_mem_cons,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem build_covers_iff (f : CNF Nat) :
    covers (build f) f = true ↔ ∃ tree, Forest tree ∧ covers tree f = true := by
  constructor
  · intro coversBuild
    exact ⟨build f,build_forest f,coversBuild⟩
  · rintro ⟨proposal,acyclic,coversAll⟩
    let keep := proposal.filter (deck f).contains
    have included : keep ⊆ deck f := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
    have keptForest : Forest keep :=
      forest_of_subset ((forest_nodup acyclic).filter _) (fun _ h => (List.mem_filter.mp h).1) acyclic
    have preserved : covers keep f = true := by
      rw [covers_iff_two] at coversAll ⊢
      intro c hc
      have bits (e : Edge) (used : e ∈ triangle c) : keep.contains e = proposal.contains e := by
        have inDeck : e ∈ deck f := List.mem_flatMap.mpr ⟨c,hc,used⟩
        apply Bool.eq_iff_iff.mpr
        simp [keep,inDeck]
      rw [List.countP_congr (q := proposal.contains) (fun e used => by rw [bits e used])]
      exact coversAll c hc
    have chosenIncluded : build f ⊆ deck f := fun _ seen =>
      ranked_mem.mp ((greedyTree_spans (ranked_nodup (deck f))).subset.subset seen)
    have maxWeight := build_max_weight f keptForest included
    rw [forest_score f (forest_nodup keptForest) included,
      forest_score f (forest_nodup (build_forest f)) chosenIncluded] at maxWeight
    have fulfilled := (covers_iff_score keptForest f).mp preserved
    rw [covers_iff_score (build_forest f)]
    rw [fulfilled] at maxWeight
    exact (score_cap (build_forest f) f).antisymm maxWeight

theorem solve_decides_of_cover {f : CNF Nat} (proper : f.IsExactThreeDistinct)
    (certificate : ∃ tree, Forest tree ∧ covers tree f = true) : (solve f).isSome = true :=
  solveWith_covered proper (build_forest f) ((build_covers_iff f).mpr certificate)

theorem solve_decides_iff (f : CNF Nat) : (solve f).isSome = true ↔
    f.IsExactThreeDistinct ∧ ∃ tree, Forest tree ∧ covers tree f = true := by
  constructor
  · intro got
    unfold solve solveWith at got
    split at got
    · rename_i passed
      obtain ⟨syntaxOK,covered⟩ := Bool.and_eq_true_iff.mp passed
      exact ⟨(EUThreeSAT.syntaxCheck_iff f).mp syntaxOK,(build_covers_iff f).mp covered⟩
    · cases got
  · rintro ⟨proper,certificate⟩
    exact solve_decides_of_cover proper certificate

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest
