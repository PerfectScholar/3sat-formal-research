import ResidualProbeSharedSeedPairReduction
import ResidualBinaryFramePolynomialNative
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership

/-! Pair constraints remaining after forced seeds admit an exact matching bound when bipartite. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

open Cslib.Logic.PL Cslib.Complexity
open BinaryFrameMonomials (center center_reads)
open Cslib.Algorithms.Lean.MaxFlow (IsVertexCover IsMaxMatching card_le_size_of_matching_vertexCover
  exists_maxMatching_eq_minVertexCover)

abbrev Layout := Edges × (List Nat × List Nat)

def colorRows (e : Nat × Nat) : CNF Nat := [[(e.1,true),(e.2,true)],[(e.1,false),(e.2,false)]]
def coloring (es : Edges) : CNF Nat := es.flatMap colorRows
def Bipartite (es : Edges) : Prop := ∃ a : Nat → Bool,∀ e ∈ es,a e.1 ≠ a e.2

private theorem edge_colors (a : Nat → Bool) (e : Nat × Nat) :
    (colorRows e).eval a = true ↔ a e.1 ≠ a e.2 := by
  rcases e with ⟨u,v⟩
  cases x : a u <;> cases y : a v <;> simp [colorRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y]

private theorem coloring_width (es : Edges) : ∀ r ∈ coloring es,r.length ≤ 2 := by
  intro r used
  obtain ⟨_,_,offered⟩ := List.mem_flatMap.mp used
  simp only [colorRows,List.mem_cons,List.not_mem_nil,or_false] at offered
  rcases offered with rfl | rfl <;> simp

theorem coloring_exact (es : Edges) (a : Nat → Bool) :
    (coloring es).eval a = true ↔ ∀ e ∈ es,a e.1 ≠ a e.2 := by
  constructor
  · intro whole e used
    apply (edge_colors a e).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    exact fun r hr => (CNF.eval_eq_true_iff ..).mp whole r (List.mem_flatMap.mpr ⟨e,used,hr⟩)
  · intro every
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,used,part⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp ((edge_colors a e).mpr (every e used)) r part

theorem recognizes_bipartite (es : Edges) : TwoSAT.solve (coloring es) = true ↔ Bipartite es := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (coloring_width es)]
  exact exists_congr (coloring_exact es)

def layout (es : Edges) : Layout := (es,vertices es,center (coloring es))

theorem layout_colors {es : Edges} (ok : TwoSAT.solve (coloring es) = true) :
    ∀ e ∈ es,(layout es).2.2.contains e.1 ≠ (layout es).2.2.contains e.2 := by
  change ∀ e ∈ es,(center (coloring es)).contains e.1 ≠ (center (coloring es)).contains e.2
  rw [center_reads]
  exact (coloring_exact ..).mp (TwoSAT.eval_assignment_of_satisfiable (coloring_width es)
    ((TwoSAT.solve_eq_true_iff _).mp ok).2)

def adjacent (es : Edges) (u v : Nat) : Bool := es.contains (u,v) || es.contains (v,u)

def cell (data : Layout) (i j : Nat) : Bool :=
  let u := data.2.1.getD i 0
  let v := data.2.1.getD j 0
  !data.2.2.contains u && (data.2.2.contains v && adjacent data.1 u v)

def word (data : Layout) : List Bool :=
  let n := data.2.1.length
  (List.range (n*n)).map fun k => cell data (k/n) (k%n)

theorem word_length (data : Layout) : (word data).length = data.2.1.length * data.2.1.length := by
  simp [word]

theorem word_cell (data : Layout) (i j : Fin data.2.1.length) :
    BipartitePerfectMatching.graph (word data) data.2.1.length (i,j) = cell data i.val j.val := by
  let n := data.2.1.length
  have positive : 0 < n := Nat.zero_lt_of_lt i.isLt
  have index : j.val+n*i.val < n*n := (finProdFinEquiv (i,j)).isLt
  have bound : j.val+n*i.val < (word data).length := by rwa [word_length]
  rw [BipartitePerfectMatching.graph,BipartitePerfectMatching.adj,List.getD_eq_getElem _ _ bound]
  simp only [word,List.getElem_map,List.getElem_range]
  change cell data ((j.val+n*i.val)/n) ((j.val+n*i.val)%n) = cell data i.val j.val
  rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

private def vertexName (es : Edges) : Fin (vertices es).length ↪ Nat :=
  ⟨fun i => (vertices es)[i.val],fun _ _ same => Fin.ext ((List.nodup_dedup _).getElem_inj_iff.mp same)⟩

private theorem getD_vertexName (es : Edges) (i : Fin (vertices es).length) :
    (vertices es).getD i.val 0 = vertexName es i := List.getD_eq_getElem _ _ i.isLt

private theorem find_name {es : Edges} {v : Nat} (used : v ∈ vertices es) :
    ∃ i,vertexName es i = v := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp used
  exact ⟨⟨i,hi⟩,eq⟩

private theorem matrix_exact {es : Edges} (i j : Fin (vertices es).length) :
    BipartitePerfectMatching.graph (word (layout es)) (vertices es).length (i,j) = true ↔
      (layout es).2.2.contains (vertexName es i) = false ∧
      (layout es).2.2.contains (vertexName es j) = true ∧
      ((vertexName es i,vertexName es j) ∈ es ∨ (vertexName es j,vertexName es i) ∈ es) := by
  change BipartitePerfectMatching.graph (word (layout es)) (layout es).2.1.length (i,j) = true ↔ _
  rw [word_cell (layout es) i j]
  unfold cell
  change (!((layout es).2.2.contains ((vertices es).getD i.val 0)) &&
    ((layout es).2.2.contains ((vertices es).getD j.val 0) &&
      adjacent es ((vertices es).getD i.val 0) ((vertices es).getD j.val 0))) = true ↔ _
  rw [getD_vertexName,getD_vertexName]
  simp [adjacent,Bool.and_eq_true,Bool.or_eq_true]

private theorem into_cover {es : Edges} {s : Finset Nat} (hit : edgeCover es s) :
    ∃ c : Cslib.Algorithms.Lean.MaxFlow.VertexCover (Fin (vertices es).length) (Fin (vertices es).length),
      IsVertexCover (BipartitePerfectMatching.graph (word (layout es)) (vertices es).length) c ∧ c.size ≤ s.card := by
  let rightNames := (layout es).2.2
  let left := Finset.univ.filter (fun i => vertexName es i ∈ s ∧ rightNames.contains (vertexName es i) = false)
  let right := Finset.univ.filter (fun j => vertexName es j ∈ s ∧ rightNames.contains (vertexName es j) = true)
  refine ⟨⟨left,right⟩,?_,?_⟩
  · intro i j seen
    obtain ⟨low,high,uv | vu⟩ := (matrix_exact i j).mp seen
    · rcases hit _ uv with first | second
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,low⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,second,high⟩)
    · rcases hit _ vu with second | first
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,second,high⟩)
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,low⟩)
  · have disjoint : Disjoint (left.map (vertexName es)) (right.map (vertexName es)) := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      obtain ⟨i,inL,rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨j,inR,same⟩ := Finset.mem_map.mp hr
      obtain rfl := (vertexName es).injective same
      exact Bool.false_ne_true ((Finset.mem_filter.mp inL).2.2.symm.trans (Finset.mem_filter.mp inR).2.2)
    have inS : left.map (vertexName es) ∪ right.map (vertexName es) ⊆ s := by
      intro x used
      rcases Finset.mem_union.mp used with hl | hr
      · obtain ⟨i,inL,rfl⟩ := Finset.mem_map.mp hl
        exact (Finset.mem_filter.mp inL).2.1
      · obtain ⟨j,inR,rfl⟩ := Finset.mem_map.mp hr
        exact (Finset.mem_filter.mp inR).2.1
    have size := Finset.card_le_card inS
    rw [Finset.card_union_of_disjoint disjoint,Finset.card_map,Finset.card_map] at size
    exact size

private theorem out_of_cover {es : Edges} (valid : TwoSAT.solve (coloring es) = true)
    {c : Cslib.Algorithms.Lean.MaxFlow.VertexCover (Fin (vertices es).length) (Fin (vertices es).length)}
    (cover : IsVertexCover (BipartitePerfectMatching.graph (word (layout es)) (vertices es).length) c) :
    ∃ s : Finset Nat,s ⊆ (vertices es).toFinset ∧ edgeCover es s ∧ s.card ≤ c.size := by
  let s := c.left.map (vertexName es) ∪ c.right.map (vertexName es)
  refine ⟨s,?_,?_,?_⟩
  · intro v used
    rcases Finset.mem_union.mp used with left | right
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp left
      exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp right
      exact List.mem_toFinset.mpr (List.getElem_mem j.isLt)
  · rintro ⟨u,v⟩ used
    obtain ⟨i,ui⟩ := find_name (vertices_iff.mpr ⟨(u,v),used,.inl rfl⟩)
    obtain ⟨j,vj⟩ := find_name (vertices_iff.mpr ⟨(u,v),used,.inr rfl⟩)
    have different := layout_colors valid (u,v) used
    have transport {i : Fin (vertices es).length} (side : i ∈ c.left ∨ i ∈ c.right) : vertexName es i ∈ s :=
      side.elim (fun l => Finset.mem_union_left _ (Finset.mem_map_of_mem _ l))
        (fun r => Finset.mem_union_right _ (Finset.mem_map_of_mem _ r))
    have lcolor (b : Bool) (h : (layout es).2.2.contains u = b) : (layout es).2.2.contains v = !b := by
      cases flag : (layout es).2.2.contains v <;> cases b <;> simp_all
    cases left : (layout es).2.2.contains u
    · have adj := (matrix_exact i j).mpr (by rw [ui,vj]; exact ⟨left,lcolor _ left,.inl used⟩)
      rcases cover i j adj with l | r
      · exact .inl (ui ▸ transport (.inl l))
      · exact .inr (vj ▸ transport (.inr r))
    · have adj := (matrix_exact j i).mpr (by rw [ui,vj]; exact ⟨lcolor _ left,left,.inr used⟩)
      rcases cover j i adj with l | r
      · exact .inr (vj ▸ transport (.inl l))
      · exact .inl (ui ▸ transport (.inr r))
  · have count := Finset.card_union_le (c.left.map (vertexName es)) (c.right.map (vertexName es))
    rwa [Finset.card_map,Finset.card_map] at count

def maximumSize (data : Layout) : Nat := (BipartitePerfectMatching.maximumMatching (word data) data.2.1.length).dedup.length

private theorem maximum_size_exact (data : Layout) : maximumSize data =
    (BipartitePerfectMatching.edgeSet data.2.1.length
      (BipartitePerfectMatching.maximumMatching (word data) data.2.1.length)).card := by
  let n := data.2.1.length
  let m := BipartitePerfectMatching.maximumMatching (word data) n
  let drop : (Fin n × Fin n) ↪ (Nat × Nat) := ⟨fun e => (e.1.val,e.2.val),by
    intro a b equal
    exact Prod.ext (Fin.ext (congrArg Prod.fst equal)) (Fin.ext (congrArg Prod.snd equal))⟩
  have same : (BipartitePerfectMatching.edgeSet n m).map drop = m.toFinset := by
    ext e
    constructor
    · intro used
      obtain ⟨edge,existsIn,rfl⟩ := Finset.mem_map.mp used
      exact List.mem_toFinset.mpr (BipartitePerfectMatching.mem_edgeSet.mp existsIn)
    · intro used
      obtain ⟨left,right⟩ := BipartitePerfectMatching.lt_of_mem_maximumMatching (List.mem_toFinset.mp used)
      exact Finset.mem_map.mpr ⟨(⟨e.1,left⟩,⟨e.2,right⟩),BipartitePerfectMatching.mem_edgeSet.mpr (List.mem_toFinset.mp used),rfl⟩
  change m.dedup.length = (BipartitePerfectMatching.edgeSet n m).card
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup m),List.toFinset_dedup,← same,Finset.card_map]

def pairMinimum (es : Edges) : Option Nat :=
  if TwoSAT.solve (coloring es) then some (maximumSize (layout es)) else none

theorem pair_minimum_exact {es : Edges} {size : Nat} (answer : pairMinimum es = some size) :
    (∃ s : Finset Nat,s ⊆ (vertices es).toFinset ∧ edgeCover es s ∧ s.card = size) ∧
      ∀ s : Finset Nat,edgeCover es s → size ≤ s.card := by
  unfold pairMinimum at answer
  split at answer
  · rename_i valid
    obtain rfl := Option.some.inj answer
    let data := layout es
    let n := (vertices es).length
    let G := BipartitePerfectMatching.graph (word data) n
    let m := BipartitePerfectMatching.edgeSet n (BipartitePerfectMatching.maximumMatching (word data) n)
    have maximal := BipartitePerfectMatching.isMaxMatching_maximumMatching (word data) n
    obtain ⟨p,c,pMax,cMin,duality⟩ := exists_maxMatching_eq_minVertexCover G
    have same : m.card = p.card := Nat.le_antisymm (pMax.2 _ maximal.1) (maximal.2 _ pMax.1)
    have count : maximumSize data = m.card := maximum_size_exact data
    have lower (s : Finset Nat) (hit : edgeCover es s) : maximumSize data ≤ s.card := by
      obtain ⟨cover,validCover,bounded⟩ := into_cover hit
      rw [count]
      exact (card_le_size_of_matching_vertexCover maximal.1 validCover).trans bounded
    obtain ⟨s,inside,hit,upper⟩ := out_of_cover valid cMin.1
    refine ⟨⟨s,inside,hit,Nat.le_antisymm ?_ (lower s hit)⟩,lower⟩
    rwa [count,same,duality]
  · contradiction

theorem pair_minimum_none (es : Edges) : pairMinimum es = none ↔ ¬ Bipartite es := by
  simp [pairMinimum,← recognizes_bipartite es]

def solve (q : Input) : Option (Option Nat) :=
  let rows := normalized q
  if rows.any List.isEmpty then some none else
    let force := singles rows
    let live := residual rows force
    if pairOnly live then (pairMinimum (edges live)).map (fun cost => some (force.length+cost)) else none

theorem solve_impossible {q : Input} (answer : solve q = some none) :
    ¬ ∃ s : Finset Nat,s ⊆ q.2.toFinset ∧ hits q.1 s := by
  unfold solve at answer
  dsimp only at answer
  split at answer
  · rename_i empty
    obtain ⟨g,inRows,h⟩ := List.any_eq_true.mp empty
    have eq : g = [] := List.isEmpty_iff.mp h
    rintro ⟨s,legal,cover⟩
    exact no_empty_hit (eq ▸ inRows) ((normalized_exact legal).mpr cover)
  · split at answer
    · cases h : pairMinimum (edges (residual (normalized q) (singles (normalized q)))) <;> simp [h] at answer
    · contradiction

theorem solve_optimum {q : Input} {n : Nat} (answer : solve q = some (some n)) : optimum q n := by
  unfold solve at answer
  dsimp only at answer
  let rows := normalized q
  let force := singles rows
  let live := residual rows force
  change (if rows.any List.isEmpty then some none else
    if pairOnly live then (pairMinimum (edges live)).map (fun cost => some (force.length+cost)) else none) = _ at answer
  split at answer
  · simp at answer
  · split at answer
    · rename_i pairShape
      cases h : pairMinimum (edges live) with
      | none => simp [h] at answer
      | some k =>
        have sizeEq : force.length+k = n := by simpa [h] using answer
        obtain ⟨⟨t,ht,cover,rfl⟩,bound⟩ := pair_minimum_exact h
        have forceSize : force.toFinset.card = force.length := List.toFinset_card_of_nodup (List.nodup_dedup _)
        have all (v : Nat) (hv : v ∈ t) : v ∈ q.2 ∧ v ∉ force :=
          residual_vertices pairShape (List.mem_toFinset.mp (ht hv))
        have sep : Disjoint t force.toFinset := Finset.disjoint_left.mpr
          (fun v hv hf => (all v hv).2 (List.mem_toFinset.mp hf))
        let chosen := t ∪ force.toFinset
        have legal : chosen ⊆ q.2.toFinset :=
          Finset.union_subset (fun v hv => List.mem_toFinset.mpr (all v hv).1) (singles_allowed q)
        have leftOver : chosen \ force.toFinset = t := by simp [chosen,Finset.sdiff_eq_self_of_disjoint sep]
        refine ⟨⟨chosen,legal,?_,?_⟩,?_⟩
        · apply (normalized_exact legal).mp
          refine split_exact.mpr ⟨Finset.subset_union_right,?_⟩
          rw [leftOver]
          exact (pairs_exact pairShape).mp cover
        · change (t ∪ force.toFinset).card = n
          rw [Finset.card_union_of_disjoint sep,forceSize,Nat.add_comm]
          exact sizeEq
        · intro s allowed hitsAll
          obtain ⟨inside,rest⟩ := split_exact.mp ((normalized_exact allowed).mpr hitsAll)
          have lower := bound _ ((pairs_exact pairShape).mpr rest)
          change t.card ≤ (s \ force.toFinset).card at lower
          have split := Finset.card_sdiff_add_card_inter s force.toFinset
          rw [Finset.inter_eq_right.mpr inside,forceSize] at split
          omega
    · contradiction

def within (q : Input × Nat) : Option Bool :=
  (solve q.1).map (fun cost => cost.elim false (fun n => decide (n ≤ q.2)))

theorem within_exact (q : Input × Nat) {answer : Bool} (used : within q = some answer) :
    answer = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at used
  cases state : solve q.1 with
  | none => simp [state] at used
  | some result =>
    cases result with
    | none =>
      have no := solve_impossible state
      simp only [state,Option.map_some,Option.elim_none,Option.some.injEq] at used
      rw [← used,grouped_iff]
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨s,legal,_,cover⟩
      exact no ⟨s,fun _ h => List.mem_toFinset.mpr (legal _ h),cover⟩
    | some n =>
      have best := solve_optimum state
      simp only [state,Option.map_some,Option.elim_some,Option.some.injEq] at used
      rw [← used,decide_eq_true_eq,optimum_grouped best]

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (used : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at used
  split at used
  · rename_i eq
    exact (within_exact _ used).trans (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
