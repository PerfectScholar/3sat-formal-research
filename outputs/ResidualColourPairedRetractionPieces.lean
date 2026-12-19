import ResidualColourPairedRetractionSites

namespace CanonicalResidual.ColourApexFold.PairedRetraction.Regularized

open CrownSideRegularize (Site build sites target deficit root outer chamber ballast mapped live_cases built_live
  joined_symm root_live outer_live chamber_live ballast_live root_chamber chamber_chamber outer_ballast ballast_ballast
  root_ballast outer_chamber chamber_ballast mapped_live deficit_positive)
open CrownSideRegularize renaming name -> siteName
open TwoPortProjection.Discovery (component mem_component)
open CrownSideRepair (boundary mem_boundary)
open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxHeartbeats 1400000

inductive Piece where
  | chamber (v slot : Nat)
  | ballast (v : Nat)
  deriving DecidableEq

def Piece.Valid (p : Piece) (g : Graph) (r : List Nat) : Prop :=
  match p with
  | .chamber v k => v ∈ r ∧ k < deficit g v
  | .ballast v => v ∈ g.1 ∧ v ∉ r

def Piece.width (p : Piece) (g : Graph) : Nat := match p with
  | .chamber .. => target g
  | .ballast .. => target g+1

def Piece.site (p : Piece) (b : Bool) (j : Nat) : Site := match p with
  | .chamber v k => CrownSideRegularize.chamber v k b j
  | .ballast v => CrownSideRegularize.ballast v b j

def Piece.ports (p : Piece) : List Nat := match p with
  | .chamber v _ => [siteName (root v false),siteName (root v true)]
  | .ballast v => [siteName (outer v)]

theorem piece_wide (p : Piece) (g : Graph) : 1 < p.width g := by cases p <;> simp [Piece.width,target]

theorem piece_live {g : Graph} {r : List Nat} {p : Piece} (valid : p.Valid g r) {j : Nat} (index : j < p.width g) (b : Bool) :
    p.site b j ∈ sites g r := by
  cases p with
  | chamber v k => exact chamber_live valid.1 valid.2 b index
  | ballast v => exact ballast_live valid.1 valid.2 b index

theorem piece_padding (p : Piece) (b : Bool) (j : Nat) : (p.site b j).1 = 2 ∨ (p.site b j).1 = 3 := by
  cases p
  · exact .inl rfl
  · exact .inr rfl

theorem low_names {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ (low g r).1 ↔ x ∈ (quotient g r).1 ∧ x ∉ kept (quotient g r) := by
  simp only [lower,induce,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

theorem piece_low {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (valid : p.Valid g r)
    {j : Nat} (index : j < p.width g) (b : Bool) : mark g r (p.site b j) ∈ (low g r).1 := by
  have live := piece_live valid index b
  refine low_names.mpr ⟨quotient_live live,?_⟩
  intro rejected
  obtain ⟨v,hv,c,eq⟩ := (kept_names layout).mp rejected
  exact mark_padding_ne_mapped layout live (piece_padding p b j) hv c eq

theorem low_piece_cases {g : Graph} {r : List Nat} (layout : Layout g r) {x : Nat} (live : x ∈ (low g r).1) :
    ∃ p : Piece,p.Valid g r ∧ ∃ b j,j < p.width g ∧ x = mark g r (p.site b j) := by
  obtain ⟨s,hs,_,eq⟩ := raw_of_quotient (low_names.mp live).1
  have outside := (low_names.mp live).2
  rcases live_cases.mp hs with ⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩ | ⟨v,hv,out,rfl⟩ | ⟨v,hv,out,b,j,hj,rfl⟩
  · exact (outside ((kept_names layout).mpr ⟨v,layout.contained hv,b,by
      rw [eq,root_mark (g := g) hv b]
      simp [mapped,hv]⟩)).elim
  · exact ⟨.chamber v k,⟨hv,hk⟩,b,j,hj,eq⟩
  · exact (outside ((kept_names layout).mpr ⟨v,hv,false,by rw [eq,outer_mark layout hv out]; simp [mapped,out]⟩)).elim
  · exact ⟨.ballast v,⟨hv,out⟩,b,j,hj,eq⟩

private theorem same_piece_of_edge {g : Graph} {p q : Piece} {b c : Bool} {i j : Nat}
    (hit : CrownSideRegularize.joined g (p.site b i) (q.site c j) = true) : p = q := by
  cases p with
  | chamber v k =>
    cases q with
    | chamber w l =>
      obtain ⟨rfl,rfl,_,_⟩ := chamber_chamber.mp hit
      rfl
    | ballast w =>
      change CrownSideRegularize.joined g (chamber v k b i) (ballast w c j) = true at hit
      rw [chamber_ballast] at hit
      contradiction
  | ballast v =>
    cases q with
    | chamber w l =>
      have other := (joined_symm ..).trans hit
      change CrownSideRegularize.joined g (chamber w l c j) (ballast v b i) = true at other
      rw [chamber_ballast] at other
      contradiction
    | ballast w =>
      obtain ⟨rfl,_⟩ := ballast_ballast.mp hit
      rfl

private theorem piece_hop {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (ok : p.Valid g r)
    {i j : Nat} (hi : i < p.width g) (hj : j < p.width g) {a b : Bool} (off : a ≠ b) (nonzero : i ≠ 0 ∨ j ≠ 0) :
    VertexWalk (low g r) (mark g r (p.site a i)) (mark g r (p.site b j)) := by
  apply Relation.ReflTransGen.single
  apply (induced_adjacent (piece_low layout ok hi a) (piece_low layout ok hj b)).trans
  apply (quotient_adjacency (piece_live ok hi a) (piece_live ok hj b)).mpr
  cases p
  · exact chamber_chamber.mpr ⟨rfl,rfl,off,nonzero⟩
  · exact ballast_ballast.mpr ⟨rfl,off⟩

private theorem reverse_walk {g : Graph} {v w : Nat} (walk : VertexWalk g v w) : VertexWalk g w v := by
  induction walk with
  | refl => exact .refl
  | @tail from_ to_ _ edge ih =>
    have back : VertexWalk g to_ from_ := .single ((adjacent_symm ..).trans edge)
    exact back.trans ih

private theorem to_component_walk {g : Graph} {v w : Nat} (walk : VertexWalk g v w) : Merge.Walk g.2 v w := by
  induction walk with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (adjacent_iff.mp edge)

private theorem piece_connected {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (ok : p.Valid g r)
    {i j : Nat} (hi : i < p.width g) (hj : j < p.width g) (a b : Bool) :
    VertexWalk (low g r) (mark g r (p.site a i)) (mark g r (p.site b j)) := by
  have one := piece_wide p g
  have n : (1 : Nat) ≠ 0 := by decide
  have fromCentre (b : Bool) (j : Nat) (hj : j < p.width g) :
      VertexWalk (low g r) (mark g r (p.site false 1)) (mark g r (p.site b j)) := by
    cases b
    · exact (piece_hop layout ok one one (by decide : false ≠ true) (.inl n)).trans
        (piece_hop layout ok one hj (by decide : true ≠ false) (.inl n))
    · exact piece_hop layout ok one hj (by decide : false ≠ true) (.inl n)
  exact (reverse_walk (fromCentre a i hi)).trans (fromCentre b j hj)

theorem piece_component {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (ok : p.Valid g r)
    {i : Nat} (hi : i < p.width g) (b : Bool) {x : Nat} :
    x ∈ component (low g r,mark g r (p.site b i)) ↔ ∃ c j,j < p.width g ∧ x = mark g r (p.site c j) := by
  constructor
  · intro h
    have walk := (mem_component.mp h).2
    clear h
    induction walk with
    | refl => exact ⟨b,i,hi,rfl⟩
    | @tail u v _ arc ih =>
      obtain ⟨a,j,hj,rfl⟩ := ih
      have edge : adjacent (low g r) (mark g r (p.site a j)) v = true := adjacent_iff.mpr arc
      have scope := OnePortPeel.induced_scope (quotient g r) (low g r).1
      have live := arc.elim (scope _) (fun e => (scope _ e).symm)
      obtain ⟨q,hq,c,k,hk,rfl⟩ := low_piece_cases layout live.2
      have old := (induced_adjacent live.1 live.2).symm.trans edge
      have together := (quotient_adjacency (piece_live ok hj a) (piece_live hq hk c)).mp old
      obtain rfl := same_piece_of_edge together
      exact ⟨c,k,hk,rfl⟩
  · rintro ⟨c,j,hj,rfl⟩
    have walk := piece_connected layout ok hi hj b c
    exact mem_component.mpr ⟨piece_low layout ok hj c,to_component_walk walk⟩

theorem piece_boundary {g : Graph} {r : List Nat} (layout : Layout g r) {p : Piece} (ok : p.Valid g r)
    {i : Nat} (hi : i < p.width g) (b : Bool) {x : Nat} :
    x ∈ boundary (quotient g r) (component (low g r,mark g r (p.site b i))) ↔ x ∈ p.ports := by
  let comp := component (low g r,mark g r (p.site b i))
  have componentNames {x : Nat} : x ∈ comp ↔ ∃ c j,j < p.width g ∧ x = mark g r (p.site c j) :=
    piece_component layout ok hi b
  have hzero : 0 < p.width g := (Nat.zero_lt_succ 0).trans (piece_wide p g)
  constructor
  · intro onPort
    obtain ⟨live,outside,y,near,edge⟩ := mem_boundary.mp onPort
    obtain ⟨c,j,hj,rfl⟩ := componentNames.mp near
    have high : x ∈ kept (quotient g r) := by
      by_contra notKept
      obtain ⟨q,qValid,d,k,hk,rfl⟩ := low_piece_cases layout (low_names.mpr ⟨live,notKept⟩)
      have old := (quotient_adjacency (piece_live qValid hk d) (piece_live ok hj c)).mp edge
      obtain rfl := same_piece_of_edge old
      exact outside (componentNames.mpr ⟨d,k,hk,rfl⟩)
    obtain ⟨v,hv,d,rfl⟩ := (kept_names layout).mp high
    rw [← mapped_mark layout hv d] at edge
    have old := (quotient_adjacency (mapped_live hv d) (piece_live ok hj c)).mp edge
    by_cases inside : v ∈ r
    · rw [mapped,ite_eq_left inside] at old ⊢
      cases p with
      | chamber w k =>
        obtain ⟨rfl,_,_⟩ := root_chamber.mp old
        cases d <;> simp [Piece.ports]
      | ballast w =>
        change CrownSideRegularize.joined g (root v d) (ballast w c j) = true at old
        rw [root_ballast] at old
        contradiction
    · rw [mapped,ite_eq_right inside] at old ⊢
      cases p with
      | chamber w k =>
        change CrownSideRegularize.joined g (outer v) (chamber w k c j) = true at old
        rw [outer_chamber] at old
        contradiction
      | ballast w =>
        obtain ⟨rfl,_⟩ := outer_ballast.mp old
        exact List.mem_singleton.mpr rfl
  · intro onPort
    have make {s : Site} (sLive : s ∈ sites g r) (same : mark g r s = x)
        (high : x ∈ kept (quotient g r)) {side : Bool} (edge : CrownSideRegularize.joined g s (p.site side 0) = true) :
        x ∈ boundary (quotient g r) comp := by
      refine mem_boundary.mpr ⟨List.mem_filter.mp high |>.1,?_,mark g r (p.site side 0),
        componentNames.mpr ⟨side,0,hzero,rfl⟩,?_⟩
      · intro bad
        obtain ⟨c,j,hj,eq⟩ := componentNames.mp bad
        exact (low_names.mp (piece_low layout ok hj c)).2 (eq ▸ high)
      · rw [← same]
        exact (quotient_adjacency sLive (piece_live ok hzero side)).mpr edge
    cases p with
    | chamber v k =>
      have go (c : Bool) (eq : x = siteName (root v c)) : x ∈ boundary (quotient g r) comp := by
        subst x
        have high := mapped_kept layout (layout.contained ok.1) c
        rw [mapped,ite_eq_left ok.1] at high
        exact make (root_live ok.1 c) (root_mark ok.1 c) high (root_chamber.mpr ⟨rfl,rfl,rfl⟩)
      exact (List.mem_pair.mp onPort).elim (go false) (go true)
    | ballast v =>
      have eq := List.mem_singleton.mp onPort
      subst x
      have high := mapped_kept layout ok.1 false
      rw [mapped,ite_eq_right ok.2] at high
      exact make (outer_live ok.1 ok.2) (outer_mark layout ok.1 ok.2) high (outer_ballast.mpr ⟨rfl,rfl⟩)

end CanonicalResidual.ColourApexFold.PairedRetraction.Regularized
