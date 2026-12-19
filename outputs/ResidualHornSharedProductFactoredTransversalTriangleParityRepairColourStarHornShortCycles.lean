import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornProbeNative
import ResidualColourDegreePaddingGirth

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge ShortCycleFree adjacent adjacent_iff adjacent_symm)

set_option maxRecDepth 15000
set_option maxHeartbeats 3700000

abbrev Relation := Nat → Nat → Prop

def Link (g : ColourGraph) : Relation := fun u v => adjacent g u v = true

structure Relations (g : ColourGraph) where
  same : Relation
  different : Relation
  refl : ∀ x, same x x
  reverseSame : ∀ {x y}, same x y → same y x
  transitive : ∀ {x y z}, same x y → same y z → same x z
  reverseDiff : ∀ {x y}, different x y → different y x
  transferDiff : ∀ {x y z}, same x y → different y z → different x z
  noSelf : ∀ x, ¬ different x x
  source : ∀ {x y}, Link g x y → different x y
  star : ∀ {x y z}, hasStar g (x,y,z) = true → different x y → different y z → same x z

noncomputable def reads {g : ColourGraph} (r : Relations g) (v : Nat) : Bool := by
  classical
  exact decide (if v.unpair.1 = 0 then r.same v.unpair.2.unpair.1 v.unpair.2.unpair.2
    else r.different v.unpair.2.unpair.1 v.unpair.2.unpair.2)

theorem reads_same {g : ColourGraph} (r : Relations g) (x y : Nat) :
    reads r (atom false x y) = true ↔ r.same x y := by
  classical simp [reads,atom,Nat.unpair_pair]

theorem reads_diff {g : ColourGraph} (r : Relations g) (x y : Nat) :
    reads r (atom true x y) = true ↔ r.different x y := by
  classical simp [reads,atom,Nat.unpair_pair]

theorem reads_board {g : ColourGraph} (r : Relations g) : (board g).eval (reads r) = true := by
  apply (board_exact g _).mpr
  intro row used premise
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at used
  rcases used with initial | edge | symmetry | chain | star
  · obtain ⟨v,_,h⟩ := initial
    simp only [factsAt,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (reads_same r _ _).mpr (r.refl v)
    · exact (r.noSelf v ((reads_diff r _ _).mp (premise _ List.mem_cons_self))).elim
  · obtain ⟨⟨u,v⟩,source,h⟩ := edge
    simp only [across,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (reads_diff r _ _).mpr (r.source (adjacent_iff.mpr (Or.inl source)))
    · exact (reads_diff r _ _).mpr (r.source (adjacent_iff.mpr (Or.inr source)))
  · obtain ⟨⟨u,v⟩,_,h⟩ := symmetry
    simp only [symmetric,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (reads_same r _ _).mpr (r.reverseSame ((reads_same r _ _).mp (premise _ List.mem_cons_self)))
    · exact (reads_diff r _ _).mpr (r.reverseDiff ((reads_diff r _ _).mp (premise _ List.mem_cons_self)))
  · obtain ⟨⟨u,v,w⟩,_,h⟩ := chain
    simp only [tripleRules,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (reads_same r _ _).mpr (r.transitive ((reads_same r _ _).mp (premise _ List.mem_cons_self))
        ((reads_same r _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact (reads_diff r _ _).mpr (r.transferDiff ((reads_same r _ _).mp (premise _ List.mem_cons_self))
        ((reads_diff r _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · obtain ⟨⟨u,v,w⟩,⟨_,centre⟩,rfl⟩ := star
    exact (reads_same r _ _).mpr (r.star centre ((reads_diff r _ _).mp (premise _ List.mem_cons_self))
      ((reads_diff r _ _).mp (premise _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem link_symm {g : ColourGraph} {u v : Nat} (used : Link g u v) : Link g v u := by
  exact (adjacent_symm g v u).trans used

theorem link_ne {g : ColourGraph} (free : ShortCycleFree g) {u v : Nat} (used : Link g u v) : u ≠ v := by
  intro equal
  subst v
  rcases adjacent_iff.mp used with loop | loop <;> exact free.noLoop _ loop rfl

theorem star_no_edge {g : ColourGraph} (free : ShortCycleFree g) {x u v : Nat}
    (first : Link g x u) (last : Link g x v) : ¬ Link g u v :=
  fun uv => free.noTriangle first uv (link_symm last)

def baseRelations {g : ColourGraph} (free : ShortCycleFree g) : Relations g where
  same := Eq
  different := Link g
  refl := fun _ => rfl
  reverseSame := Eq.symm
  transitive := Eq.trans
  reverseDiff := link_symm
  transferDiff := fun e h => e.symm ▸ h
  noSelf := fun _ h => link_ne free h rfl
  source := id
  star := by
    intro u v w centre first _
    obtain ⟨c,_,cu,cv,_⟩ := has_star_exact.mp centre
    exact (star_no_edge free cu cv first).elim

def unlike (e : Edge) (x y : Nat) : Prop := (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1)

def newDifference {g : ColourGraph} (free : ShortCycleFree g) {e : Edge} (distinct : e.1 ≠ e.2) :
    Relations g where
  same := Eq
  different := fun x y => Link g x y ∨ unlike e x y
  refl := fun _ => rfl
  reverseSame := Eq.symm
  transitive := Eq.trans
  reverseDiff := by
    intro x y h
    rcases h with old | added
    · exact Or.inl (link_symm old)
    · rcases added with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inr (Or.inr ⟨b,a⟩)
      · exact Or.inr (Or.inl ⟨b,a⟩)
  transferDiff := fun e h => e.symm ▸ h
  noSelf := by
    intro x h
    rcases h with old | ⟨a,b⟩ | ⟨a,b⟩
    · exact link_ne free old rfl
    · exact distinct (a.symm.trans b)
    · exact distinct (b.symm.trans a)
  source := Or.inl
  star := by
    intro x y z centre dxy dyz
    obtain ⟨c,_,cx,cy,cz⟩ := has_star_exact.mp centre
    have xy := dxy.resolve_left (star_no_edge free cx cy)
    have yz := dyz.resolve_left (star_no_edge free cy cz)
    unfold unlike at xy yz
    rcases xy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases yz with ⟨hy',hz⟩ | ⟨hy',hz⟩
    · exact (distinct (hy'.symm.trans hy)).elim
    · exact hx.trans hz.symm
    · exact hx.trans hz.symm
    · exact (distinct (hy.symm.trans hy')).elim

def inPair (e : Edge) (x : Nat) : Prop := x = e.1 ∨ x = e.2

def joined (e : Edge) (x y : Nat) : Prop := x = y ∨ inPair e x ∧ inPair e y

def moved (g : ColourGraph) (e : Edge) (x y : Nat) : Prop :=
  ∃ a b, joined e x a ∧ joined e y b ∧ Link g a b

private theorem joined_symm {e : Edge} {x y : Nat} (h : joined e x y) : joined e y x :=
  h.elim (fun eq => Or.inl eq.symm) (fun used => Or.inr used.symm)

private theorem joined_trans {e : Edge} {x y z : Nat} (xy : joined e x y) (yz : joined e y z) :
    joined e x z := by
  rcases xy with rfl | inside
  · exact yz
  rcases yz with rfl | tail
  · exact Or.inr inside
  · exact Or.inr ⟨inside.1,tail.2⟩

private theorem joined_out {e : Edge} {x y : Nat} (outside : ¬ inPair e x) (same : joined e x y) : x = y :=
  same.resolve_right (fun h => outside h.1)

private theorem joined_in {e : Edge} {x y : Nat} (inside : inPair e x) (same : joined e x y) : inPair e y :=
  same.elim (fun eq => eq ▸ inside) And.right

private theorem pair_no_link {g : ColourGraph} (free : ShortCycleFree g) {e : Edge}
    (missing : adjacent g e.1 e.2 = false) {a b : Nat} (ha : inPair e a) (hb : inPair e b) :
    ¬ Link g a b := by
  intro edge
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact link_ne free edge rfl
  · rw [Link,missing] at edge
    cases edge
  · have back := link_symm edge
    rw [Link,missing] at back
    cases back
  · exact link_ne free edge rfl

private theorem moved_inside_empty {g : ColourGraph} (free : ShortCycleFree g) {e : Edge}
    (missing : adjacent g e.1 e.2 = false) {x y : Nat} (hx : inPair e x) (hy : inPair e y) :
    ¬ moved g e x y := by
  rintro ⟨a,b,xa,yb,link⟩
  exact pair_no_link free missing (joined_in hx xa) (joined_in hy yb) link

private theorem moved_altered {g : ColourGraph} {e : Edge} {x y : Nat}
    (old : ¬ Link g x y) (change : moved g e x y) : inPair e x ∨ inPair e y := by
  obtain ⟨a,b,xa,yb,link⟩ := change
  rcases xa with rfl | inside
  · rcases yb with rfl | rest
    · exact (old link).elim
    · exact Or.inr rest.1
  · exact Or.inl inside.1

private theorem moved_symm {g : ColourGraph} {e : Edge} {x y : Nat} (h : moved g e x y) :
    moved g e y x := by
  obtain ⟨a,b,xa,yb,link⟩ := h
  exact ⟨b,a,yb,xa,link_symm link⟩

private theorem one_partner {e : Edge} {y a b : Nat}
    (hy : inPair e y) (ha : inPair e a) (hb : inPair e b) (da : a ≠ y) (db : b ≠ y) : a = b := by
  unfold inPair at hy ha hb
  rcases hy with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem moved_neighbour_path {g : ColourGraph} (free : ShortCycleFree g) {e : Edge}
    (missing : adjacent g e.1 e.2 = false) {centre x y z : Nat}
    (cx : Link g centre x) (cy : Link g centre y) (cz : Link g centre z)
    (xy : moved g e x y) (yz : moved g e y z) : joined e x z := by
  have noXY := star_no_edge free cx cy
  have noYZ := star_no_edge free cy cz
  classical
  by_cases hx : inPair e x
  · by_cases hz : inPair e z
    · exact Or.inr ⟨hx,hz⟩
    · have hy := (moved_altered noYZ yz).resolve_right hz
      exact (moved_inside_empty free missing hx hy xy).elim
  · have hy := (moved_altered noXY xy).resolve_left hx
    by_cases hz : inPair e z
    · exact (moved_inside_empty free missing hy hz yz).elim
    · obtain ⟨u,a,xu,ya,ua⟩ := xy
      obtain ⟨b,w,yb,zw,bw⟩ := yz
      have xa : Link g x a := (joined_out hx xu).symm ▸ ua
      have bz : Link g b z := (joined_out hz zw).symm ▸ bw
      have distinctA : a ≠ y := fun eq => noXY (eq ▸ xa)
      have distinctB : b ≠ y := fun eq => noYZ (eq ▸ bz)
      have ap := joined_in hy ya
      have bp := joined_in hy yb
      have same := one_partner hy ap bp distinctA distinctB
      have ca : centre ≠ a := fun eq => pair_no_link free missing ap hy (eq ▸ cy)
      exact Or.inl (Classical.byContradiction
        (fun xz => free.noSquare ca xz cx xa (same.symm ▸ bz) (link_symm cz)))

def newEquality {g : ColourGraph} (free : ShortCycleFree g) {e : Edge}
    (missing : adjacent g e.1 e.2 = false) : Relations g where
  same := joined e
  different := moved g e
  refl := fun _ => Or.inl rfl
  reverseSame := joined_symm
  transitive := joined_trans
  reverseDiff := moved_symm
  transferDiff := by
    rintro x y z xy ⟨a,b,ya,zb,link⟩
    exact ⟨a,b,joined_trans xy ya,zb,link⟩
  noSelf := by
    rintro x ⟨a,b,xa,xb,link⟩
    rcases joined_trans (joined_symm xa) xb with rfl | ⟨ha,hb⟩
    · exact link_ne free link rfl
    · exact pair_no_link free missing ha hb link
  source := fun used => ⟨_,_,Or.inl rfl,Or.inl rfl,used⟩
  star := by
    intro x y z has xy yz
    obtain ⟨c,_,cx,cy,cz⟩ := has_star_exact.mp has
    exact moved_neighbour_path free missing cx cy cz xy yz

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles
