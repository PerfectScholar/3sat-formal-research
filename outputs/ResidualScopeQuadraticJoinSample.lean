import ResidualScopeQuadraticJoinBasis

/-! Keep the two arms and cross only the two first-moment representative sets. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Names Word Tables)
open ScopeAffineSamples (AffineReads Stamped stamp xorTriple)
open ScopePairLift (names shared signature mergeWord)
open TableHull (columns expand coordinates liftWord)

abbrev Pairs := List (Word × Word)

def cross (xs ys : List Word) : Pairs := xs.flatMap fun x => ys.map (fun y => (x,y))

def fiber (ns ms : Names) (xs ys : List Word) : Pairs :=
  match xs,ys with
  | x :: _, y :: yr =>
    xs.map (fun w => (w,y)) ++ yr.map (fun z => (x,z)) ++
      cross ((basis ns xs).filter (· != x)) ((basis ms ys).filter (· != y))
  | _,_ => []

theorem fiber_size (ns ms : Names) (x y : Word) (xs ys : List Word) :
    (fiber ns ms (x::xs) (y::ys)).length =
      (x::xs).length + ys.length +
        ((basis ns (x::xs)).filter (· != x)).length *
        ((basis ms (y::ys)).filter (· != y)).length := by
  simp [fiber,cross,List.length_flatMap]
  omega

theorem fiber_source {ns ms : Names} {xs ys : List Word} {p : Word × Word}
    (seen : p ∈ fiber ns ms xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases xs with
  | nil => simp [fiber] at seen
  | cons x xr =>
    cases ys with
    | nil => simp [fiber] at seen
    | cons y yr =>
      simp only [fiber,List.mem_append] at seen
      rcases seen with (left | right) | middle
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp left
        exact ⟨hw,List.mem_cons_self⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp right
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hz⟩
      · obtain ⟨w,hw,rest⟩ := List.mem_flatMap.mp middle
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
        exact ⟨(basis_sublist _ _).subset (List.mem_filter.mp hw).1,
          (basis_sublist _ _).subset (List.mem_filter.mp hz).1⟩

private theorem arm_left {ns ms : Names} {x y w : Word} {xs ys : List Word}
    (used : w ∈ x::xs) : (w,y) ∈ fiber ns ms (x::xs) (y::ys) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem used))

private theorem arm_right {ns ms : Names} {x y z : Word} {xs ys : List Word}
    (used : z ∈ y::ys) : (x,z) ∈ fiber ns ms (x::xs) (y::ys) := by
  rcases List.mem_cons.mp used with rfl | later
  · exact arm_left List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem later))

private theorem cell_mem {ns ms : Names} {x y w z : Word} {xs ys : List Word}
    (left : w ∈ basis ns (x::xs)) (right : z ∈ basis ms (y::ys)) :
    (w,z) ∈ fiber ns ms (x::xs) (y::ys) := by
  by_cases atLeft : w = x
  · subst w
    exact arm_right ((basis_sublist ..).subset right)
  · by_cases atRight : z = y
    · subst z
      exact arm_left ((basis_sublist ..).subset left)
    · apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨w,List.mem_filter.mpr ⟨left,by simp [atLeft]⟩,
        List.mem_map_of_mem (List.mem_filter.mpr ⟨right,by simp [atRight]⟩)⟩

theorem fiber_spans (t u h : Table) (shape : h.1 = columns (names t u))
    (xs ys : List Word)
    (points : ∀ p ∈ fiber t.1 u.1 xs ys, AffineReads h (feature t (value t.1 p.1) (value u.1 p.2)))
    {w z : Word} (hw : w ∈ xs) (hz : z ∈ ys) :
    AffineReads h (feature t (value t.1 w) (value u.1 z)) := by
  cases xs with
  | nil => simp at hw
  | cons x xr =>
    cases ys with
    | nil => simp at hz
    | cons y yr =>
      have left (b : Word) (used : b ∈ x::xr) :
          AffineReads h (feature t (value t.1 b) (value u.1 y)) :=
        points (b,y) (arm_left used)
      have right (b : Word) (used : b ∈ y::yr) :
          AffineReads h (feature t (value t.1 x) (value u.1 b)) :=
        points (x,b) (arm_right used)
      refine restore_feature (value t.1 x) (value u.1 y) _ _ ?_ (left w hw) (right z hz)
      apply rectangle_interpolation (t := (t.1,basis t.1 (x::xr))) (u := (u.1,basis u.1 (y::yr)))
        shape (value t.1 x) (value u.1 y) (basis_row _ _ hw) (basis_row _ _ hz)
      intro a ha b hb
      exact ScopeAffineSamples.affineReads_triple h _ _ _
        (points (a,b) (cell_mem ha hb))
        (left a ((basis_sublist ..).subset ha)) (right b ((basis_sublist ..).subset hb))

def select (key : Word) (pool : List Stamped) : List Word :=
  (pool.filter (fun q => q.1 == key)).map Prod.snd

def joinPairs (t u : Table) (left right : List Stamped) : Pairs :=
  (left.map Prod.fst).dedup.flatMap fun key => fiber t.1 u.1 (select key left) (select key right)

def cells (t u : Table) : Pairs :=
  let xs := shared t u
  joinPairs t u (stamp t xs) (stamp u xs)

private theorem select_exact {t : Table} {ns : Names} {key w : Word} :
    w ∈ select key (stamp t ns) ↔ w ∈ t.2 ∧ signature t ns w = key := by
  constructor
  · intro used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨kept,eq⟩ := List.mem_filter.mp hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp kept
    exact ⟨hw,beq_iff_eq.mp eq⟩
  · rintro ⟨used,eq⟩
    exact List.mem_map.mpr ⟨(signature t ns w,w),List.mem_filter.mpr
      ⟨List.mem_map_of_mem used,beq_iff_eq.mpr eq⟩,rfl⟩

theorem cells_source {t u : Table} {w z : Word} (used : (w,z) ∈ cells t u) :
    w ∈ t.2 ∧ z ∈ u.2 ∧ ScopeConsistency.agrees t u w z = true := by
  obtain ⟨key,_,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨hl,hr⟩ := fiber_source seen
  obtain ⟨wl,left⟩ := select_exact.mp hl
  obtain ⟨zr,right⟩ := select_exact.mp hr
  exact ⟨wl,zr,(ScopePairLift.agrees_signatures ..).mpr (left.trans right.symm)⟩

def sample (t u : Table) : Table := (names t u,(cells t u).map (fun (w,z) => mergeWord t u w z))

theorem sample_sub {t u : Table} : (sample t u).2 ⊆ (ScopePairLift.fuse t u).2 := by
  intro joined used
  obtain ⟨⟨w,z⟩,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨wl,zr,compatible⟩ := cells_source seen
  exact List.mem_flatMap.mpr ⟨w,wl,List.mem_map_of_mem (List.mem_filter.mpr ⟨zr,compatible⟩)⟩

private theorem lifted_pair (t u : Table) (w z : Word) {k : Nat} (hk : k ∈ columns (names t u)) :
    value (columns (names t u)) (liftWord (names t u) (coordinates (names t u)) (mergeWord t u w z)) k =
      feature t (value t.1 w) (value u.1 z) k :=
  (TableHull.value_exact _ _ hk).trans (feature_column t u w z hk)

theorem sample_spans_pair (t u : Table) {w z : Word} (wl : w ∈ t.2) (zr : z ∈ u.2)
    (compatible : ScopeConsistency.agrees t u w z = true) :
    AffineReads (expand (sample t u)) (feature t (value t.1 w) (value u.1 z)) := by
  let key := signature t (shared t u) w
  let left := stamp t (shared t u)
  let right := stamp u (shared t u)
  have seen : key ∈ (left.map Prod.fst).dedup := List.mem_dedup.mpr
    (List.mem_map.mpr ⟨(key,w),List.mem_map_of_mem wl,rfl⟩)
  apply fiber_spans t u _ rfl (select key left) (select key right)
  · rintro ⟨a,b⟩ src
    have inside : (a,b) ∈ cells t u := List.mem_flatMap.mpr ⟨key,seen,src⟩
    have joined : mergeWord t u a b ∈ (sample t u).2 := List.mem_map_of_mem inside
    have ag := ScopeAffineSamples.row_affine
      (t := expand (sample t u)) (List.mem_map_of_mem joined)
    exact (ScopeAffineSamples.affineReads_congr (t := expand (sample t u))
      (fun _ hk => lifted_pair t u a b hk)).mp ag
  · exact select_exact.mpr ⟨wl,rfl⟩
  · exact select_exact.mpr ⟨zr,((ScopePairLift.agrees_signatures ..).mp compatible).symm⟩

theorem sampled_quadratic_hull (t u : Table) (m : Point) :
    AffineReads (expand (sample t u)) m ↔ AffineReads (expand (ScopePairLift.fuse t u)) m := by
  constructor
  · exact ScopeAffineSamples.hull_mono (t := expand (sample t u)) (u := expand (ScopePairLift.fuse t u)) rfl (fun _ hw => by
      obtain ⟨w,used,rfl⟩ := List.mem_map.mp hw
      exact ScopeAffineSamples.row_affine (List.mem_map_of_mem (sample_sub used)))
  · apply ScopeAffineSamples.hull_mono (t := expand (ScopePairLift.fuse t u)) (u := expand (sample t u)) rfl
    intro word used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,hw,row⟩ := List.mem_flatMap.mp hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp row
    obtain ⟨zr,ag⟩ := List.mem_filter.mp hz
    exact (ScopeAffineSamples.affineReads_congr (t := expand (sample t u))
      (fun _ hk => (lifted_pair t u w z hk).symm)).mp (sample_spans_pair t u hw zr ag)

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
