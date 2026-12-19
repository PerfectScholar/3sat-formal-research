import ResidualColourNeighbourhoodCriticalBarrier

namespace CanonicalResidual.ColourCyclicCover

open ColourApexFold (Graph Edge Colourable adjacent adjacent_iff adjacent_symm)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles (LargeDegree)

set_option maxRecDepth 14000
set_option maxHeartbeats 1050000

abbrev Sheet := Fin 3

def code (v : Nat) (i : Sheet) : Nat := 3*v+i.val
def base (u : Nat) : Nat := u/3
def sheet (u : Nat) : Sheet := ⟨u%3,Nat.mod_lt _ (by decide)⟩

@[simp] theorem base_code (v : Nat) (i : Sheet) : base (code v i) = v := by
  have bound := i.isLt
  unfold base code
  omega

@[simp] theorem sheet_code (v : Nat) (i : Sheet) : sheet (code v i) = i := by
  apply Fin.ext
  have bound := i.isLt
  change (3*v+i.val)%3 = i.val
  omega

@[simp] theorem code_base_sheet (u : Nat) : code (base u) (sheet u) = u := by
  change 3*(u/3)+u%3 = u
  have h := Nat.mod_add_div u 3
  omega

def offset (u v : Nat) : Sheet := if u < v then 1 else 2

private theorem offset_reverse {u v : Nat} (different : u ≠ v) (i : Sheet) :
    (i+offset u v)+offset v u = i := by
  rcases lt_or_gt_of_ne different with first | second
  · have h : ¬ v < u := Nat.not_lt_of_ge first.le
    simp [offset,first,h,add_assoc,show (1:Sheet)+2=0 by decide]
  · have h : ¬ u < v := Nat.not_lt_of_ge second.le
    simp [offset,second,h,add_assoc,show (2:Sheet)+1=0 by decide]

private def layers : List Sheet := [0,1,2]

private theorem in_layers (i : Sheet) : i ∈ layers := by
  fin_cases i <;> decide

/-- Orient shifts by the ordered vertex names, so an edge listed in both directions lifts only once geometrically. -/
def lift (g : Graph) : Graph :=
  (g.1.flatMap (fun v => layers.map (code v)),
    g.2.flatMap (fun e => layers.map (fun i => (code e.1 i,code e.2 (i+offset e.1 e.2)))))

theorem vertex_code_iff {g : Graph} {v : Nat} {i : Sheet} : code v i ∈ (lift g).1 ↔ v ∈ g.1 := by
  constructor
  · intro h
    obtain ⟨u,used,fromLayer⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp fromLayer
    have same : u = v := by simpa only [base_code] using congrArg base eq
    exact same ▸ used
  · intro live
    exact List.mem_flatMap.mpr ⟨v,live,List.mem_map_of_mem (in_layers i)⟩

theorem vertex_iff {g : Graph} {x : Nat} : x ∈ (lift g).1 ↔ base x ∈ g.1 := by
  simpa only [code_base_sheet] using (vertex_code_iff (g := g) (v := base x) (i := sheet x))

private theorem stored_code_iff {g : Graph} {u v : Nat} {i j : Sheet} :
    (code u i,code v j) ∈ (lift g).2 ↔ (u,v) ∈ g.2 ∧ j = i+offset u v := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,used,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp hit
    obtain rfl : a = u := by simpa only [base_code] using congrArg (fun p : Edge => base p.1) eq
    obtain rfl : b = v := by simpa only [base_code] using congrArg (fun p : Edge => base p.2) eq
    obtain rfl : k = i := by simpa only [sheet_code] using congrArg (fun p : Edge => sheet p.1) eq
    exact ⟨used,by simpa only [sheet_code] using (congrArg (fun p : Edge => sheet p.2) eq).symm⟩
  · rintro ⟨used,rfl⟩
    exact List.mem_flatMap.mpr ⟨(u,v),used,List.mem_map_of_mem (in_layers i)⟩

theorem stored_projects {g : Graph} {x y : Nat} (h : (x,y) ∈ (lift g).2) : (base x,base y) ∈ g.2 := by
  have coded : (code (base x) (sheet x),code (base y) (sheet y)) ∈ (lift g).2 := by simpa
  exact (stored_code_iff.mp coded).1

theorem adjacency_code_iff {g : Graph} (loopless : Loopless g) {u v : Nat} {i j : Sheet} :
    adjacent (lift g) (code u i) (code v j) = true ↔ adjacent g u v = true ∧ j = i+offset u v := by
  constructor
  · intro lifted
    rcases adjacent_iff.mp lifted with forward | reverse
    · obtain ⟨used,phase⟩ := stored_code_iff.mp forward
      exact ⟨adjacent_iff.mpr (.inl used),phase⟩
    · obtain ⟨used,phase⟩ := stored_code_iff.mp reverse
      have diff : v ≠ u := loopless (v,u) used
      exact ⟨adjacent_iff.mpr (.inr used),by rw [phase,offset_reverse diff]⟩
  · rintro ⟨seen,phase⟩
    apply adjacent_iff.mpr
    rcases adjacent_iff.mp seen with forward | reverse
    · exact Or.inl (stored_code_iff.mpr ⟨forward,phase⟩)
    · have diff : u ≠ v := (loopless (v,u) reverse).symm
      exact Or.inr (stored_code_iff.mpr ⟨reverse,by rw [phase,offset_reverse diff]⟩)

theorem adjacency_iff {g : Graph} (loopless : Loopless g) (x y : Nat) :
    adjacent (lift g) x y = true ↔ adjacent g (base x) (base y) = true ∧
      sheet y = sheet x+offset (base x) (base y) := by
  simpa only [code_base_sheet] using (adjacency_code_iff loopless
    (u := base x) (v := base y) (i := sheet x) (j := sheet y))

theorem adjacency_projects {g : Graph} {x y : Nat} (h : adjacent (lift g) x y = true) :
    adjacent g (base x) (base y) = true :=
  adjacent_iff.mpr ((adjacent_iff.mp h).imp stored_projects stored_projects)

theorem lift_scoped {g : Graph} (scope : Scoped g) : Scoped (lift g) := by
  rintro ⟨x,y⟩ used
  have live := scope (base x,base y) (stored_projects used)
  exact ⟨vertex_iff.mpr live.1,vertex_iff.mpr live.2⟩

theorem lift_loopless {g : Graph} (loopless : Loopless g) : Loopless (lift g) := by
  rintro ⟨x,y⟩ used same
  exact loopless (base x,base y) (stored_projects used) (congrArg base same)

theorem vertices_nodup {g : Graph} (unique : g.1.Nodup) : (lift g).1.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro v _
    have distinct : layers.Nodup := by decide
    exact distinct.map (fun i j same => by simpa using congrArg sheet same)
  · apply unique.imp_of_mem
    intro u v _ _ apart
    apply List.disjoint_left.mpr
    intro x first second
    obtain ⟨i,_,ei⟩ := List.mem_map.mp first
    obtain ⟨j,_,ej⟩ := List.mem_map.mp second
    have ea : u = base x := by simpa only [base_code] using congrArg base ei
    have eb : v = base x := by simpa only [base_code] using congrArg base ej
    exact apart (ea.trans eb.symm)

theorem local_injective {g : Graph} (loopless : Loopless g) {x y z : Nat}
    (xy : adjacent (lift g) x y = true) (xz : adjacent (lift g) x z = true) (same : base y = base z) : y = z := by
  have j := ((adjacency_iff loopless x y).mp xy).2
  have k := ((adjacency_iff loopless x z).mp xz).2
  rw [← same] at k
  exact (code_base_sheet y).symm.trans ((congrArg₂ code same (j.trans k.symm)).trans (code_base_sheet z))

theorem lift_colourable {g : Graph} (loopless : Loopless g) : Colourable (lift g) 3 := by
  refine ⟨sheet,?_⟩
  intro x _ y _ link same
  have phase := ((adjacency_iff loopless x y).mp link).2
  have zero : offset (base x) (base y) = 0 := by
    exact add_left_cancel (show sheet x+offset (base x) (base y) = sheet x+0 by simpa using (same.trans phase).symm)
  by_cases order : base x < base y <;> simp [offset,order] at zero

private theorem offset_rotate (i j shift : Sheet) (equality : j = i+shift) (turn : Sheet) :
    j+turn = (i+turn)+shift := by rw [equality,add_right_comm]

def rotate (turn : Sheet) (x : Nat) : Nat := code (base x) (sheet x+turn)

@[simp] theorem rotate_code (turn : Sheet) (u : Nat) (i : Sheet) : rotate turn (code u i) = code u (i+turn) := by
  simp [rotate]

theorem walk_rotate {g : Graph} (loopless : Loopless g) {x y : Nat} (walk : Merge.Walk (lift g).2 x y) (turn : Sheet) :
    Merge.Walk (lift g).2 (rotate turn x) (rotate turn y) := by
  induction walk with
  | refl => exact .refl
  | @tail a b _ step ih =>
    have phase := (adjacency_iff loopless a b).mp (adjacent_iff.mpr step)
    have shifted : adjacent (lift g) (rotate turn a) (rotate turn b) = true :=
      adjacency_code_iff loopless |>.mpr ⟨phase.1,offset_rotate _ _ _ phase.2 turn⟩
    exact ih.tail (adjacent_iff.mp shifted)

theorem walk_lifts {g : Graph} (loopless : Loopless g) {u v : Nat} (w : Merge.Walk g.2 u v) (i : Sheet) :
    ∃ j : Sheet, Merge.Walk (lift g).2 (code u i) (code v j) := by
  induction w with
  | refl => exact ⟨i,.refl⟩
  | @tail a b _ edge ih =>
    obtain ⟨j,prior⟩ := ih
    have h := (adjacency_code_iff loopless (u := a) (v := b) (i := j) (j := j+offset a b)).mpr
      ⟨adjacent_iff.mpr edge,rfl⟩
    exact ⟨j+offset a b,prior.tail (adjacent_iff.mp h)⟩

theorem lift_large_degree {g : Graph} {cap : Nat} (loopless : Loopless g)
    (degree : LargeDegree g cap) : LargeDegree (lift g) cap := by
  intro x live
  let u := base x
  let i := sheet x
  let name (v : Nat) := code v (i+offset u v)
  have injective : Function.Injective name := fun _ _ eq => by simpa [name] using congrArg base eq
  have contained : (neighbours g u).map name ⊆ neighbours (lift g) x := by
    intro y used
    obtain ⟨v,connected,rfl⟩ := List.mem_map.mp used
    obtain ⟨vLive,apart,edge⟩ := mem_neighbours.mp connected
    have near := (adjacency_code_iff loopless (u := u) (v := v) (i := i)).mpr ⟨edge,rfl⟩
    refine mem_neighbours.mpr ⟨vertex_code_iff.mpr vLive,?_,?_⟩
    · intro same
      exact apart (by simpa [name,u] using congrArg base same)
    · simpa [name,u,i] using near
  have distinct : (neighbours g u).Nodup := (List.nodup_dedup _).filter _
  have comparison := List.Nodup.length_le_of_subset (distinct.map injective) contained
  exact (degree u (vertex_iff.mp live)).trans (by simpa only [List.length_map] using comparison)

end CanonicalResidual.ColourCyclicCover
