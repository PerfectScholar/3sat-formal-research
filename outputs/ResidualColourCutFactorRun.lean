import ResidualColourCutFactor

namespace CanonicalResidual.ColourApexFold.CutFactor

abbrev Pieces := List (List Nat)

def prepare (g : Graph) : Graph := induce g g.1.dedup

theorem prepare_exact (g : Graph) : Colourable (prepare g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,fit⟩
    exact ⟨paint,fun x hx y hy edge => fit x (List.mem_dedup.mpr hx) y (List.mem_dedup.mpr hy)
      ((induced_adjacent (g := g) (List.mem_dedup.mpr hx) (List.mem_dedup.mpr hy)).trans edge)⟩
  · rintro ⟨paint,fit⟩
    exact ⟨paint,restrict_proper fit (fun _ h => List.mem_dedup.mp h)⟩

def expand (g : Graph) (xs : List Nat) : Pieces :=
  let region := induce g xs
  match locate region with
  | none => [xs]
  | some cut => [left region cut,right region cut]

def sweep (g : Graph) (pieces : Pieces) : Pieces := pieces.flatMap (expand g)

def run (g : Graph) : Pieces := (sweep g)^[g.1.length+1] [g.1]

def factor (g : Graph) : Pieces := run (prepare g)

def Fits (g : Graph) (pieces : Pieces) : Prop :=
  ∀ xs ∈ pieces,Colourable (induce g xs) 3

theorem expand_exact (g : Graph) (xs : List Nat) :
    Fits g (expand g xs) ↔ Colourable (induce g xs) 3 := by
  let region := induce g xs
  cases h : locate (induce g xs) with
  | none => simp [expand,h,Fits]
  | some cut =>
    have peels : Colourable (induce g (left region cut)) 3 ∧ Colourable (induce g (right region cut)) 3 ↔
        Colourable region 3 := by
      rw [← OnePortPeel.induce_twice ((left_sublist region cut).subset),
        ← OnePortPeel.induce_twice ((right_sublist region cut).subset)]
      exact split_exact (locate_valid h)
    simpa [expand,h,Fits,region] using peels

theorem sweep_exact (g : Graph) (pieces : Pieces) : Fits g (sweep g pieces) ↔ Fits g pieces := by
  constructor
  · intro fit xs used
    exact (expand_exact g xs).mp (fun r inside => fit r (List.mem_flatMap.mpr ⟨xs,used,inside⟩))
  · intro fit r used
    obtain ⟨xs,there,inside⟩ := List.mem_flatMap.mp used
    exact (expand_exact g xs).mpr (fit xs there) r inside

theorem run_exact {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    Fits g (run g) ↔ Colourable g 3 := by
  have unchanged (n : Nat) : Fits g ((sweep g)^[n] [g.1]) ↔ Fits g [g.1] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (sweep_exact _ _).trans ih
  exact (unchanged _).trans (by simp [Fits, OnePortPeel.induce_self scope])

theorem factor_exact (g : Graph) : Fits (prepare g) (factor g) ↔ Colourable g 3 :=
  (run_exact (OnePortPeel.induced_scope _ _)).trans (prepare_exact g)

theorem expand_sublist {g : Graph} {xs ys : List Nat} (uses : ys ∈ expand g xs) : ys.Sublist xs := by
  let region := induce g xs
  cases h : locate (induce g xs) with
  | none =>
    have eq : ys = xs := by simpa [expand,region,h] using uses
    exact eq ▸ List.Sublist.refl _
  | some cut =>
    have eq : ys = left region cut ∨ ys = right region cut := by simpa [expand,region,h] using uses
    rcases eq with rfl | rfl
    · exact left_sublist ..
    · exact right_sublist ..

theorem sweep_sublist {g : Graph} {ps : Pieces} {ys : List Nat} (used : ys ∈ sweep g ps) :
    ∃ xs ∈ ps,ys.Sublist xs := by
  obtain ⟨xs,listed,inChild⟩ := List.mem_flatMap.mp used
  exact ⟨xs,listed,expand_sublist inChild⟩

theorem iterate_sublist (g : Graph) (n : Nat) {ys : List Nat} (used : ys ∈ (sweep g)^[n] [g.1]) :
    ys.Sublist g.1 := by
  induction n generalizing ys with
  | zero =>
    have eq : ys = g.1 := List.mem_singleton.mp used
    exact eq ▸ List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at used
    obtain ⟨xs,listed,sub⟩ := sweep_sublist used
    exact sub.trans (ih listed)

def weight (xs : List Nat) : Nat := max 1 (xs.length-1)

def mass (ps : Pieces) : Nat := (ps.map weight).sum

theorem expand_mass {g : Graph} {xs : List Nat} (distinct : xs.Nodup) :
    mass (expand g xs) = weight xs := by
  let region := induce g xs
  cases h : locate (induce g xs) with
  | none => simp [expand,h,mass]
  | some cut =>
    have valid := locate_valid h
    have sum := sizes_sum (g := region) distinct valid
    have both := sizes_two valid
    dsimp only [region] at both sum
    change (left (induce g xs) cut).length + (right (induce g xs) cut).length = xs.length+1 at sum
    simp only [expand,h,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,weight]
    omega

theorem sweep_mass {g : Graph} {ps : Pieces} (distinct : ∀ xs ∈ ps,xs.Nodup) :
    mass (sweep g ps) = mass ps := by
  induction ps with
  | nil => rfl
  | cons xs rest ih =>
    have first := expand_mass (g := g) (distinct xs (List.mem_cons_self ..))
    have tail := ih (fun r used => distinct r (List.mem_cons_of_mem _ used))
    simpa only [mass,sweep,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using
      congrArg₂ (· + ·) first tail

theorem length_le_mass (ps : Pieces) : ps.length ≤ mass ps := by
  induction ps with
  | nil => simp [mass]
  | cons xs rest ih =>
    change rest.length+1 ≤ weight xs + mass rest
    have one : 1 ≤ weight xs := le_max_left ..
    omega

theorem iterate_mass {g : Graph} (distinct : g.1.Nodup) (n : Nat) :
    mass ((sweep g)^[n] [g.1]) = weight g.1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [sweep_mass (fun _ used => (iterate_sublist g n used).nodup distinct)]
    exact ih

theorem iterate_piece_count {g : Graph} (distinct : g.1.Nodup) (n : Nat) :
    ((sweep g)^[n] [g.1]).length ≤ weight g.1 :=
  (length_le_mass _).trans (le_of_eq (iterate_mass distinct n))

theorem sweep_progress (g : Graph) (ps : Pieces) :
    (sweep g ps).length ≥ ps.length ∧
    ((sweep g ps).length = ps.length → ∀ xs ∈ ps, locate (induce g xs) = none) := by
  induction ps with
  | nil => simp [sweep]
  | cons head rest ih =>
    have lengthStep : (sweep g (head::rest)).length = (expand g head).length + (sweep g rest).length := by
      simp [sweep]
    rw [lengthStep,List.length_cons]
    cases h : locate (induce g head) with
    | none =>
      have one : (expand g head).length = 1 := by simp [expand,h]
      rw [one]
      refine ⟨by have := ih.1; omega,fun equal xs used => ?_⟩
      rcases List.mem_cons.mp used with rfl | restMem
      · exact h
      · exact ih.2 (by omega) xs restMem
    | some cut =>
      have two : (expand g head).length = 2 := by simp [expand,h]
      rw [two]
      have lower := ih.1
      refine ⟨by omega,fun equal => ?_⟩
      omega

private theorem fixed_of_locate_none {g : Graph} {ps : Pieces}
    (done : ∀ xs ∈ ps,locate (induce g xs) = none) : sweep g ps = ps := by
  induction ps with
  | nil => rfl
  | cons xs rest ih =>
    have first := done xs (List.mem_cons_self ..)
    have tail := ih (fun y used => done y (List.mem_cons_of_mem _ used))
    simpa [sweep,expand,first] using congrArg (xs :: ·) tail

theorem run_fixed {g : Graph} (distinct : g.1.Nodup) :
    sweep g (run g) = run g := by
  let f := sweep g
  let start := [g.1]
  have getLimit (n : Nat) : (f^[n] start).length ≤ weight g.1 := iterate_piece_count distinct n
  have gain (n : Nat) : (f^[n] start).length ≥ n+1 ∨ f (f^[n] start) = f^[n] start := by
    induction n with
    | zero => exact .inl (by rfl)
    | succ n ih =>
      rcases ih with grows | same
      · rw [Function.iterate_succ_apply']
        by_cases eq : f (f^[n] start) = f^[n] start
        · exact .inr (by rw [eq,eq])
        · have info := sweep_progress g (f^[n] start)
          have changed : (f (f^[n] start)).length ≠ (f^[n] start).length :=
            fun equal => eq (fixed_of_locate_none (info.2 equal))
          have le : (f (f^[n] start)).length ≥ (f^[n] start).length := info.1
          exact .inl (by omega)
      · rw [Function.iterate_succ_apply',same]
        exact .inr same
  rcases gain (g.1.length+1) with impossible | fixed
  · have limit := getLimit (g.1.length+1)
    unfold weight at limit
    omega
  · exact fixed

theorem run_exhausts {g : Graph} (distinct : g.1.Nodup) {xs : List Nat}
    (present : xs ∈ run g) : locate (induce g xs) = none :=
  (sweep_progress g (run g)).2 (congrArg List.length (run_fixed distinct)) xs present

end CanonicalResidual.ColourApexFold.CutFactor
