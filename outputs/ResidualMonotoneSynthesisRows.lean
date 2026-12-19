import ResidualMonotoneSynthesisChart

/-! The candidate enumeration contains every nonempty auxiliary support of total width three. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

theorem polarize_iff {xs : List Nat} {a : List (Nat × Bool)} :
    a ∈ polarize xs ↔ a.map Prod.fst = xs := by
  induction xs generalizing a with
  | nil => cases a <;> simp [polarize]
  | cons x xs ih =>
    constructor
    · intro ht
      obtain ⟨b,_,rest⟩ := List.mem_flatMap.mp ht
      obtain ⟨tail,inside,rfl⟩ := List.mem_map.mp rest
      simp [(ih.mp inside)]
    · intro ext
      rcases a with _ | ⟨⟨v,b⟩,tail⟩
      · simp at ext
      · obtain ⟨eq,rest⟩ := List.cons.inj ext
        change v = x at eq
        subst v
        exact List.mem_flatMap.mpr ⟨b,by cases b <;> decide,List.mem_map_of_mem (ih.mpr rest)⟩

theorem combinations_iff {α : Type} {n : Nat} {u v : List α} :
    u ∈ combinations n v ↔ u.Sublist v ∧ u.length = n := by
  simp [combinations]

theorem rows_iff {k : Nat} {side : Bool} {r : Row} : r ∈ rows k side ↔
    r.exterior.Sublist (positions side) ∧
    (r.interior.map Prod.fst).Sublist (List.range k) ∧
    0 < r.interior.length ∧ r.exterior.length + r.interior.length ≤ 3 := by
  constructor
  · intro present
    obtain ⟨n,nBound,outerRows⟩ := List.mem_flatMap.mp present
    obtain ⟨p,inComb,innerSizes⟩ := List.mem_flatMap.mp outerRows
    obtain ⟨m,mBound,innerRows⟩ := List.mem_flatMap.mp innerSizes
    obtain ⟨u,innerComb,atSigns⟩ := List.mem_flatMap.mp innerRows
    obtain ⟨a,signed,rfl⟩ := List.mem_map.mp atSigns
    obtain ⟨ext,extLength⟩ := combinations_iff.mp inComb
    obtain ⟨int,intLength⟩ := combinations_iff.mp innerComb
    have names := polarize_iff.mp signed
    have size : a.length = m+1 := by simpa only [List.length_map] using (congrArg List.length names).trans intLength
    have h₁ := List.mem_range.mp nBound
    have h₂ := List.mem_range.mp mBound
    change p.Sublist _ ∧ (a.map Prod.fst).Sublist _ ∧ 0 < a.length ∧ p.length + a.length ≤ 3
    exact ⟨ext,names.symm ▸ int,by omega,by omega⟩
  · rintro ⟨ext,int,nonempty,limit⟩
    let n := r.exterior.length
    let m := r.interior.length - 1
    have size : r.interior.length = m+1 := by dsimp [m]; omega
    refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by dsimp [n]; omega),?_⟩
    refine List.mem_flatMap.mpr ⟨r.exterior,combinations_iff.mpr ⟨ext,rfl⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by dsimp [n]; omega),?_⟩
    refine List.mem_flatMap.mpr ⟨r.interior.map Prod.fst,combinations_iff.mpr ⟨int,by simpa only [List.length_map] using size⟩,?_⟩
    exact List.mem_map.mpr ⟨r.interior,polarize_iff.mpr rfl,by cases r; rfl⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis
