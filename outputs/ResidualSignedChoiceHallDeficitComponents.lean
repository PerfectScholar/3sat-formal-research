import ResidualSignedChoiceHallPairedDemand

/-! Separate signed allocation tasks along the support of both options before choosing signs. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents

variable {I K : Type*} [DecidableEq I] [DecidableEq K]

def support (opts : I → Bool → Finset K) (keys : Finset I) : Finset K :=
  keys.biUnion (alternatives opts)

def part (required : Finset K) (opts : I → Bool → Finset K) (keys : Finset I) : Prop :=
  Feasible (required ∩ support opts keys) (fun (i : keys) => opts i.val)

def supportApart (opts : I → Bool → Finset K) (left right : Finset I) : Prop :=
  Disjoint left right ∧ Disjoint (support opts left) (support opts right)

omit [DecidableEq I] in
theorem mem_support {opts : I → Bool → Finset K} {keys : Finset I} {k : K} :
    k ∈ support opts keys ↔ ∃ i ∈ keys, ∃ b, k ∈ opts i b := by
  constructor
  · intro hit
    obtain ⟨i,inKeys,used⟩ := Finset.mem_biUnion.mp hit
    rcases Finset.mem_union.mp used with off | on
    · exact ⟨i,inKeys,false,off⟩
    · exact ⟨i,inKeys,true,on⟩
  · rintro ⟨i,inKeys,b,used⟩
    refine Finset.mem_biUnion.mpr ⟨i,inKeys,?_⟩
    cases b
    · exact Finset.mem_union.mpr (Or.inl used)
    · exact Finset.mem_union.mpr (Or.inr used)

theorem support_union (opts : I → Bool → Finset K) (left right : Finset I) :
    support opts (left ∪ right) = support opts left ∪ support opts right := by
  ext k
  simp only [mem_support,Finset.mem_union]
  constructor
  · rintro ⟨i,(hl | hr),b,hit⟩
    · exact Or.inl ⟨i,hl,b,hit⟩
    · exact Or.inr ⟨i,hr,b,hit⟩
  · rintro (⟨i,hl,b,hit⟩ | ⟨i,hr,b,hit⟩)
    · exact ⟨i,Or.inl hl,b,hit⟩
    · exact ⟨i,Or.inr hr,b,hit⟩

theorem part_union_exact {required : Finset K} {opts : I → Bool → Finset K} {left right : Finset I}
    (apart : supportApart opts left right) :
    part required opts (left ∪ right) ↔ part required opts left ∧ part required opts right := by
  classical
  constructor
  · intro both
    have restrict {ours theirs : Finset I} (inside : ours ⊆ left ∪ right)
        (outside : ∀ i ∈ left ∪ right, i ∉ ours → i ∈ theirs)
        (separate : Disjoint (support opts ours) (support opts theirs)) : part required opts ours := by
      obtain ⟨sign,pick,one,valid,covers⟩ := both
      let into (i : ours) : ↥(left ∪ right) := ⟨i.val,inside i.property⟩
      refine ⟨sign ∘ into,pick ∘ into,fun x y eq => Subtype.ext (congrArg (fun z => z.val) (one eq)),
        fun i => valid (into i),fun k hit => ?_⟩
      obtain ⟨inR,inOurs⟩ := Finset.mem_inter.mp hit
      obtain ⟨i,used⟩ := covers k (Finset.mem_inter.mpr ⟨inR,mem_support.mpr
        (let ⟨j,here,b,touch⟩ := mem_support.mp inOurs
         ⟨j,inside here,b,touch⟩)⟩)
      have inOurs' : i.val ∈ ours := by
        by_contra absent
        exact (Finset.disjoint_left.mp separate) inOurs
          (mem_support.mpr ⟨i.val,outside _ i.property absent,sign i,used⟩)
      exact ⟨⟨i.val,inOurs'⟩,used⟩
    exact ⟨restrict Finset.subset_union_left
      (fun i inBoth absent => (Finset.mem_union.mp inBoth).resolve_left absent) apart.2,
      restrict Finset.subset_union_right
      (fun i inBoth absent => (Finset.mem_union.mp inBoth).resolve_right absent) apart.2.symm⟩
  · rintro ⟨⟨sl,pl,il,vl,cl⟩,⟨sr,pr,ir,vr,cr⟩⟩
    let rhs (i : ↥(left ∪ right)) (notLeft : i.val ∉ left) : right :=
      ⟨i.val,(Finset.mem_union.mp i.property).resolve_left notLeft⟩
    let sign (i : ↥(left ∪ right)) := if inLeft : i.val ∈ left then sl ⟨i.val,inLeft⟩ else sr (rhs i inLeft)
    let pick (i : ↥(left ∪ right)) := if inLeft : i.val ∈ left then pl ⟨i.val,inLeft⟩ else pr (rhs i inLeft)
    have legal (i : ↥(left ∪ right)) : pick i ∈ opts i.val (sign i) := by
      by_cases leftward : i.val ∈ left
      · simpa [pick,sign,leftward] using vl ⟨i.val,leftward⟩
      · simpa [pick,sign,leftward] using vr (rhs i leftward)
    have cross (i : left) (j : right) : pl i ≠ pr j := by
      intro same
      exact (Finset.disjoint_left.mp apart.2) (mem_support.mpr ⟨i.val,i.property,sl i,vl i⟩)
        (same.symm ▸ mem_support.mpr ⟨j.val,j.property,sr j,vr j⟩)
    refine ⟨sign,pick,?_,legal,?_⟩
    · intro i j same
      by_cases hi : i.val ∈ left <;> by_cases hj : j.val ∈ left
      · exact Subtype.ext (congrArg (fun z : left => z.val) (il (by simpa [pick,hi,hj] using same)))
      · exact (cross ⟨i.val,hi⟩ (rhs j hj) (by simpa [pick,hi,hj] using same)).elim
      · exact (cross ⟨j.val,hj⟩ (rhs i hi) (by simpa [pick,hi,hj] using same.symm)).elim
      · exact Subtype.ext (congrArg (fun z : right => z.val) (ir (by simpa [pick,hi,hj] using same)))
    · intro k hit
      obtain ⟨needed,scope⟩ := Finset.mem_inter.mp hit
      rw [support_union] at scope
      rcases Finset.mem_union.mp scope with covered | covered
      · obtain ⟨i,used⟩ := cl k (Finset.mem_inter.mpr ⟨needed,covered⟩)
        exact ⟨⟨i.val,Finset.mem_union_left _ i.property⟩,by simpa [sign,i.property] using used⟩
      · obtain ⟨i,used⟩ := cr k (Finset.mem_inter.mpr ⟨needed,covered⟩)
        have off : i.val ∉ left := fun h => (Finset.disjoint_left.mp apart.1) h i.property
        exact ⟨⟨i.val,Finset.mem_union_right _ i.property⟩,by simpa [sign,off,rhs] using used⟩

theorem blocks_exact {required : Finset K} {opts : I → Bool → Finset K} (blocks : List (Finset I))
    (apart : blocks.Pairwise (supportApart opts)) :
    part required opts (blocks.foldr (· ∪ ·) ∅) ↔ ∀ keys ∈ blocks, part required opts keys := by
  classical
  have gather {tail : List (Finset I)} {i : I} :
      i ∈ tail.foldr (· ∪ ·) ∅ ↔ ∃ keys ∈ tail, i ∈ keys := by
    induction tail with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons,Finset.mem_union,ih,List.mem_cons]
      constructor
      · rintro (found | ⟨keys,member,has⟩)
        · exact ⟨a,Or.inl rfl,found⟩
        · exact ⟨keys,Or.inr member,has⟩
      · rintro ⟨keys,(rfl | member),has⟩
        · exact Or.inl has
        · exact Or.inr ⟨keys,member,has⟩
  induction blocks with
  | nil =>
    refine ⟨by simp,fun _ => ⟨fun _ => false,fun i => False.elim (Finset.notMem_empty i.val i.property),?_,?_,?_⟩⟩
    · intro i
      exact (Finset.notMem_empty i.val i.property).elim
    · intro i
      exact (Finset.notMem_empty i.val i.property).elim
    · intro k hit
      obtain ⟨i,absurd,_,_⟩ := mem_support.mp (Finset.mem_inter.mp hit).2
      exact (Finset.notMem_empty i absurd).elim
  | cons head tail ih =>
    obtain ⟨split,remaining⟩ := List.pairwise_cons.mp apart
    have separates : supportApart opts head (tail.foldr (· ∪ ·) ∅) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro i one rest
        obtain ⟨keys,there,active⟩ := gather.mp rest
        exact (Finset.disjoint_left.mp (split keys there).1) one active
      · apply Finset.disjoint_left.mpr
        intro k one rest
        obtain ⟨i,active,b,used⟩ := mem_support.mp rest
        obtain ⟨keys,there,known⟩ := gather.mp active
        exact (Finset.disjoint_left.mp (split keys there).2) one (mem_support.mpr ⟨i,known,b,used⟩)
    rw [List.foldr_cons,part_union_exact separates]
    exact ⟨fun ⟨first,rest⟩ keys there => by
      rcases List.mem_cons.mp there with rfl | late
      · exact first
      · exact (ih remaining).mp rest keys late,
      fun all => ⟨all head List.mem_cons_self,(ih remaining).mpr
        (fun keys there => all keys (List.mem_cons_of_mem _ there))⟩⟩

omit [DecidableEq I] [DecidableEq K] in
theorem feasible_reindex {J : Type*} (e : I ≃ J) (required : Finset K)
    (opts : J → Bool → Finset K) : Feasible required (fun i => opts (e i)) ↔ Feasible required opts := by
  constructor
  · rintro ⟨sign,pick,inj,allowed,covered⟩
    refine ⟨sign ∘ e.symm,pick ∘ e.symm,inj.comp e.symm.injective,fun j => ?_,fun k hit => ?_⟩
    · simpa using allowed (e.symm j)
    · obtain ⟨i,used⟩ := covered k hit
      exact ⟨e i,by simpa using used⟩
  · rintro ⟨sign,pick,inj,allowed,covered⟩
    refine ⟨sign ∘ e,pick ∘ e,inj.comp e.injective,fun i => allowed (e i),fun k hit => ?_⟩
    obtain ⟨j,used⟩ := covered k hit
    exact ⟨e.symm j,by simpa using used⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents
