import ResidualSignedChoiceHallDeficitComponents
import ResidualSignedChoiceHallPairDeficitNative
import ResidualChoiceBundleComponentsNative

/-! Discover all independent support components, then decide each supported component once. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents

open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family)
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components components_perm components_separated resources)
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color)
open PairSaturation (menu)

def tag (p : (List Nat × List Nat) × Nat) : Cell :=
  ((p.2,none),[(p.1.1 ++ p.1.2).map Sum.inl])

def cells (q : SignQuery) : Family := q.2.2.zipIdx.map tag

def split (q : SignQuery) : List Family := components (cells q)

def names (block : Family) : List Nat := block.map (fun p => p.1.1)

def keep (block : Family) (slots : List Nat) : List Nat :=
  slots.filter (fun k => (resources block).contains (.inl k))

def readPair (q : SignQuery) (c : Cell) : List Nat × List Nat := q.2.2.getD c.1.1 ([],[])

def subQuery (q : SignQuery) (block : Family) : SignQuery :=
  (keep block q.1,keep block q.2.1,block.map (readPair q))

def coverGate (q : SignQuery) : Bool := q.2.1.all (fun k => (resources (cells q)).contains (.inl k))

def localSolve (q : SignQuery) : Option Bool :=
  if PairSaturation.gate q then PairSaturation.solve q else PairSaturation.decideOne q

def settle (values : List (Option Bool)) : Option Bool :=
  if values.contains (some false) then some false else
    if values.all (· == some true) then some true else none

def run (q : SignQuery) : Option Bool :=
  if coverGate q then settle ((split q).map (fun block => localSolve (subQuery q block))) else some false

private def menus (q : SignQuery) (i : Nat) (b : Bool) : Finset Nat := (menu q (i,b)).toFinset

private theorem cell_read {q : SignQuery} {c : Cell} (found : c ∈ cells q) :
    c.2.flatten = ((menu q (c.1.1,false)) ++ (menu q (c.1.1,true))).map Sum.inl := by
  obtain ⟨p,inList,rfl⟩ := List.mem_map.mp found
  have loc := List.mem_zipIdx_iff_getElem?.mp inList
  simp [tag,menu,List.getD_eq_getElem?_getD,loc]

private theorem cells_names (q : SignQuery) : (names (cells q)).Nodup := by
  simpa only [names,cells,List.map_map,Function.comp_def,tag] using List.nodup_zipIdx_map_snd q.2.2

private theorem cells_name_scope (q : SignQuery) {i : Nat} : i ∈ names (cells q) ↔ i < q.2.2.length := by
  constructor
  · intro found
    obtain ⟨c,placed,rfl⟩ := List.mem_map.mp found
    obtain ⟨p,there,rfl⟩ := List.mem_map.mp placed
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp there)).1
  · intro inRange
    have atIndex : (q.2.2[i],i) ∈ q.2.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [inRange])
    exact List.mem_map.mpr ⟨tag (q.2.2[i],i),List.mem_map_of_mem atIndex,rfl⟩

private theorem scoped_block {q : SignQuery} {block : Family} (found : block ∈ split q) : block ⊆ cells q :=
  fun _ seen => (components_perm (cells q)).mem_iff.mp (List.mem_flatten.mpr ⟨block,found,seen⟩)

theorem block_support {q : SignQuery} {block : Family} (subset : block ⊆ cells q) {k : Nat} :
    Sum.inl k ∈ resources block ↔ k ∈ support (menus q) (names block).toFinset := by
  constructor
  · intro seen
    obtain ⟨c,inBlock,used⟩ := List.mem_flatMap.mp seen
    rw [cell_read (subset inBlock)] at used
    obtain ⟨v,offered,equal⟩ := List.mem_map.mp used
    have eq : v = k := Sum.inl.inj equal
    subst v
    refine mem_support.mpr ⟨c.1.1,List.mem_toFinset.mpr (List.mem_map_of_mem inBlock),?_⟩
    rcases List.mem_append.mp offered with lo | hi
    · exact ⟨false,List.mem_toFinset.mpr lo⟩
    · exact ⟨true,List.mem_toFinset.mpr hi⟩
  · intro seen
    obtain ⟨i,placed,b,offered⟩ := mem_support.mp seen
    obtain ⟨c,inBlock,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp placed)
    subst i
    refine List.mem_flatMap.mpr ⟨c,inBlock,?_⟩
    rw [cell_read (subset inBlock)]
    apply List.mem_map_of_mem
    cases b
    · exact List.mem_append_left _ (List.mem_toFinset.mp offered)
    · exact List.mem_append_right _ (List.mem_toFinset.mp offered)

private theorem keys_partition (blocks : List Family) (h : (names blocks.flatten).Nodup) :
    (∀ block ∈ blocks, (names block).Nodup) ∧
      blocks.Pairwise (fun a b => Disjoint (names a).toFinset (names b).toFinset) := by
  induction blocks with
  | nil => simp
  | cons a tail ih =>
    have distinct := List.nodup_append'.mp (by simpa only [names,List.flatten_cons,List.map_append] using h)
    obtain ⟨tailUnique,tailApart⟩ := ih distinct.2.1
    refine ⟨fun block used => ?_,List.pairwise_cons.mpr ⟨?_,tailApart⟩⟩
    · rcases List.mem_cons.mp used with rfl | late
      · exact distinct.1
      · exact tailUnique block late
    · intro block there
      apply Finset.disjoint_left.mpr
      intro i inA inBlock
      obtain ⟨c,inside,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inBlock)
      refine (List.disjoint_left.mp distinct.2.2) (List.mem_toFinset.mp inA) ?_
      exact List.mem_map.mpr ⟨c,List.mem_flatten.mpr ⟨block,there,inside⟩,eq⟩

private theorem split_keys (q : SignQuery) :
    (∀ block ∈ split q, (names block).Nodup) ∧
      (split q).Pairwise (fun a b => supportApart (menus q) (names a).toFinset (names b).toFinset) := by
  have unique : (names (split q).flatten).Nodup :=
    ((components_perm (cells q)).map (fun c : Cell => c.1.1)).nodup_iff.mpr (cells_names q)
  obtain ⟨blockUnique,keys⟩ := keys_partition (split q) unique
  have apart : (split q).Pairwise (fun a b => Disjoint
      (support (menus q) (names a).toFinset) (support (menus q) (names b).toFinset)) := by
    apply (components_separated (cells q)).imp_of_mem
    intro a b ha hb disj
    exact Finset.disjoint_left.mpr (fun _ one two => (List.disjoint_left.mp disj)
      ((block_support (scoped_block ha)).mpr one) ((block_support (scoped_block hb)).mpr two))
  exact ⟨blockUnique,keys.and apart⟩

private theorem keys_union (q : SignQuery) :
    ((split q).map (fun block => (names block).toFinset)).foldr (· ∪ ·) ∅ = (List.range q.2.2.length).toFinset := by
  have fold (blocks : List Family) :
      (blocks.map (fun block => (names block).toFinset)).foldr (· ∪ ·) ∅ = (names blocks.flatten).toFinset := by
    induction blocks with
    | nil => rfl
    | cons first rest ih =>
      rw [List.map_cons,List.foldr_cons,ih,List.flatten_cons]
      simp only [names,List.map_append,List.toFinset_append]
  rw [fold]
  ext i
  simp only [List.mem_toFinset]
  exact (((components_perm (cells q)).map (fun c : Cell => c.1.1)).mem_iff).trans
    ((cells_name_scope q).trans List.mem_range.symm)

private theorem available_exact (q : SignQuery) : coverGate q = true ↔
    q.2.1.toFinset ⊆ support (menus q) (List.range q.2.2.length).toFinset := by
  have full : (names (cells q)).toFinset = (List.range q.2.2.length).toFinset := by
    ext i
    simp only [List.mem_toFinset,List.mem_range,cells_name_scope]
  simp only [coverGate,List.all_eq_true,List.contains_iff_mem,block_support (fun _ h => h),full,Finset.subset_iff,
    List.mem_toFinset]

private noncomputable def indexEquiv (xs : List Nat) (unique : xs.Nodup) : Fin xs.length ≃ xs.toFinset :=
  Equiv.ofBijective (fun i : Fin xs.length => ⟨xs[i.val],List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩)
    ⟨fun i j eq => Fin.ext ((List.Nodup.getElem_inj_iff unique).mp (congrArg Subtype.val eq)),fun i => by
      obtain ⟨n,bound,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp i.property)
      exact ⟨⟨n,bound⟩,Subtype.ext eq⟩⟩

theorem subQuery_exact {q : SignQuery} {block : Family} (found : block ∈ split q) :
    Feasible (subQuery q block).2.1.toFinset (PairSaturation.options (subQuery q block)) ↔
      part q.2.1.toFinset (menus q) (names block).toFinset := by
  let next := subQuery q block
  have sameLength : next.2.2.length = (names block).length := by simp [next,subQuery,names]
  let e := (finCongr sameLength).trans (indexEquiv (names block) ((split_keys q).1 block found))
  have need : next.2.1.toFinset = q.2.1.toFinset ∩ support (menus q) (names block).toFinset := by
    ext k
    simp only [next,subQuery,keep,List.mem_toFinset,List.mem_filter,List.contains_iff_mem,Finset.mem_inter,
      block_support (scoped_block found)]
  have read (i : Fin next.2.2.length) (b : Bool) : PairSaturation.options next i b = menus q (e i).val b := by
    have existsCell : i.val < block.length := by simpa [next,subQuery] using i.isLt
    have table : next.2.2.getD i.val ([],[]) = readPair q block[i.val] := by
      simp [next,subQuery,List.getD_eq_getElem?_getD,existsCell]
    have index : (e i).val = block[i.val].1.1 := by
      change (names block)[i.val]'(by omega) = _
      simp [names]
    simp only [PairSaturation.options,menu,menus,table,index,readPair]
  change Feasible next.2.1.toFinset (PairSaturation.options next) ↔ _
  rw [need,funext fun i => funext (read i)]
  exact feasible_reindex e _ (fun i : (names block).toFinset => menus q i.val)

private theorem whole_reindex (q : SignQuery) :
    Feasible q.2.1.toFinset (PairSaturation.options q) ↔
      Feasible q.2.1.toFinset (fun (i : (List.range q.2.2.length).toFinset) => menus q i.val) := by
  let e : Fin q.2.2.length ≃ (List.range q.2.2.length).toFinset :=
    { toFun := fun i => ⟨i.val,List.mem_toFinset.mpr (List.mem_range.mpr i.isLt)⟩
      invFun := fun i => ⟨i.val,List.mem_range.mp (List.mem_toFinset.mp i.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact feasible_reindex e q.2.1.toFinset (fun i : (List.range q.2.2.length).toFinset => menus q i.val)

theorem component_exact (q : SignQuery) : Feasible q.2.1.toFinset (PairSaturation.options q) ↔
    coverGate q = true ∧
      ∀ block ∈ split q, Feasible (subQuery q block).2.1.toFinset (PairSaturation.options (subQuery q block)) := by
  have union := blocks_exact (required := q.2.1.toFinset)
    ((split q).map (fun block => (names block).toFinset)) (List.pairwise_map.mpr (split_keys q).2)
  rw [keys_union] at union
  have bridge (ready : coverGate q = true) :
      Feasible q.2.1.toFinset (PairSaturation.options q) ↔
        part q.2.1.toFinset (menus q) (List.range q.2.2.length).toFinset := by
    rw [part,Finset.inter_eq_left.mpr ((available_exact q).mp ready)]
    exact whole_reindex q
  constructor
  · intro yes
    have ready : coverGate q = true := (available_exact q).mpr (fun k needed => by
      obtain ⟨sign,_,_,_,covers⟩ := yes
      obtain ⟨i,used⟩ := covers k needed
      exact mem_support.mpr ⟨i.val,List.mem_toFinset.mpr (List.mem_range.mpr i.isLt),sign i,used⟩)
    refine ⟨ready,fun block found => (subQuery_exact found).mpr ?_⟩
    exact union.mp ((bridge ready).mp yes) _ (List.mem_map_of_mem found)
  · rintro ⟨ready,all⟩
    apply (bridge ready).mpr
    apply union.mpr
    intro group found
    obtain ⟨block,there,rfl⟩ := List.mem_map.mp found
    exact (subQuery_exact there).mp (all block there)

theorem localSolve_exact {q : SignQuery} {b : Bool} (reply : localSolve q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  unfold localSolve at reply
  by_cases exactSize : PairSaturation.gate q = true
  · have answer : PairSaturation.solve q = some b := by simpa only [ite_eq_left exactSize] using reply
    rw [← PairSaturation.solve_exact exactSize,answer,Option.some.injEq]
  · have answer : PairSaturation.decideOne q = some b := by simpa only [ite_eq_right exactSize] using reply
    have fits : PairSaturation.oneGate q = true := by
      by_contra no
      simp [PairSaturation.decideOne,no] at answer
    rw [← PairSaturation.decideOne_exact fits,answer,Option.some.injEq]

theorem run_exact {q : SignQuery} {b : Bool} (reply : run q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  rw [component_exact]
  by_cases covers : coverGate q = true
  · let verdicts := (split q).map (fun block => localSolve (subQuery q block))
    have out : settle verdicts = some b := by simpa only [run,ite_eq_left covers] using reply
    by_cases rejected : verdicts.contains (some false) = true
    · have value : b = false := (Option.some.inj (by simpa only [settle,ite_eq_left rejected] using out)).symm
      obtain ⟨block,found,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
      have bad := (localSolve_exact no).not.mp (by decide : (false : Bool) ≠ true)
      exact ⟨fun yes => (by simp [value] at yes),fun all => (bad (all.2 block found)).elim⟩
    · have passes : verdicts.all (· == some true) = true := by
        by_contra no
        simp only [settle,ite_eq_right rejected,ite_eq_right no,reduceCtorEq] at out
      have value : b = true := (Option.some.inj (by
        simpa only [settle,ite_eq_right rejected,ite_eq_left passes] using out)).symm
      refine ⟨fun _ => ⟨covers,fun block found => ?_⟩,fun _ => value⟩
      have accepted : localSolve (subQuery q block) = some true := beq_iff_eq.mp
        (List.all_eq_true.mp passes _ (List.mem_map_of_mem found))
      exact (localSolve_exact accepted).mp rfl
  · have value : b = false := (Option.some.inj (by simpa only [run,ite_eq_right covers] using reply)).symm
    simp [covers,value]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.DeficitComponents
