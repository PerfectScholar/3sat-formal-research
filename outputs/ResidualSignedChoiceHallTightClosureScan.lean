import ResidualSignedChoiceHallTightClosure
import ResidualSignedChoiceHallOptionalSeparatorNative

/-! Use ordinary matching probes to reserve the entire maximal tight support. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure

open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_exact)
open DeficitComponents (support mem_support)
open PairSaturation (menu options)

abbrev MenuPair := List Nat × List Nat

def join (r : MenuPair) : List Nat := r.1 ++ r.2

def ordinary (q : SignQuery) : Bool := matched (positiveRows (q.2.2.map join))

def avoid (q : SignQuery) (k : Nat) : Bool := ordinary (OptionalSeparator.clear q k)

def reserved (q : SignQuery) : List Nat := (OptionalSeparator.allSlots q).dedup.filter (fun k => !avoid q k)

def trim (used : List Nat) (xs : List Nat) : List Nat := xs.filter (fun k => !used.contains k)

def survivor (used : List Nat) (row : MenuPair) : Bool := !(join row).all used.contains

def keepRows (q : SignQuery) (used : List Nat) : List (MenuPair × Nat) :=
  q.2.2.zipIdx.filter (fun p => survivor used p.1)

def shrink (q : SignQuery) (used : List Nat) : SignQuery :=
  (trim used q.1,trim used q.2.1,(keepRows q used).map (fun p => (trim used p.1.1,trim used p.1.2)))

def run (q : SignQuery) : Option Bool :=
  if ordinary q then OptionalSeparator.run (shrink q (reserved q)) else some false

private theorem unionAt (q : SignQuery) (i : Fin q.2.2.length) :
    (join q.2.2[i.val]).toFinset = alternatives (options q) i := by
  have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
  change (join q.2.2[i.val]).toFinset = ((q.2.2.getD i.val ([],[])).1.toFinset ∪ (q.2.2.getD i.val ([],[])).2.toFinset)
  rw [read]
  exact List.toFinset_append

theorem ordinary_exact (q : SignQuery) : ordinary q = true ↔
    ∃ pick : Fin q.2.2.length → Nat, Function.Injective pick ∧ ∀ i, pick i ∈ alternatives (options q) i := by
  let f := positiveRows (q.2.2.map join)
  have lengths : f.length = q.2.2.length := by simp [f,positiveRows]
  let e : Fin q.2.2.length ≃ Fin f.length := finCongr lengths.symm
  have allowed (i : Fin q.2.2.length) (k : Nat) : k ∈ f[(e i).val].map Prod.fst ↔ k ∈ alternatives (options q) i := by
    change k ∈ f[i.val].map Prod.fst ↔ _
    rw [← unionAt q i,List.mem_toFinset]
    simp [f,positiveRows,List.map_map,Function.comp_def]
  rw [ordinary,matched_exact]
  constructor
  · rintro ⟨pick,one,valid⟩
    exact ⟨pick ∘ e,one.comp e.injective,fun i => (allowed i _).mp (valid (e i))⟩
  · rintro ⟨pick,one,valid⟩
    refine ⟨pick ∘ e.symm,one.comp e.symm.injective,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using (allowed i (pick i)).mpr (valid i)

theorem avoid_exact (q : SignQuery) (k : Nat) : avoid q k = true ↔ ¬ essential (options q) k := by
  classical
  let next := OptionalSeparator.clear q k
  have size : next.2.2.length = q.2.2.length := by simp [next,OptionalSeparator.clear]
  let e : Fin next.2.2.length ≃ Fin q.2.2.length := finCongr size
  have remains (i : Fin next.2.2.length) : alternatives (options next) i = (alternatives (options q) (e i)).erase k := by
    change options next i false ∪ options next i true = _
    rw [OptionalSeparator.clear_options,OptionalSeparator.clear_options]
    ext v
    simp only [OptionalSeparator.eraseSlot,alternatives,Finset.mem_union,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun x => ⟨x.1,Or.inl x.2⟩) (fun x => ⟨x.1,Or.inr x.2⟩),
      fun ⟨ne,hit⟩ => hit.elim (fun x => Or.inl ⟨ne,x⟩) (fun x => Or.inr ⟨ne,x⟩)⟩
  change ordinary next = true ↔ _
  rw [ordinary_exact,essential,not_not]
  constructor
  · rintro ⟨pick,one,works⟩
    refine ⟨pick ∘ e.symm,one.comp e.symm.injective,fun j => ?_⟩
    have proof := works (e.symm j)
    rw [remains,e.apply_symm_apply] at proof
    exact proof
  · rintro ⟨pick,one,works⟩
    exact ⟨pick ∘ e,one.comp e.injective,fun i => (remains i).symm ▸ works (e i)⟩

theorem reserved_exact {q : SignQuery} {pick : Fin q.2.2.length → Nat} (one : Function.Injective pick)
    (works : ∀ i, pick i ∈ alternatives (options q) i) : (reserved q).toFinset = support (options q) (closed (options q) pick) := by
  ext k
  simp only [reserved,List.mem_toFinset,List.mem_filter,List.mem_dedup,Bool.not_eq_true',Bool.eq_false_iff]
  have no : avoid q k ≠ true ↔ essential (options q) k := (not_congr (avoid_exact q k)).trans not_not
  rw [no,essential_exact one works]
  refine ⟨And.right,fun held => ⟨?_,held⟩⟩
  obtain ⟨i,_,b,hit⟩ := mem_support.mp held
  have hits : k ∈ alternatives (options q) i := by
    cases b
    · exact Finset.mem_union.mpr (Or.inl hit)
    · exact Finset.mem_union.mpr (Or.inr hit)
  rw [← unionAt q i] at hits
  exact List.mem_flatMap.mpr ⟨q.2.2[i.val],List.getElem_mem i.isLt,List.mem_toFinset.mp hits⟩

private theorem surviving {q : SignQuery} {pick : Fin q.2.2.length → Nat} (one : Function.Injective pick)
    (works : ∀ i, pick i ∈ alternatives (options q) i) (i : Fin q.2.2.length) :
    survivor (reserved q) q.2.2[i.val] = true ↔ i ∉ closed (options q) pick := by
  have shape : (join q.2.2[i.val]).all (reserved q).contains = true ↔ i ∈ closed (options q) pick := by
    rw [closed_by_essential one works]
    simp only [List.all_eq_true,List.contains_iff_mem,← List.mem_toFinset,unionAt q i,reserved_exact one works,
      essential_exact one works]
  simpa only [survivor,Bool.not_eq_true',Bool.eq_false_iff] using not_congr shape

private theorem trimmed (used xs : List Nat) : (trim used xs).toFinset = xs.toFinset \ used.toFinset := by
  ext k
  simp [trim]

private noncomputable def survivorsIndex {q : SignQuery} {pick : Fin q.2.2.length → Nat} (one : Function.Injective pick)
    (works : ∀ i, pick i ∈ alternatives (options q) i) :
    Fin (keepRows q (reserved q)).length ≃ {i : Fin q.2.2.length // i ∉ closed (options q) pick} := by
  let kept := keepRows q (reserved q)
  have loc (i : Fin kept.length) : q.2.2[(kept[i.val]).2]? = some ((kept[i.val]).1) :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  let index (i : Fin kept.length) : Fin q.2.2.length := ⟨(kept[i.val]).2,(List.getElem?_eq_some_iff.mp (loc i)).1⟩
  have stays (i : Fin kept.length) : index i ∉ closed (options q) pick := by
    have checked := (List.mem_filter.mp (List.getElem_mem (l := kept) i.isLt)).2
    have atRow : q.2.2[(index i).val] = kept[i.val].1 := (List.getElem?_eq_some_iff.mp (loc i)).2
    exact (surviving one works (index i)).mp (atRow.symm ▸ checked)
  refine Equiv.ofBijective (fun i => ⟨index i,stays i⟩) ⟨?_,?_⟩
  · have keys : (kept.map Prod.snd).Nodup :=
      (List.nodup_zipIdx_map_snd q.2.2).sublist ((List.filter_sublist (l := q.2.2.zipIdx)).map Prod.snd)
    intro i j same
    have eq : (kept[i.val]).2 = (kept[j.val]).2 := congrArg (fun v => v.val.val) same
    have atI : i.val < (kept.map Prod.snd).length := by simpa only [List.length_map] using i.isLt
    have atJ : j.val < (kept.map Prod.snd).length := by simpa only [List.length_map] using j.isLt
    exact Fin.ext ((List.Nodup.getElem_inj_iff keys).mp (show (kept.map Prod.snd)[i.val]'atI =
      (kept.map Prod.snd)[j.val]'atJ from by simpa using eq))
  · intro i
    have tagged : (q.2.2[i.val.val],i.val.val) ∈ q.2.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem i.val.isLt)
    have present : (q.2.2[i.val.val],i.val.val) ∈ kept := List.mem_filter.mpr ⟨tagged,(surviving one works i.val).mpr i.property⟩
    obtain ⟨k,live,eq⟩ := List.mem_iff_getElem.mp present
    exact ⟨⟨k,live⟩,Subtype.ext (Fin.ext (congrArg Prod.snd eq))⟩

theorem shrink_exact {q : SignQuery} {pick : Fin q.2.2.length → Nat} (one : Function.Injective pick)
    (works : ∀ i, pick i ∈ alternatives (options q) i) :
    Feasible (shrink q (reserved q)).2.1.toFinset (options (shrink q (reserved q))) ↔ Feasible q.2.1.toFinset (options q) := by
  let used := reserved q
  let next := shrink q used
  let kept := keepRows q used
  have eqLen : next.2.2.length = kept.length := by simp [next,shrink,kept]
  let e := (finCongr eqLen).trans (survivorsIndex one works)
  have demands : next.2.1.toFinset = q.2.1.toFinset \ support (options q) (closed (options q) pick) := by
    change (trim used q.2.1).toFinset = _
    rw [trimmed,reserved_exact one works]
  have read (i : Fin next.2.2.length) (b : Bool) : options next i b = reduceOptions (options q) (closed (options q) pick) (e i) b := by
    have range : i.val < kept.length := (finCongr eqLen i).isLt
    let p := kept[i.val]
    have atP : q.2.2[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp
      (List.mem_filter.mp (List.getElem_mem (l := kept) range)).1
    have pos : (e i).val.val = p.2 := rfl
    have old : q.2.2.getD (e i).val.val ([],[]) = p.1 := by
      rw [pos,List.getD_eq_getElem?_getD,atP]
      rfl
    have new : next.2.2.getD i.val ([],[]) = (trim used p.1.1,trim used p.1.2) := by
      change (kept.map (fun p => (trim used p.1.1,trim used p.1.2))).getD i.val ([],[]) = _
      simp [p,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem range]
    have usedSet : used.toFinset = support (options q) (closed (options q) pick) := reserved_exact one works
    cases b <;> simp only [options,menu,reduceOptions,old,new,Bool.false_eq_true,ite_false,ite_true,trimmed,usedSet]
  change Feasible next.2.1.toFinset (options next) ↔ _
  rw [demands,funext fun i => funext (read i)]
  exact (DeficitComponents.feasible_reindex e _ _).trans (closure_contract (options q) one works _).symm

theorem run_exact {q : SignQuery} {b : Bool} (out : run q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (options q) := by
  by_cases available : ordinary q = true
  · obtain ⟨pick,one,works⟩ := (ordinary_exact q).mp available
    exact (OptionalSeparator.run_exact (by simpa only [run,ite_eq_left available] using out)).trans (shrink_exact one works)
  · have result : b = false := (Option.some.inj (by simpa only [run,ite_eq_right available] using out)).symm
    have no : ¬ Feasible q.2.1.toFinset (options q) := by
      rintro ⟨sgn,pick,one,legal,_⟩
      apply available ((ordinary_exact q).mpr ⟨pick,one,fun i => ?_⟩)
      have allowed : pick i ∈ options q i (sgn i) := legal i
      cases h : sgn i
      · exact Finset.mem_union.mpr (Or.inl (h ▸ allowed))
      · exact Finset.mem_union.mpr (Or.inr (h ▸ allowed))
    simp [result,no]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure
