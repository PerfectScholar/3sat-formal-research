import ResidualSignedChoiceHallPairSaturationScan
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime

/-! Implication cycles reserve distinct matching slots while retaining source constraints. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier

open Cslib.Logic.PL

variable {V : Type} [DecidableEq V]

def rowSlots (f : CNF V) (l : Literal V) : List Nat :=
  (f.zipIdx.filter (fun p => p.1.contains l)).map Prod.snd

def query (f : CNF V) : SignQuery :=
  (List.range f.length,List.range f.length,f.distinctVars.map (fun v => (rowSlots f (v,false),rowSlots f (v,true))))

private theorem query_length (f : CNF V) : (query f).2.2.length = f.distinctVars.length := by
  simp [query]

def varAt (f : CNF V) (i : Fin (query f).2.2.length) : V :=
  f.distinctVars[i.val]'(query_length f ▸ i.isLt)

theorem varAt_injective (f : CNF V) : Function.Injective (varAt f) := by
  intro i j same
  exact Fin.ext ((List.Nodup.getElem_inj_iff (CNF.nodup_distinctVars f)).mp same)

theorem varAt_scope (f : CNF V) {v : V} : (∃ i, varAt f i = v) ↔ v ∈ f.distinctVars := by
  constructor
  · rintro ⟨i,rfl⟩
    exact List.getElem_mem _
  · intro seen
    obtain ⟨i,bound,eq⟩ := List.mem_iff_getElem.mp seen
    exact ⟨⟨i,(query_length f).symm ▸ bound⟩,eq⟩

theorem mem_rowSlots {f : CNF V} {l : Literal V} {j : Nat} :
    j ∈ (rowSlots f l).toFinset ↔ ∃ h : j < f.length, l ∈ f[j] := by
  simp only [rowSlots,List.mem_toFinset,List.mem_map,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨c,_⟩,⟨found,used⟩,rfl⟩
    obtain ⟨fits,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp found)
    exact ⟨fits,eq.symm ▸ used⟩
  · rintro ⟨fits,used⟩
    exact ⟨(f[j],j),⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fits),used⟩,rfl⟩

theorem query_options (f : CNF V) (i : Fin (query f).2.2.length) (b : Bool) :
    PairSaturation.options (query f) i b = (rowSlots f (varAt f i,b)).toFinset := by
  have bound := i.isLt.trans_le (query_length f).le
  cases b <;> simp [PairSaturation.options,PairSaturation.menu,query,varAt,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound]

private theorem var_of_lit {f : CNF V} {c : Clause V} (row : c ∈ f) {l : Literal V} (live : l ∈ c) :
    l.1 ∈ f.distinctVars := by
  rw [CNF.mem_distinctVars]
  exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,row,live⟩,rfl⟩

private theorem covers_assignment {f : CNF V} {a : V → Bool} (yes : f.eval a = true) :
    Covers (query f).2.1.toFinset (fun i => PairSaturation.options (query f) i (a (varAt f i))) := by
  intro k needed
  have existsRow : k < f.length := List.mem_range.mp (List.mem_toFinset.mp needed)
  obtain ⟨⟨v,b⟩,live,sign⟩ := (Clause.eval_eq_true_iff ..).mp
    ((CNF.eval_eq_true_iff ..).mp yes f[k] (List.getElem_mem existsRow))
  have signEq : a v = b := by simpa using sign
  obtain ⟨i,same⟩ := (varAt_scope f).mpr (var_of_lit (List.getElem_mem existsRow) live)
  refine ⟨i,?_⟩
  change k ∈ PairSaturation.options (query f) i (a (varAt f i))
  rw [query_options,same,signEq]
  exact mem_rowSlots.mpr ⟨existsRow,live⟩

theorem query_cover_sound (f : CNF V) {sgn : Fin (query f).2.2.length → Bool}
    (covered : Covers (query f).2.1.toFinset (fun i => PairSaturation.options (query f) i (sgn i))) :
    f.Satisfiable := by
  classical
  let a (v : V) := if h : ∃ i, varAt f i = v then sgn (Classical.choose h) else false
  have reads (i : Fin (query f).2.2.length) : a (varAt f i) = sgn i := by
    have h : ∃ j, varAt f j = varAt f i := ⟨i,rfl⟩
    change (if witness : ∃ j, varAt f j = varAt f i then sgn (Classical.choose witness) else false) = _
    rw [dite_eq_left h,varAt_injective f (Classical.choose_spec h)]
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c row
  obtain ⟨k,h,krow⟩ := List.mem_iff_getElem.mp row
  have needed : k ∈ (query f).2.1.toFinset := List.mem_toFinset.mpr (List.mem_range.mpr h)
  obtain ⟨i,live⟩ := covered k needed
  change k ∈ PairSaturation.options (query f) i (sgn i) at live
  rw [query_options] at live
  obtain ⟨_,inClause⟩ := mem_rowSlots.mp live
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(varAt f i,sgn i),krow ▸ inClause,by simpa using reads i⟩

theorem query_sound (f : CNF V)
    (yes : Feasible (query f).2.1.toFinset (PairSaturation.options (query f))) : f.Satisfiable := by
  obtain ⟨_,_,_,_,covered⟩ := yes
  exact query_cover_sound f covered

omit [DecidableEq V] in
private theorem path_endpoints (first current : V) (rest : List V) {c : Clause V}
    (found : c ∈ CNF.implicationPath first current rest) :
    ∃ x ∈ current :: rest, ∃ y ∈ first :: rest, c = [(x,false),(y,true)] := by
  induction rest generalizing current with
  | nil =>
    have eq := List.mem_singleton.mp found
    exact ⟨current,List.mem_cons_self,first,List.mem_cons_self,eq⟩
  | cons next tail ih =>
    rcases List.mem_cons.mp found with firstRow | later
    · exact ⟨current,List.mem_cons_self,next,List.mem_cons_of_mem _ List.mem_cons_self,firstRow⟩
    · obtain ⟨x,hx,y,hy,eq⟩ := ih next later
      refine ⟨x,List.mem_cons_of_mem _ hx,y,?_,eq⟩
      rcases List.mem_cons.mp hy with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

omit [DecidableEq V] in
private theorem path_offered (first current : V) (rest : List V) :
    (∀ x ∈ current :: rest, ∃ c ∈ CNF.implicationPath first current rest, (x,false) ∈ c) ∧
    (∀ x ∈ first :: rest, ∃ c ∈ CNF.implicationPath first current rest, (x,true) ∈ c) := by
  induction rest generalizing current with
  | nil =>
    simp only [List.mem_singleton]
    exact ⟨fun x eq => ⟨[(current,false),(first,true)],List.mem_cons_self,eq.symm ▸ List.mem_cons_self⟩,
      fun x eq => ⟨[(current,false),(first,true)],List.mem_cons_self,eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  | cons next tail ih =>
    constructor
    · intro x used
      rcases List.mem_cons.mp used with rfl | has
      · exact ⟨[(x,false),(next,true)],List.mem_cons_self,List.mem_cons_self⟩
      · obtain ⟨c,there,hasLit⟩ := (ih next).1 x has
        exact ⟨c,List.mem_cons_of_mem _ there,hasLit⟩
    · intro x used
      rcases List.mem_cons.mp used with rfl | has
      · obtain ⟨c,there,hasLit⟩ := (ih next).2 x List.mem_cons_self
        exact ⟨c,List.mem_cons_of_mem _ there,hasLit⟩
      · rcases List.mem_cons.mp has with rfl | atTail
        · exact ⟨[(current,false),(x,true)],List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨c,there,hasLit⟩ := (ih next).2 x (List.mem_cons_of_mem _ atTail)
          exact ⟨c,List.mem_cons_of_mem _ there,hasLit⟩

omit [DecidableEq V] in
theorem cycle_endpoints {xs : List V} {c : Clause V} (found : c ∈ CNF.implicationCycle xs) :
    ∃ x ∈ xs, ∃ y ∈ xs, c = [(x,false),(y,true)] := by
  cases xs with
  | nil => simp [CNF.implicationCycle] at found
  | cons x rest => exact path_endpoints x x rest found

omit [DecidableEq V] in
theorem cycle_offers {xs : List V} {x : V} (found : x ∈ xs) (b : Bool) :
    ∃ c ∈ CNF.implicationCycle xs, (x,b) ∈ c := by
  cases xs with
  | nil => simp at found
  | cons first rest =>
    cases b
    · exact (path_offered first first rest).1 x found
    · exact (path_offered first first rest).2 x found

abbrev Copy (V : Type) := V × Nat × Nat

def cycles (f : CNF V) : CNF (Copy V) := f.distinctVars.flatMap (fun v => CNF.implicationCycle (f.occurrenceCopies v))

theorem split_copy_scope (f : CNF V) {x : Copy V} : x ∈ f.toThreeOccurrence.distinctVars ↔ x ∈ f.occurrenceClauses.vars := by
  rw [CNF.mem_distinctVars,← List.count_pos_iff, f.count_vars_toThreeOccurrence]
  simp

theorem copy_offered (f : CNF V) {x : Copy V} (found : x ∈ f.toThreeOccurrence.distinctVars) (b : Bool) :
    ∃ c ∈ cycles f, (x,b) ∈ c := by
  have copy := (split_copy_scope f).mp found
  have base : x.1 ∈ f.distinctVars := by
    rw [CNF.mem_distinctVars,← CNF.map_fst_vars_occurrenceClauses]
    exact List.mem_map_of_mem copy
  have included : x ∈ f.occurrenceCopies x.1 := by simp [CNF.occurrenceCopies,copy]
  obtain ⟨c,used,has⟩ := cycle_offers included b
  exact ⟨c,List.mem_flatMap.mpr ⟨x.1,base,used⟩,has⟩

theorem cycle_single_true {f : CNF V} {a : V → Bool} {c : Clause (Copy V)}
    (inCycles : c ∈ cycles f) {x y : Copy V} (hx : (x,a x.1) ∈ c) (hy : (y,a y.1) ∈ c) : x = y := by
  obtain ⟨v,_,member⟩ := List.mem_flatMap.mp inCycles
  obtain ⟨src,hs,dst,hd,rfl⟩ := cycle_endpoints member
  have eq : src.1 = dst.1 := by
    have first := beq_iff_eq.mp (List.mem_filter.mp hs).2
    have second := beq_iff_eq.mp (List.mem_filter.mp hd).2
    exact first.trans second.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx hy
  rcases hx with ⟨rfl,low⟩ | ⟨rfl,high⟩ <;> rcases hy with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rfl
  · rw [eq, h] at low
    contradiction
  · rw [eq, high] at h
    contradiction
  · rfl

theorem reserve_cycles {f : CNF V} {a : V → Bool} (yes : f.eval a = true) :
    Feasible (query f.toThreeOccurrence).2.1.toFinset (PairSaturation.options (query f.toThreeOccurrence)) := by
  classical
  let g := f.toThreeOccurrence
  let sign (i : Fin (query g).2.2.length) := a (varAt g i).1
  have chosen (i : Fin (query g).2.2.length) : ∃ j : Fin g.length,
      g[j.val] ∈ cycles f ∧ (varAt g i,sign i) ∈ g[j.val] := by
    have present : varAt g i ∈ g.distinctVars := (varAt_scope g).mp ⟨i,rfl⟩
    obtain ⟨c,here,containsLit⟩ := copy_offered f present (sign i)
    have included : c ∈ g := List.mem_append_right _ here
    obtain ⟨j,inG,same⟩ := List.mem_iff_getElem.mp included
    exact ⟨⟨j,inG⟩,same.symm ▸ here,same.symm ▸ containsLit⟩
  choose pick available using chosen
  have lifted : g.eval (a ∘ Prod.fst) = true := (CNF.eval_toThreeOccurrence_iff f _).mpr ⟨a,yes,fun _ _ => rfl⟩
  refine ⟨sign,fun i => (pick i).val,?_,fun i => ?_,covers_assignment lifted⟩
  · intro i j same
    have equal := Fin.ext (a := pick i) (b := pick j) same
    have hit := (available j).2
    rw [← equal] at hit
    exact varAt_injective g (cycle_single_true (available i).1 (available i).2 hit)
  · rw [query_options]
    exact mem_rowSlots.mpr ⟨(pick i).isLt,(available i).2⟩

theorem reduction_exact (f : CNF V) : Feasible (query f.toThreeOccurrence).2.1.toFinset
    (PairSaturation.options (query f.toThreeOccurrence)) ↔ f.Satisfiable := by
  constructor
  · intro yes
    exact (CNF.satisfiable_toThreeOccurrence f).mp (query_sound _ yes)
  · rintro ⟨a,yes⟩
    exact reserve_cycles yes

theorem rowSlots_length (f : CNF V) (l : Literal V) : (rowSlots f l).length ≤ f.flatten.count l := by
  have scan (rows : CNF V) (start : Nat) :
      ((rows.zipIdx start).filter (fun p => p.1.contains l)).length ≤ rows.flatten.count l := by
    induction rows generalizing start with
    | nil => simp
    | cons c rows ih =>
      have tail := ih (start+1)
      by_cases seen : c.contains l = true
      · have positive := List.count_pos_iff.mpr (List.contains_iff_mem.mp seen)
        simp only [List.zipIdx_cons,List.filter_cons,seen,ite_true,List.length_cons,List.flatten_cons,List.count_append]
        omega
      · simp only [List.zipIdx_cons,List.filter_cons,Bool.eq_false_iff.mpr seen,List.flatten_cons,List.count_append]
        exact tail.trans (Nat.le_add_left _ _)
  simpa only [rowSlots,List.length_map] using scan f 0

private theorem split_count (ls : List (Literal V)) (v : V) :
    ls.count (v,false) + ls.count (v,true) = (ls.map Prod.fst).count v := by
  induction ls with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨x,b⟩ := p
    by_cases same : x = v
    · subst x
      cases b <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,ih]
    · cases b <;> simpa [List.count_cons,same,Ne.symm same,beq_iff_eq] using ih

theorem reduction_menu_bound (f : CNF V) (i : Fin (query f.toThreeOccurrence).2.2.length) (b : Bool) :
    (PairSaturation.options (query f.toThreeOccurrence) i b).card ≤ 2 := by
  let g := f.toThreeOccurrence
  let x := varAt g i
  have wrapped : x ∈ g.distinctVars := (varAt_scope g).mp ⟨i,rfl⟩
  have occurs (v : Bool) : 0 < g.flatten.count (x,v) := by
    obtain ⟨c,inCycle,hits⟩ := copy_offered f wrapped v
    exact List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨c,List.mem_append_right _ inCycle,hits⟩)
  have countAll := CNF.count_vars_toThreeOccurrence_le f x
  change (g.flatten.map Prod.fst).count x ≤ 3 at countAll
  have countSigns := split_count g.flatten x
  have chosenCount : g.flatten.count (x,b) ≤ 2 := by
    cases b
    · have other := occurs true
      omega
    · have other := occurs false
      omega
  rw [query_options]
  exact (List.toFinset_card_le _).trans ((rowSlots_length g (x,b)).trans chosenCount)

theorem reduction_menu_sum (f : CNF V) (i : Fin (query f.toThreeOccurrence).2.2.length) :
    (PairSaturation.options (query f.toThreeOccurrence) i false).card +
      (PairSaturation.options (query f.toThreeOccurrence) i true).card ≤ 3 := by
  let g := f.toThreeOccurrence
  let x := varAt g i
  have countAll := CNF.count_vars_toThreeOccurrence_le f x
  change (g.flatten.map Prod.fst).count x ≤ 3 at countAll
  have small (b : Bool) := (List.toFinset_card_le (rowSlots g (x,b))).trans (rowSlots_length g (x,b))
  rw [query_options,query_options]
  exact (Nat.add_le_add (small false) (small true)).trans ((split_count g.flatten x).trans_le countAll)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
