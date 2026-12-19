
import ResidualChainResourceGeometry
import ResidualChainResourcePlan
import ResidualSemanticSupportParityCatalogPermutation

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged layout)
open SemanticSupport.ChoiceMatching (Matchable Choice representatives representatives_length)
open SemanticSupport.ChoiceMatching.Relations (verified)
set_option maxHeartbeats 2450000
set_option maxRecDepth 16000

private theorem fromTicket {sizes : Lengths} {carrier ticket : Names}
    {es : List Edge} (ok : DistinctNames sizes carrier ticket)
    (view : es.Perm (edges sizes carrier ticket)) {i j : Nat}
    (hi : i < sizes.length) (hj : j < Width sizes i) : owner es (ticket i j) = some (carrier i j) := by
  have someEdge : (carrier i j,ticket i j,carrier i (j+1)) ∈ es :=
    view.mem_iff.mpr (edge_at hi hj)
  unfold owner
  cases found : es.find? (fun e => e.2.1 == ticket i j) with
  | none => exact ((List.find?_eq_none.mp found) _ someEdge (by simp)).elim
  | some e =>
    have same : (e.2.1 == ticket i j) = true := List.find?_some (p := fun (e : Edge) => e.2.1 == ticket i j) found
    obtain ⟨a,ha,b,hb,rfl⟩ := edge_origin (view.mem_iff.mp (List.mem_of_find?_eq_some found))
    obtain ⟨rfl,rfl⟩ := ok.distinctTicket a ha b hb i hi j hj (beq_iff_eq.mp same)
    rfl

private theorem menu_length (sizes : Lengths) (ticket : Names) (i : Nat) :
    (menu sizes ticket i).length = Width sizes i := by simp [menu]

private theorem menu_unique {sizes : Lengths} {carrier ticket : Names}
    (ok : DistinctNames sizes carrier ticket) {i a : Nat} (hi : i < sizes.length) (ha : a < sizes.length)
    (positive : 0 < Width sizes i) (eq : menu sizes ticket i = menu sizes ticket a) : i = a := by
  have used : ticket i 0 ∈ menu sizes ticket i :=
    List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_range.mpr positive))
  rw [eq] at used
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_reverse.mp used)
  exact (ok.distinctTicket a ha b (List.mem_range.mp hb) i hi 0 positive eq).1.symm

private theorem chosen_menu {sizes : Lengths} {carrier ticket : Names} {es : List Edge}
    (ok : DistinctNames sizes carrier ticket) (view : es.Perm (edges sizes carrier ticket))
    {i j : Nat} (hi : i < sizes.length) (hj : j < Width sizes i) :
    chosenNames es (menu sizes ticket i) j =
      ticket i (Width sizes i - 1 - j) :: ((List.range (Width sizes i - j)).map (carrier i)).reverse := by
  have below : j < (menu sizes ticket i).length := by rwa [menu_length]
  have selected : (menu sizes ticket i).getD j 0 = ticket i (Width sizes i - 1 - j) := by
    rw [List.getD_eq_getElem _ _ below]
    simp only [menu,List.getElem_reverse,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  have tail : (menu sizes ticket i).drop j = ((List.range (Width sizes i - j)).map (ticket i)).reverse := by
    simp only [menu,List.drop_reverse,List.length_map,List.length_range,← List.map_take,List.take_range,
      Nat.min_eq_left (Nat.sub_le ..)]
  have read : (((List.range (Width sizes i - j)).map (ticket i)).reverse).filterMap (owner es) =
      ((List.range (Width sizes i - j)).map (carrier i)).reverse := by
    rw [List.filterMap_reverse,List.filterMap_map]
    congr 1
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro x hx
    exact fromTicket ok view hi ((List.mem_range.mp hx).trans_le (Nat.sub_le ..))
  simp only [chosenNames,selected,tail,read]

theorem candidate_ragged {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (view : SameView f (formula sizes carrier ticket pairs))
    (check : verified (compatible f) (work f).2 = true)
    (feasible : Matchable (menus (work f))) :
    (formula sizes carrier ticket pairs).eval (candidate f).contains = true := by
  let ds := demands f
  let w := work f
  let options := menus w
  let reps := representatives options
  have dsEq : ds.Perm ((List.range sizes.length).map (menu sizes ticket)) := by
    have related := demands_permutation view (form_functional ok hp)
    rwa [form_demands ok hp] at related
  have rowLen : w.1.length = ds.length := by simp [w,work,positiveRows,ds]
  have optLen : options.length = w.1.length := menus_length _
  have repLen : reps.length = w.1.length := (representatives_length options).trans optLen
  let toRow (u : Fin ds.length) : Fin w.1.length := ⟨u.val,by rw [rowLen]; exact u.isLt⟩
  let pos (u : Fin ds.length) := choicePos f (toRow u)
  have atRow (u : Fin ds.length) : w.1[(toRow u).val] = ds[u.val].map (fun x => (x,true)) := rows_at _ u.isLt
  have posBound (u : Fin ds.length) : pos u < ds[u.val].length := by
    obtain ⟨bound,_⟩ := chosen_at feasible (toRow u)
    change pos u < w.1[(toRow u).val].length at bound
    rwa [atRow,List.length_map] at bound
  have modelClash {u v : Fin ds.length} (ne : u ≠ v) :
      clash f (ds[u.val].getD (pos u) 0) (ds[v.val].getD (pos v) 0) = false := by
    have h1 : choicePos f (toRow u) < w.1[(toRow u).val].length := by
      rw [atRow,List.length_map]
      exact posBound u
    have h2 : choicePos f (toRow v) < w.1[(toRow v).val].length := by
      rw [atRow,List.length_map]
      exact posBound v
    have distinct : toRow u ≠ toRow v := fun eq => ne (Fin.ext (by
      have ids := congrArg Fin.val eq
      exact ids))
    have yes := chosen_clash_false check feasible distinct h1 h2
    rw [List.getD_eq_getElem _ _ (posBound u),List.getD_eq_getElem _ _ (posBound v)]
    have first : (w.1[(toRow u).val][choicePos f (toRow u)]'h1).1 = ds[u.val][pos u]'(posBound u) := by
      have eq := congrArg (fun l : Literal Nat => l.1) (List.getElem_of_eq (atRow u) h1)
      simpa only [List.getElem_map] using eq
    have second : (w.1[(toRow v).val][choicePos f (toRow v)]'h2).1 = ds[v.val][pos v]'(posBound v) := by
      have eq := congrArg (fun l : Literal Nat => l.1) (List.getElem_of_eq (atRow v) h2)
      simpa only [List.getElem_map] using eq
    rwa [← first,← second]
  have locate (i : Fin sizes.length) : ∃ u : Fin ds.length, ds[u.val] = menu sizes ticket i.val := by
    have listed := dsEq.mem_iff.mpr (List.mem_map_of_mem (f := menu sizes ticket) (List.mem_range.mpr i.isLt))
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp listed
    exact ⟨⟨j,hj⟩,eq⟩
  classical
  let index (i : Fin sizes.length) := Classical.choose (locate i)
  have readMenu (i : Fin sizes.length) : ds[(index i).val] = menu sizes ticket i.val :=
    Classical.choose_spec (locate i)
  have posLimit (i : Fin sizes.length) : pos (index i) < Width sizes i.val := by
    simpa only [readMenu,menu_length] using posBound (index i)
  have positive (i : Nat) (hi : i < sizes.length) : 0 < Width sizes i :=
    Nat.zero_lt_of_lt (posLimit ⟨i,hi⟩)
  have unique : ds.Nodup := dsEq.nodup_iff.mpr ((List.nodup_range (n := sizes.length)).map_on
    (fun i hi a ha eq => menu_unique ok (List.mem_range.mp hi) (List.mem_range.mp ha)
      (positive i (List.mem_range.mp hi)) eq))
  have indexInj : Function.Injective index := by
    intro i j eq
    have ids : ds[(index i).val] = ds[(index j).val] :=
      congrArg (fun u : Fin ds.length => ds[u.val]) eq
    exact Fin.ext (menu_unique ok i.isLt j.isLt (positive _ i.isLt) ((readMenu i).symm.trans (ids.trans (readMenu j))))
  have every (u : Fin ds.length) : ∃ i, u = index i := by
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp (dsEq.mem_iff.mp (List.getElem_mem u.isLt))
    let i : Fin sizes.length := ⟨v,List.mem_range.mp hv⟩
    exact ⟨i,Fin.ext (unique.getElem_inj_iff.mp (eq.symm.trans (readMenu i).symm))⟩
  let final (i : Fin sizes.length) := Width sizes i.val - 1 - pos (index i)
  have final_lt (i : Fin sizes.length) : final i < Width sizes i.val := by
    have bound := posLimit i
    change Width sizes i.val - 1 - pos (index i) < Width sizes i.val
    omega
  let chosenPrefix (i : Fin sizes.length) :=
    ticket i.val (final i) :: ((List.range (final i+1)).map (carrier i.val)).reverse
  have es : (network f).1.Perm (edges sizes carrier ticket) := view.edges.trans (by rw [form_network hp])
  have readPrefix (i : Fin sizes.length) :
      chosenNames (network f).1 ds[(index i).val] (pos (index i)) = chosenPrefix i := by
    rw [readMenu]
    have eq : Width sizes i.val - pos (index i) = final i+1 := by
      have bound := posLimit i
      change _ = _ - 1 - _ + 1
      omega
    simpa only [chosenPrefix,final,eq] using chosen_menu ok es i.isLt (posLimit i)
  have selected (i : Fin sizes.length) :
      ds[(index i).val].getD (pos (index i)) 0 = ticket i.val (final i) := by
    rw [readMenu]
    have below : pos (index i) < (menu sizes ticket i.val).length := by simpa only [menu_length] using posLimit i
    rw [List.getD_eq_getElem _ _ below]
    simp only [menu,List.getElem_reverse,List.length_map,List.length_range,List.getElem_map,
      List.getElem_range,final]
  have names (v : Nat) : v ∈ candidate f ↔ ∃ i : Fin sizes.length, v ∈ chosenPrefix i := by
    change v ∈ planNames (network f).1 w reps ↔ _
    simp only [planNames,List.mem_flatMap]
    have zipLen : (w.1.zipIdx.zip reps).length = ds.length := by
      rw [List.length_zip,List.length_zipIdx,repLen,min_self,rowLen]
    have readRow (j : Nat) (bound : j < (w.1.zipIdx.zip reps).length) :
        (w.1.zipIdx.zip reps)[j].1 = rowAt w.1 (toRow ⟨j,zipLen ▸ bound⟩) := by
      simp only [List.getElem_zip,List.getElem_zipIdx,Nat.zero_add,rowAt,toRow]
    have readChoice (j : Nat) (bound : j < (w.1.zipIdx.zip reps).length) :
        (w.1.zipIdx.zip reps)[j].2 = chosenColor w j := by
      rw [List.getElem_zip]
      exact (List.getD_eq_getElem _ _ (by rwa [repLen,rowLen,← zipLen])).symm
    have built (j : Nat) (bound : j < (w.1.zipIdx.zip reps).length) :
        chosenNames (network f).1 ((w.1.zipIdx.zip reps)[j].1.1.map Prod.fst)
           (pickIndex w.2 (w.1.zipIdx.zip reps)[j].1 (w.1.zipIdx.zip reps)[j].2) =
        chosenNames (network f).1 (getElem ds j (zipLen ▸ bound)) (pos ⟨j,zipLen ▸ bound⟩) := by
      rw [readRow,readChoice]
      change chosenNames _ (w.1[(toRow ⟨j,zipLen ▸ bound⟩).val].map Prod.fst) _ = _
      rw [atRow]
      simp only [List.map_map,Function.comp_def,List.map_id']
      rfl
    constructor
    · rintro ⟨item,inZip,here⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp inZip
      let u : Fin ds.length := ⟨j,zipLen ▸ hj⟩
      obtain ⟨i,same⟩ := every u
      have path : chosenNames (network f).1 ds[u.val] (pos u) = chosenPrefix i :=
        (congrArg (fun u : Fin ds.length => chosenNames (network f).1 ds[u.val] (pos u)) same).trans (readPrefix i)
      exact ⟨i,(built j hj |>.trans path) ▸ here⟩
    · rintro ⟨i,hi⟩
      have j : (index i).val < (w.1.zipIdx.zip reps).length := by rw [zipLen]; exact (index i).isLt
      exact ⟨(w.1.zipIdx.zip reps)[(index i).val],List.getElem_mem j,
        ((built _ j).trans (readPrefix i)).symm ▸ hi⟩
  have onTicket (i : Fin sizes.length) (j : Nat) (hj : j < Width sizes i.val) :
      (candidate f).contains (ticket i.val j) = true ↔ j = final i := by
    rw [List.contains_iff_mem,names]
    constructor
    · rintro ⟨a,seen⟩
      rcases List.mem_cons.mp seen with hit | other
      · obtain ⟨hi,hj⟩ := ok.distinctTicket i.val i.isLt j hj a.val a.isLt (final a) (final_lt a) hit
        obtain rfl := Fin.ext hi
        exact hj
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_reverse.mp other)
        have bound := (List.mem_range.mp hb).trans_le (Nat.succ_le_of_lt (final_lt a))
        exact (ok.separate a.val a.isLt b (by omega) i.val i.isLt j hj eq).elim
    · intro eq
      exact ⟨i,List.mem_cons.mpr (.inl (congrArg (ticket i.val) eq))⟩
  have onFlag (i : Fin sizes.length) (j : Nat) (hj : j ≤ Width sizes i.val) :
      (candidate f).contains (carrier i.val j) = true ↔ j ≤ final i := by
    rw [List.contains_iff_mem,names]
    constructor
    · rintro ⟨a,seen⟩
      rcases List.mem_cons.mp seen with hit | other
      · exact (ok.separate i.val i.isLt j hj a.val a.isLt (final a) (final_lt a) hit).elim
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_reverse.mp other)
        have limit : b ≤ final a := Nat.le_of_lt_succ (List.mem_range.mp hb)
        obtain ⟨same,there⟩ := ok.distinctCarrier a.val a.isLt b (limit.trans (final_lt a).le)
          i.val i.isLt j hj eq
        obtain rfl := Fin.ext same
        exact there ▸ limit
    · intro lt
      exact ⟨i,List.mem_cons.mpr (.inr (List.mem_reverse.mpr
        (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le lt)))) )⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with prior | conflict
  · rcases List.mem_append.mp prior with first | step
    · rcases List.mem_append.mp first with start | stop
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp start
        let u : Fin sizes.length := ⟨i,List.mem_range.mp hi⟩
        have yes := (onFlag u 0 (Nat.zero_le _)).mpr (Nat.zero_le _)
        simpa [Literal.eval,Clause.eval_cons] using yes
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp stop
        let u : Fin sizes.length := ⟨i,List.mem_range.mp hi⟩
        have no : (candidate f).contains (carrier i (Width sizes i)) = false :=
          Bool.eq_false_of_not_eq_true (fun yes => (Nat.not_le_of_gt (final_lt u)) ((onFlag u _ le_rfl).mp yes))
        simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,no,Bool.or_false,beq_self_eq_true]
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
      obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
      let u : Fin sizes.length := ⟨i,hi⟩
      rcases lt_trichotomy j (final u) with before | equal | after
      · have go : (candidate f).contains (carrier i (j+1)) = true :=
          (onFlag u (j+1) (Nat.succ_le_of_lt hj)).mpr (Nat.succ_le_of_lt before)
        simp only [sourceClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,go,Bool.or_false,beq_self_eq_true,Bool.or_true]
      · have ticketOn : (candidate f).contains (ticket i j) = true := (onTicket u j hj).mpr equal
        simp only [sourceClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,ticketOn,Bool.or_false,beq_self_eq_true,Bool.true_or,Bool.or_true]
      · have off : (candidate f).contains (carrier i j) = false :=
          Bool.eq_false_of_not_eq_true (fun yes => (Nat.not_le_of_gt after) ((onFlag u j hj.le).mp yes))
        simp only [sourceClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,off,beq_self_eq_true,Bool.true_or]
  · obtain ⟨i,hi,j,hj,a,ha,b,hb,apart,eq⟩ := hp r conflict
    let u : Fin sizes.length := ⟨i,hi⟩
    let v : Fin sizes.length := ⟨a,ha⟩
    have posted : clash (formula sizes carrier ticket pairs) (ticket i j) (ticket a b) = true := by
      exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (eq ▸ hr)))
    rw [eq,Clause.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false]
    cases ax : (candidate f).contains (ticket i j) <;> cases bx : (candidate f).contains (ticket a b)
    · simp only [Literal.eval,ax,beq_self_eq_true,Bool.true_or]
    · simp only [Literal.eval,ax,beq_self_eq_true,Bool.true_or]
    · simp only [Literal.eval,bx,beq_self_eq_true,Bool.or_true]
    · exfalso
      have first := (onTicket u j hj).mp ax
      have second := (onTicket v b hb).mp bx
      by_cases sameChain : i = a
      · subst a
        exact apart.elim (fun h => h rfl) (fun h => h (first.trans second.symm))
      · have denied := modelClash (u := index u) (v := index v) (fun eq =>
          sameChain (congrArg Fin.val (indexInj eq)))
        rw [selected,selected,← first,← second,view.conflicts,posted] at denied
        contradiction

theorem candidate_arranged_ragged {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (rel : Arranged f (formula sizes carrier ticket pairs))
    (check : verified (compatible (layout f)) (work (layout f)).2 = true)
    (feasible : Matchable (menus (work (layout f)))) :
    f.eval (candidate (layout f)).contains = true := by
  have found := candidate_ragged ok hp (form_view ok hp rel) check feasible
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,perm⟩ := ChainMatching.Layout.row_forward rel hr
  exact (SemanticSupport.ParityCatalog.clause_eval_perm perm _).trans
    ((CNF.eval_eq_true_iff ..).mp found _ hs)

#print axioms candidate_ragged
#print axioms candidate_arranged_ragged

end CanonicalResidual.ChainMatching.Resource
