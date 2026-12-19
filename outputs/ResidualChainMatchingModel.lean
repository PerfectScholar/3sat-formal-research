
import ResidualChainMatchingRepresentatives
import ResidualChainMatchingLayoutPigeonhole

namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt pigeonholeExtAssign eval_pigeonholeExtAssign)
open SemanticSupport.ChoiceMatching (Choice Matchable representatives representatives_length
  representatives_fit representatives_injective)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

abbrev TrueNames := List Nat

def owner (es : List Edge) (x : Nat) : Option Nat :=
  (es.find? (fun e => e.2.1 == x)).map Prod.fst

/-- Demand lists record tickets in reverse chain order. The chosen ticket and
    the carrier of each edge in the corresponding forward prefix are true. -/
def chosenNames (es : List Edge) (xs : List Nat) (index : Nat) : TrueNames :=
  xs.getD index 0 :: (xs.drop index).filterMap (owner es)

def liftChoices (es : List Edge) (ds : Demands) (cs : List Choice) : TrueNames :=
  (ds.zip cs).flatMap (fun p => chosenNames es p.1 p.2.1)

def candidate (f : CNF Nat) : TrueNames :=
  let ds := demands f
  liftChoices (network f).1 ds (representatives (allocation ds))

private theorem ticket_eq {m n : Nat} (label : PHPExtVar m n ↪ Nat)
    {i j x y : Nat} (hi : i < m) (hj : j < n) (hx : x < m) (hy : y < n)
    (hit : ticketName label i j = ticketName label x y) : i = x ∧ j = y := by
  simpa [ticketName,hi,hj,hx,hy,label.apply_eq_iff_eq] using hit

private theorem ticket_off_flag {m n : Nat} (label : PHPExtVar m n ↪ Nat)
    {i j x y : Nat} (hi : i < m) (hj : j < n) (hx : x < m) (hy : y ≤ n) :
    ticketName label i j ≠ flagName label x y := by
  have ygood : y < n+1 := by omega
  simp [ticketName,flagName,hi,hj,hx,ygood,label.apply_eq_iff_eq]

private theorem fromTicket {m n : Nat} (label : PHPExtVar m n ↪ Nat) {es : List Edge}
    (view : es.Perm (steps m n (flagName label) (ticketName label))) {i j : Nat}
    (hi : i < m) (hj : j < n) : owner es (ticketName label i j) = some (flagName label i j) := by
  have edge : (flagName label i j,ticketName label i j,flagName label i (j+1)) ∈ es :=
    view.mem_iff.mpr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩)
  unfold owner
  cases found : es.find? (fun e => e.2.1 == ticketName label i j) with
  | none => exact ((List.find?_eq_none.mp found) _ edge (by simp)).elim
  | some a =>
    have used := view.mem_iff.mp (List.mem_of_find?_eq_some found)
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have test : (ticketName label x y == ticketName label i j) = true :=
      List.find?_some (p := fun (e : Edge) => e.2.1 == ticketName label i j) found
    obtain ⟨rfl,rfl⟩ := ticket_eq label (List.mem_range.mp hx) (List.mem_range.mp hy) hi hj
      (beq_iff_eq.mp test)
    rfl

private abbrev menu {m n : Nat} (label : PHPExtVar m n ↪ Nat) (i : Nat) :=
  ((List.range n).map (ticketName label i)).reverse

private theorem menu_distinct {m n : Nat} (label : PHPExtVar m n ↪ Nat) (positive : 0 < n)
    {i j : Nat} (hi : i < m) (hj : j < m) (eq : menu label i = menu label j) : i = j := by
  have used : ticketName label i 0 ∈ menu label i :=
    List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_range.mpr positive))
  rw [eq] at used
  obtain ⟨a,ha,hit⟩ := List.mem_map.mp (List.mem_reverse.mp used)
  exact (ticket_eq label hj (List.mem_range.mp ha) hi positive hit).1.symm

private theorem chosen_menu {m n : Nat} (label : PHPExtVar m n ↪ Nat) {es : List Edge}
    (view : es.Perm (steps m n (flagName label) (ticketName label))) {i j : Nat} (hi : i < m) (hj : j < n) :
    chosenNames es (menu label i) j =
      ticketName label i (n-1-j) :: ((List.range (n-j)).map (flagName label i)).reverse := by
  have below : j < (menu label i).length := by simpa [menu] using hj
  have ticket : (menu label i).getD j 0 = ticketName label i (n-1-j) := by
    rw [List.getD_eq_getElem _ _ below]
    simp only [menu,List.getElem_reverse,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  have tail : (menu label i).drop j = ((List.range (n-j)).map (ticketName label i)).reverse := by
    simp only [menu,List.drop_reverse,List.length_map,List.length_range,← List.map_take,List.take_range,
      Nat.min_eq_left (Nat.sub_le n j)]
  have read : (((List.range (n-j)).map (ticketName label i)).reverse).filterMap (owner es) =
      ((List.range (n-j)).map (flagName label i)).reverse := by
    rw [List.filterMap_reverse,List.filterMap_map]
    congr 1
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro x hx
    exact fromTicket label view hi ((List.mem_range.mp hx).trans_le (Nat.sub_le n j))
  simp only [chosenNames,ticket,tail,read]

theorem candidate_pigeonhole {m n : Nat} (label : PHPExtVar m n ↪ Nat)
    {f : CNF Nat} (view : SameView f ((pigeonholeExt m n).relabel label))
    (positive : 0 < n) (room : m ≤ n) :
    ((pigeonholeExt m n).relabel label).eval (fun v => (candidate f).contains v) = true := by
  let canonical := family m n (flagName label) (ticketName label)
  have rawEq : canonical = (pigeonholeExt m n).relabel label := family_eq_pigeonhole label
  have view' : SameView f canonical := rawEq.symm ▸ view
  let ds := demands f
  have same : ds.Perm ((List.range m).map (menu label)) := by
    have perm := demands_permutation view' (family_functional (flag_distinct label))
    rwa [family_demands (flag_distinct label)] at perm
  have length : ds.length = m := same.length_eq.trans (by simp)
  have dsUnique : ds.Nodup := same.nodup_iff.mpr ((List.nodup_range (n := m)).map_on
    (fun i hi j hj eq => menu_distinct label positive (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have width (u : Fin ds.length) : ds[u.val].length = n := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (same.mem_iff.mp (List.getElem_mem u.isLt))
    simp [← eq,menu]
  let alloc := allocation ds
  have size : alloc.length = ds.length := List.length_map _
  have matchable : Matchable alloc := by
    refine ⟨fun u => slot u.val,fun _ _ eq => Fin.ext (congrArg Prod.fst eq),?_⟩
    intro i
    have lt : i.val < n := by have := i.isLt; omega
    have member : slot i.val ∈ (List.range (ds[i.val]'(by have := i.isLt; omega)).length).map slot :=
      List.mem_map_of_mem (List.mem_range.mpr (by rw [width ⟨i.val,by have := i.isLt; omega⟩]; exact lt))
    simpa only [alloc,allocation,List.getElem_map] using member
  let choices := representatives alloc
  have choiceCount : choices.length = ds.length := (representatives_length _).trans size
  let color (u : Fin ds.length) := choices.getD u.val (0,0,false)
  have colorInjective : Function.Injective color := by
    intro u v eq
    have found := representatives_injective matchable
      (a₁ := Fin.cast size.symm u) (a₂ := Fin.cast size.symm v) eq
    have ids : (Fin.cast size.symm u).val = (Fin.cast size.symm v).val := congrArg Fin.val found
    exact Fin.ext ids
  have gives (u : Fin ds.length) : ∃ j < n, color u = slot j := by
    have index : u.val < alloc.length := by rw [size]; exact u.isLt
    have fit := representatives_fit matchable (⟨u.val,index⟩ : Fin alloc.length)
    have fit' : color u ∈ (List.range ds[u.val].length).map slot := by
      simpa only [alloc,allocation,List.getElem_map,color,choices] using fit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp fit'
    exact ⟨j,by simpa only [List.mem_range,width u] using hj,eq.symm⟩
  have locate (i : Fin m) : ∃ u : Fin ds.length, ds[u.val] = menu label i.val := by
    have member := same.mem_iff.mpr (List.mem_map_of_mem (f := menu label) (List.mem_range.mpr i.isLt))
    obtain ⟨u,hu,eq⟩ := List.mem_iff_getElem.mp member
    exact ⟨⟨u,hu⟩,eq⟩
  classical
  let idx (i : Fin m) := Classical.choose (locate i)
  have display (i : Fin m) : ds[(idx i).val] = menu label i.val := Classical.choose_spec (locate i)
  have idx_inj : Function.Injective idx := by
    intro i j eq
    have ids : ds[(idx i).val] = ds[(idx j).val] :=
      congrArg (fun u : Fin ds.length => ds[u.val]) eq
    exact Fin.ext (menu_distinct label positive i.isLt j.isLt ((display i).symm.trans (ids.trans (display j))))
  let slotNo (u : Fin ds.length) := (color u).1
  have atSlot (u : Fin ds.length) : slotNo u < n ∧ color u = slot (slotNo u) := by
    obtain ⟨j,hj,eq⟩ := gives u
    exact ⟨by simpa [slotNo,slot,eq] using hj,by simp [slotNo,slot,eq]⟩
  let pick (i : Fin m) : Fin n := ⟨n-1-slotNo (idx i),by omega⟩
  have pick_inj : Function.Injective pick := by
    intro i j eq
    have val := congrArg Fin.val eq
    have a := (atSlot (idx i)).1
    have b := (atSlot (idx j)).1
    have equal : slotNo (idx i) = slotNo (idx j) := by change n-1-slotNo (idx i) = n-1-slotNo (idx j) at val; omega
    exact idx_inj (colorInjective ((atSlot _).2.trans (equal.symm ▸ (atSlot (idx j)).2.symm)))
  have net : (network f).1.Perm (steps m n (flagName label) (ticketName label)) :=
    view'.edges.trans (by rw [family_network])
  have atMenu (u : Fin ds.length) : ∃ i : Fin m, u = idx i := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp (same.mem_iff.mp (List.getElem_mem u.isLt))
    let p : Fin m := ⟨i,List.mem_range.mp hi⟩
    exact ⟨p,Fin.ext (dsUnique.getElem_inj_iff.mp (eq.symm.trans (display p).symm))⟩
  let selection (i : Fin m) :=
    ticketName label i.val (pick i).val ::
      ((List.range ((pick i).val+1)).map (flagName label i.val)).reverse
  have chunks (i : Fin m) : chosenNames (network f).1 ds[(idx i).val] (color (idx i)).1 = selection i := by
    rw [display]
    have count : n - slotNo (idx i) = (pick i).val+1 := by
      have := (atSlot (idx i)).1
      change n - slotNo (idx i) = n-1-slotNo (idx i)+1
      omega
    simpa only [selection,pick,slotNo,count] using
      (chosen_menu label net i.isLt (atSlot (idx i)).1)
  have allNames (v : Nat) : v ∈ candidate f ↔ ∃ i : Fin m, v ∈ selection i := by
    change v ∈ liftChoices (network f).1 ds choices ↔ _
    simp only [liftChoices,List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
      have hds : j < ds.length := by rw [List.length_zip,choiceCount] at hj; simpa using hj
      have hcs : j < choices.length := by rwa [choiceCount]
      let u : Fin ds.length := ⟨j,hds⟩
      obtain ⟨i,eq⟩ := atMenu u
      have atJ : ((ds.zip choices)[j]).2 = color u := by
        rw [List.getElem_zip]
        exact (List.getD_eq_getElem _ _ hcs).symm
      change v ∈ chosenNames (network f).1 ((ds.zip choices)[j]).1 ((ds.zip choices)[j]).2.1 at h
      rw [atJ,List.getElem_zip] at h
      change v ∈ chosenNames (network f).1 ds[u.val] (color u).1 at h
      have track := congrArg (fun u : Fin ds.length => chosenNames (network f).1 ds[u.val] (color u).1) eq
      exact ⟨i,(track.trans (chunks i)) ▸ h⟩
    · rintro ⟨i,hi⟩
      let u := idx i
      have hcs : u.val < choices.length := by rw [choiceCount]; exact u.isLt
      have hj : u.val < (ds.zip choices).length := by rw [List.length_zip,choiceCount,min_self]; exact u.isLt
      refine ⟨(ds.zip choices)[u.val],List.getElem_mem hj,?_⟩
      rw [List.getElem_zip]
      have atJ : choices[u.val] = color u := (List.getD_eq_getElem _ _ hcs).symm
      rw [atJ]
      exact (chunks i).symm ▸ hi
  have agrees (v : PHPExtVar m n) : (candidate f).contains (label v) = pigeonholeExtAssign pick v := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,allNames]
    cases v with
    | inl pair =>
      obtain ⟨i,j⟩ := pair
      have ids : ticketName label i.val j.val = label (.inl (i,j)) := by
        simp [ticketName,i.isLt,j.isLt]
      simp only [← ids,pigeonholeExtAssign,decide_eq_true_eq]
      constructor
      · rintro ⟨p,used⟩
        rcases List.mem_cons.mp used with ticket | flag
        · obtain ⟨same,where_⟩ := ticket_eq label i.isLt j.isLt p.isLt (pick p).isLt ticket
          obtain rfl := Fin.ext same
          exact Fin.ext where_.symm
        · obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_reverse.mp flag)
          have cap : x ≤ n := by have := List.mem_range.mp hx; have hp := (pick p).isLt; omega
          exact (ticket_off_flag label i.isLt j.isLt p.isLt cap eq.symm).elim
      · intro eq
        exact ⟨i,List.mem_cons.mpr (.inl (congrArg (fun j : Fin n => ticketName label i.val j.val) eq.symm))⟩
    | inr pair =>
      obtain ⟨i,j⟩ := pair
      have ids : flagName label i.val j.val = label (.inr (i,j)) := by
        simp [flagName,i.isLt,j.isLt]
      simp only [← ids,pigeonholeExtAssign,decide_eq_true_eq]
      have wide : j.val ≤ n := by have := j.isLt; omega
      constructor
      · rintro ⟨p,used⟩
        rcases List.mem_cons.mp used with ticket | flag
        · exact (ticket_off_flag label p.isLt (pick p).isLt i.isLt wide ticket.symm).elim
        · obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_reverse.mp flag)
          have end_ := List.mem_range.mp hx
          have cap : x ≤ n := by have hp := (pick p).isLt; omega
          obtain ⟨same,where_⟩ := flag_distinct label p.val p.isLt x cap i.val i.isLt j.val wide eq
          obtain rfl := Fin.ext same
          omega
      · intro before
        exact ⟨i,List.mem_cons.mpr (.inr (List.mem_reverse.mpr (List.mem_map_of_mem
          (List.mem_range.mpr (Nat.lt_succ_of_le before)))))⟩
  rw [CNF.eval_relabel]
  have sameEval : ((fun v => (candidate f).contains v) ∘ label) = pigeonholeExtAssign pick := funext agrees
  rw [sameEval]
  exact eval_pigeonholeExtAssign pick_inj

theorem candidate_arranged_pigeonhole {m n : Nat} (label : PHPExtVar m n ↪ Nat) {f : CNF Nat}
    (rel : Layout.Arranged f ((pigeonholeExt m n).relabel label)) (positive : 0 < n) (room : m ≤ n) :
    f.eval (fun v => (candidate (Layout.layout f)).contains v) = true := by
  have found := candidate_pigeonhole label (Layout.pigeonhole_layout_view label rel) positive room
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,perm⟩ := Layout.row_forward rel hr
  exact (SemanticSupport.ParityCatalog.clause_eval_perm perm _).trans
    ((CNF.eval_eq_true_iff ..).mp found _ hs)

#print axioms candidate_pigeonhole
#print axioms candidate_arranged_pigeonhole

end CanonicalResidual.ChainMatching
