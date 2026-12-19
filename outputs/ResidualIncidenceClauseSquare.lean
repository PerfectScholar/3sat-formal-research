import ResidualModeProjectionNativeCompile
import ResidualFourChoiceRecodingSplit

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def variableId (x : Nat) : Nat := 2*x

def clauseId (i : Nat) : Nat := 2*i+1

private theorem variable_injective : Function.Injective variableId := by
  intro x y h
  unfold variableId at h
  omega

private theorem clause_injective : Function.Injective clauseId := by
  intro x y h
  unfold clauseId at h
  omega

private theorem different (i x : Nat) : clauseId i ≠ variableId x := by
  unfold clauseId variableId
  omega

def slot (r : Clause Nat) (a : Choice) : Option (Literal Nat) := r[(choiceIndex a).val]?

def bitDomain (x : Nat) : Constraint :=
  ((variableId x,variableId x), [((false,false),(false,false)),((false,true),(false,true))])

def rowDomain (q : Clause Nat × Nat) : Constraint :=
  ((clauseId q.2,clauseId q.2), (choices.filter fun a => (slot q.1 a).isSome).map fun a => (a,a))

def allowed (r : Clause Nat) (x : Nat) (a b : Choice) : Bool :=
  !b.1 && (match slot r a with
  | none => false
  | some l => (l.1 != x) || (l.2 == b.2))

def spoke (q : Clause Nat × Nat) (x : Nat) : Constraint :=
  ((clauseId q.2,variableId x),choicePairs.filter fun p => allowed q.1 x p.1 p.2)

def localVars (r : Clause Nat) : List Nat := (r.map Prod.fst).dedup

def constraints (q : Clause Nat × Nat) : List Constraint :=
  rowDomain q :: (localVars q.1).map (spoke q)

def build (f : CNF Nat) : SquareInput :=
  let xs := f.vars.dedup
  let indexed := f.zipIdx
  (xs.map variableId ++ indexed.map (fun q => clauseId q.2),
    xs.map bitDomain ++ indexed.flatMap constraints)

private theorem bit_key {f : CNF Nat} {x : Nat} (hx : x ∈ f.vars) : variableId x ∈ (build f).1 :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_dedup.mpr hx))

private theorem clause_key {f : CNF Nat} {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx) :
    clauseId q.2 ∈ (build f).1 := List.mem_append_right _ (List.mem_map_of_mem hq)

private theorem bit_entry {f : CNF Nat} {x : Nat} (hx : x ∈ f.vars) : bitDomain x ∈ (build f).2 :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_dedup.mpr hx))

private theorem row_entry {f : CNF Nat} {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx) :
    rowDomain q ∈ (build f).2 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_self⟩)

private theorem spoke_entry {f : CNF Nat} {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx)
    {x : Nat} (hx : x ∈ localVars q.1) : spoke q x ∈ (build f).2 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ (List.mem_map_of_mem hx)⟩)

private theorem variable_used {r : Clause Nat} {l : Literal Nat} (h : l ∈ r) : l.1 ∈ localVars r :=
  List.mem_dedup.mpr (List.mem_map_of_mem h)

private theorem local_source {f : CNF Nat} {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx)
    {x : Nat} (hx : x ∈ localVars q.1) : x ∈ f.vars := by
  obtain ⟨l,atRow,e⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
  have row : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)
  exact CNF.mem_vars.mpr ⟨q.1,row,l.2,by simpa only [← e,Prod.mk.eta] using atRow⟩

theorem relation_condition {s : SquareInput} {i j : Nat} {a b : Choice} :
    legalPair s i j a b = true ↔
      ∀ e ∈ s.2, e.1 = (i,j) → (a,b) ∈ e.2 := by
  unfold legalPair
  rw [List.all_eq_true]
  constructor
  · intro all e used shape
    exact List.contains_iff_mem.mp (by simpa only [shape,beq_self_eq_true,ite_true] using all e used)
  · intro all e used
    by_cases eq : e.1 = (i,j)
    · simpa only [eq,beq_self_eq_true,ite_true] using List.contains_iff_mem.mpr (all e used eq)
    · simp [eq]

theorem spoke_exact {f : CNF Nat} {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx)
    {x : Nat} (hx : x ∈ localVars q.1) (a b : Choice) :
    legalPair (build f) (clauseId q.2) (variableId x) a b = allowed q.1 x a b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro valid
    have h := relation_condition.mp valid (spoke q x) (spoke_entry hq hx) rfl
    exact (List.mem_filter.mp h).2
  · intro yes
    apply relation_condition.mpr
    intro e used ends
    rcases List.mem_append.mp used with bits | rows
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp bits
      exact (different _ _ (congrArg Prod.fst ends).symm).elim
    · obtain ⟨t,ht,there⟩ := List.mem_flatMap.mp rows
      rcases List.mem_cons.mp there with rfl | links
      · exact (different _ _ (congrArg Prod.snd ends)).elim
      · obtain ⟨y,_,rfl⟩ := List.mem_map.mp links
        have eqIdx : t.2 = q.2 := clause_injective (congrArg Prod.fst ends)
        have eqVar : y = x := variable_injective (congrArg Prod.snd ends)
        have first := List.mem_zipIdx_iff_getElem?.mp ht
        have second := List.mem_zipIdx_iff_getElem?.mp hq
        rw [eqIdx,second] at first
        have sameRow := Option.some.inj first
        exact List.mem_filter.mpr ⟨mem_choicePairs _,by simpa only [eqVar,← sameRow] using yes⟩

private theorem selected_lit {f : CNF Nat} {w : Nat → Choice} (model : SquareModel (build f) w)
    {q : Clause Nat × Nat} (hq : q ∈ f.zipIdx) :
    ∃ l, slot q.1 (w (clauseId q.2)) = some l := by
  have holds := model (clauseId q.2) (clause_key hq) (clauseId q.2) (clause_key hq)
  have chosen := relation_condition.mp holds _ (row_entry hq) rfl
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp chosen
  have aEq : a = w (clauseId q.2) := congrArg Prod.fst eq
  subst a
  have got := (List.mem_filter.mp ha).2
  cases h : slot q.1 (w (clauseId q.2)) with
  | none => simp [h] at got
  | some l => exact ⟨l,rfl⟩

theorem projection_exact {f : CNF Nat} {w : Nat → Choice} (model : SquareModel (build f) w) :
    f.eval (fun x => (w (variableId x)).2) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp hr
  let q : Clause Nat × Nat := (r,i)
  have used : q ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr seen
  obtain ⟨l,hl⟩ := selected_lit model used
  change slot r (w (clauseId i)) = some l at hl
  have inRow : l ∈ r := List.mem_of_getElem? hl
  have named := variable_used inRow
  have hx : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.mk.eta] using inRow⟩
  have link := model (clauseId i) (clause_key used) (variableId l.1) (bit_key hx)
  have bit : (w (variableId l.1)).2 = l.2 := by
    rw [spoke_exact used named] at link
    change allowed r l.1 (w (clauseId i)) (w (variableId l.1)) = true at link
    simp only [allowed,hl,bne_self_eq_false,Bool.false_or,Bool.and_eq_true_iff,beq_iff_eq] at link
    exact link.2.symm
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,bit⟩

theorem extension_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {a : Nat → Bool} (sat : f.eval a = true) :
    ∃ w, SquareModel (build f) w ∧ ∀ x, (w (variableId x)).2 = a x := by
  classical
  have witness (q : Clause Nat × Nat) (used : q ∈ f.zipIdx) :
      ∃ c l, slot q.1 c = some l ∧ a l.1 = l.2 := by
    have row : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
    obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ row)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hl
    have bounded := (List.getElem?_eq_some_iff.mp hk).1
    have small : k < 4 := by have maxWidth := width q.1 row; omega
    exact ⟨fromIndex ⟨k,small⟩,l,by simpa only [slot,choiceIndex_inverse] using hk,eq⟩
  let has (i : Nat) := ∃ (c : Choice) (l : Literal Nat) (r : Clause Nat),
    f[i]? = some r ∧ slot r c = some l ∧ a l.1 = l.2
  let put (i : Nat) : Choice := if h : has i then Classical.choose h else (false,false)
  let w (k : Nat) : Choice := if k%2 = 0 then (false,a (k/2)) else put (k/2)
  have readBit (x : Nat) : w (variableId x) = (false,a x) := by
    have mod : (2*x)%2 = 0 := by omega
    have div : (2*x)/2 = x := by omega
    simp [w,variableId,mod,div]
  have readClause {q : Clause Nat × Nat} (used : q ∈ f.zipIdx) :
      ∃ l, slot q.1 (w (clauseId q.2)) = some l ∧ a l.1 = l.2 := by
    have mod : (2*q.2+1)%2 ≠ 0 := by omega
    have div : (2*q.2+1)/2 = q.2 := by omega
    have key : w (clauseId q.2) = put q.2 := by simp only [w,clauseId,mod,ite_false,div]
    have row := List.mem_zipIdx_iff_getElem?.mp used
    have available : has q.2 := by
      obtain ⟨c,l,selected,truth⟩ := witness q used
      exact ⟨c,l,q.1,row,selected,truth⟩
    rw [key]
    simp only [put,dite_eq_left available]
    obtain ⟨l,r,found,selected,truth⟩ := Classical.choose_spec available
    rw [row] at found
    obtain rfl := Option.some.inj found
    exact ⟨l,selected,truth⟩
  refine ⟨w,?_,fun x => congrArg Prod.snd (readBit x)⟩
  intro i _ j _
  apply relation_condition.mpr
  intro e used ends
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
  rcases List.mem_append.mp used with bits | rows
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp bits
    change (w (variableId x),w (variableId x)) ∈ (bitDomain x).2
    rw [readBit]
    cases a x <;> simp [bitDomain]
  · obtain ⟨q,hq,inRows⟩ := List.mem_flatMap.mp rows
    obtain ⟨l,hl,assigned⟩ := readClause hq
    rcases List.mem_cons.mp inRows with rfl | far
    · change (w (clauseId q.2),w (clauseId q.2)) ∈ (rowDomain q).2
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_choices _,by simp [hl]⟩)
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp far
      change (w (clauseId q.2),w (variableId x)) ∈ (spoke q x).2
      rw [readBit]
      apply List.mem_filter.mpr
      refine ⟨mem_choicePairs _,?_⟩
      by_cases same : l.1 = x
      · simp [allowed,hl,← same,assigned]
      · simp [allowed,hl,same]

theorem build_exact (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (∃ w, SquareModel (build f) w) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,projection_exact h⟩
  · rintro ⟨a,h⟩
    obtain ⟨w,fit,_⟩ := extension_exact width h
    exact ⟨w,fit⟩

#print axioms spoke_exact
#print axioms projection_exact
#print axioms extension_exact
#print axioms build_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
