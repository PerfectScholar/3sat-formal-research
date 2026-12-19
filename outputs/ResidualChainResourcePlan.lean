
import ResidualChainMatchingModelNative
import ResidualSemanticSupportChoiceMatching

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL
open ProjectionWidth.ChoicePair (Choice offer options offer_mem)
open SemanticSupport.ChoiceMatching (Tag Lists Matchable lists rowColors decideMatch decideMatch_exact
  representatives representatives_fit representatives_injective representatives_length)
open SemanticSupport.ChoiceMatching.Relations (Scheme verified tags label verified_iff discovers_scheme)
set_option maxHeartbeats 1900000

private abbrev Lit := Literal Nat

abbrev Work := CNF Nat × List Tag

def positiveRows (ds : Demands) : CNF Nat := ds.map (fun xs => xs.map (fun v => (v,true)))

def compatible (f : CNF Nat) (a b : Choice) : Bool := !clash f a.2.1 b.2.1

def work (f : CNF Nat) : Work :=
  let rows := positiveRows (demands f)
  (rows,tags (compatible f) (options rows.zipIdx))

def menus (w : Work) : Lists := lists w.2 w.1.zipIdx

def pickIndex (ts : List Tag) (row : Clause Nat × Nat) (color : Choice) : Nat :=
  ((row.1.zipIdx.find? (fun p => ts.contains (offer row p.1,color))).map Prod.snd).getD 0

def planNames (es : List Edge) (w : Work) (chosen : List Choice) : TrueNames :=
  (w.1.zipIdx.zip chosen).flatMap (fun p =>
    chosenNames es (p.1.1.map Prod.fst) (pickIndex w.2 p.1 p.2))

def reject (f : CNF Nat) : Bool :=
  let w := work f
  verified (compatible f) w.2 && !decideMatch (menus w)

def candidate (f : CNF Nat) : TrueNames :=
  let w := work f
  planNames (network f).1 w (representatives (menus w))

theorem palette_checked {f : CNF Nat} {color : Choice → Choice}
    (law : Scheme (compatible f) (options (work f).1.zipIdx) color) :
    verified (compatible f) (work f).2 = true :=
  discovers_scheme law

theorem menus_length (w : Work) : (menus w).length = w.1.length := by
  simp [menus,lists]

theorem rows_at (ds : Demands) {i : Nat} (hi : i < ds.length) :
    (positiveRows ds)[i]'(by simpa [positiveRows] using hi) = ds[i].map (fun v => (v,true)) := by simp [positiveRows]

theorem rowColor_agrees {f : CNF Nat} {d : Clause Nat × Nat} (hd : d ∈ (work f).1.zipIdx)
    {c : Choice} : c ∈ rowColors (work f).2 d ↔
      ∃ l ∈ d.1, label (compatible f) (options (work f).1.zipIdx) (offer d l) = c := by
  let rows := (work f).1
  let pool := options rows.zipIdx
  change c ∈ rowColors (tags (compatible f) pool) d ↔ _
  constructor
  · intro hit
    obtain ⟨t,ht,val⟩ := List.mem_map.mp hit
    obtain ⟨listed,idx⟩ := List.mem_filter.mp ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp listed
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    have unique : (rows.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    have same : r = d := ProjectionWidth.ChoicePair.eq_of_id unique hr hd (beq_iff_eq.mp idx)
    subst r
    exact ⟨l,hl,val⟩
  · rintro ⟨l,hl,rfl⟩
    have used : offer d l ∈ pool := offer_mem hd hl
    exact List.mem_map.mpr ⟨(offer d l,label (compatible f) pool (offer d l)),
      List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simp [offer]⟩,rfl⟩

private theorem tags_for_offer {f : CNF Nat} {d : Clause Nat × Nat} (hd : d ∈ (work f).1.zipIdx)
    {l : Lit} (hl : l ∈ d.1) (c : Choice) :
    (offer d l,c) ∈ (work f).2 ↔ label (compatible f) (options (work f).1.zipIdx) (offer d l) = c := by
  change (offer d l,c) ∈ tags (compatible f) (options (work f).1.zipIdx) ↔ _
  constructor
  · intro hit
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
    have ids : a = offer d l := congrArg Prod.fst eq
    subst a
    exact congrArg Prod.snd eq
  · intro h
    exact List.mem_map.mpr ⟨offer d l,offer_mem hd hl,Prod.ext rfl h⟩

theorem menus_member {f : CNF Nat} (i : Fin (work f).1.length) {c : Choice} :
    c ∈ (menus (work f))[i.val]'(by rw [menus_length]; exact i.isLt) ↔
      ∃ l ∈ (work f).1[i.val], label (compatible f) (options (work f).1.zipIdx) (i.val,l) = c := by
  let rows := (work f).1
  have hd : (rows[i.val],i.val) ∈ rows.zipIdx := SemanticSupport.ChoiceMatching.at_zip rows i
  simpa only [menus,lists,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,offer] using (rowColor_agrees (f := f) hd (c := c))

private theorem clash_sound {f : CNF Nat} {a : Nat → Bool} (satisfies : f.eval a = true)
    {x y : Nat} (onX : a x = true) (onY : a y = true) : clash f x y = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with xy | yx
  · have yes := (CNF.eval_eq_true_iff ..).mp satisfies _ (List.contains_iff_mem.mp xy)
    simp [Clause.eval_cons,Literal.eval,onX,onY] at yes
  · have yes := (CNF.eval_eq_true_iff ..).mp satisfies _ (List.contains_iff_mem.mp yx)
    simp [Clause.eval_cons,Literal.eval,onX,onY] at yes

theorem matching_necessary {f : CNF Nat} (checked : verified (compatible f) (work f).2 = true)
    {a : Nat → Bool} (satisfies : f.eval a = true) : Matchable (menus (work f)) := by
  classical
  let rows := (work f).1
  let ml := menus (work f)
  let pool := options rows.zipIdx
  have scheme : Scheme (compatible f) pool (label (compatible f) pool) :=
    (verified_iff _ _).mp checked
  have need (i : Fin rows.length) : ∃ l ∈ rows[i.val], a l.1 = true := by
    have less : i.val < (demands f).length := by simpa [rows,work,positiveRows] using i.isLt
    obtain ⟨x,hx,on⟩ := demands_sound satisfies _ (List.getElem_mem less)
    have rowEq : rows[i.val] = (demands f)[i.val].map (fun v => (v,true)) := rows_at _ less
    exact ⟨(x,true),rowEq.symm ▸ List.mem_map_of_mem hx,on⟩
  let chosen (i : Fin rows.length) := Classical.choose (need i)
  have valid (i : Fin rows.length) := Classical.choose_spec (need i)
  let index (i : Fin ml.length) : Fin rows.length := Fin.cast (menus_length _) i
  let color (i : Fin ml.length) := label (compatible f) pool (i.val,chosen (index i))
  let hd (i : Fin rows.length) := SemanticSupport.ChoiceMatching.at_zip rows i
  have poolAt (i : Fin ml.length) : (i.val,chosen (index i)) ∈ pool :=
    offer_mem (hd (index i)) (valid (index i)).1
  refine ⟨color,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    by_contra apart
    have compatOK : compatible f (i.val,chosen (index i)) (j.val,chosen (index j)) = true := by
      unfold compatible
      rw [clash_sound satisfies (valid (index i)).2 (valid (index j)).2]
      rfl
    have need := scheme _ (poolAt i) _ (poolAt j) apart
    change label (compatible f) pool (i.val,chosen (index i)) =
      label (compatible f) pool (j.val,chosen (index j)) at eq
    simp [compatOK,eq] at need
  · intro i
    exact (menus_member (index i)).mpr ⟨_,(valid (index i)).1,rfl⟩

theorem reject_sound {f : CNF Nat} (yes : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨check,no⟩ := Bool.and_eq_true_iff.mp yes
  have available := (decideMatch_exact _).mpr (matching_necessary check model)
  simp [available] at no

theorem pickIndex_checked {f : CNF Nat} {d : Clause Nat × Nat} (hd : d ∈ (work f).1.zipIdx)
    {c : Choice} (hc : c ∈ rowColors (work f).2 d) :
    ∃ h : pickIndex (work f).2 d c < d.1.length,
      label (compatible f) (options (work f).1.zipIdx) (offer d (getElem d.1 (pickIndex (work f).2 d c) h)) = c := by
  obtain ⟨l,hl,color⟩ := (rowColor_agrees hd).mp hc
  let predicate := fun p : Literal Nat × Nat => (work f).2.contains (offer d p.1,c)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hl
  have present : (d.1[j],j) ∈ d.1.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  have test : predicate (d.1[j],j) = true := by
    exact List.contains_iff_mem.mpr ((tags_for_offer hd (List.getElem_mem hj) c).mpr (eq.symm ▸ color))
  cases got : d.1.zipIdx.find? predicate with
  | none => exact ((List.find?_eq_none.mp got) _ present test).elim
  | some p =>
    have hit := List.mem_of_find?_eq_some got
    obtain ⟨bound,read⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hit)
    have seen : predicate p = true := List.find?_some got
    have choice : pickIndex (work f).2 d c = p.2 := by
      unfold pickIndex
      change ((d.1.zipIdx.find? predicate).map Prod.snd).getD 0 = p.2
      rw [got]
      rfl
    refine ⟨by rwa [choice],?_⟩
    have found : label (compatible f) (options (work f).1.zipIdx) (offer d p.1) = c :=
      (tags_for_offer hd ((read ▸ List.getElem_mem bound) : p.1 ∈ d.1) c).mp (List.contains_iff_mem.mp seen)
    simpa only [choice,read] using found

abbrev rowAt (rows : CNF Nat) (i : Fin rows.length) : Clause Nat × Nat := (rows[i.val],i.val)

def chosenColor (w : Work) (i : Nat) : Choice :=
  (representatives (menus w)).getD i (0,0,false)

theorem chosenColor_distinct {f : CNF Nat} (ok : Matchable (menus (work f)))
    (i j : Fin (work f).1.length) (apart : i ≠ j) :
    chosenColor (work f) i.val ≠ chosenColor (work f) j.val := by
  intro h
  have bound (i : Fin (work f).1.length) : i.val < (menus (work f)).length :=
    by rw [menus_length]; exact i.isLt
  have eq := representatives_injective ok
    (a₁ := ⟨i.val,bound i⟩) (a₂ := ⟨j.val,bound j⟩) h
  exact apart (Fin.ext (congrArg (fun v : Fin (menus (work f)).length => v.val) eq))

abbrev choicePos (f : CNF Nat) (i : Fin (work f).1.length) : Nat :=
  pickIndex (work f).2 (rowAt (work f).1 i) (chosenColor (work f) i.val)

theorem chosen_at {f : CNF Nat} (ok : Matchable (menus (work f))) (i : Fin (work f).1.length) :
    ∃ h : choicePos f i < (work f).1[i.val].length,
      label (compatible f) (options (work f).1.zipIdx)
        (i.val,(work f).1[i.val][(choicePos f i)]'h) = chosenColor (work f) i.val := by
  have bound : i.val < (menus (work f)).length := by rw [menus_length]; exact i.isLt
  have present := representatives_fit ok (⟨i.val,bound⟩ : Fin (menus (work f)).length)
  have used : chosenColor (work f) i.val ∈ rowColors (work f).2 (rowAt (work f).1 i) := by
    simpa only [chosenColor,menus,lists,rowAt,List.getElem_map,List.getElem_zipIdx,Nat.zero_add] using present
  exact pickIndex_checked (SemanticSupport.ChoiceMatching.at_zip _ i) used

theorem chosen_clash_false {f : CNF Nat} (verifiedShape : verified (compatible f) (work f).2 = true)
    (ok : Matchable (menus (work f))) {i j : Fin (work f).1.length} (apart : i ≠ j)
    (hi : choicePos f i < (work f).1[i.val].length) (hj : choicePos f j < (work f).1[j.val].length) :
    clash f ((work f).1[i.val][choicePos f i]'hi).1 ((work f).1[j.val][choicePos f j]'hj).1 = false := by
  let rows := (work f).1
  let a := (i.val,rows[i.val][choicePos f i]'hi)
  let b := (j.val,rows[j.val][choicePos f j]'hj)
  let pool := options rows.zipIdx
  have scheme : Scheme (compatible f) pool (label (compatible f) pool) :=
    (verified_iff _ _).mp verifiedShape
  have aIn : a ∈ pool := offer_mem (SemanticSupport.ChoiceMatching.at_zip rows i) (List.getElem_mem hi)
  have bIn : b ∈ pool := offer_mem (SemanticSupport.ChoiceMatching.at_zip rows j) (List.getElem_mem hj)
  obtain ⟨_,aEq⟩ := chosen_at ok i
  obtain ⟨_,bEq⟩ := chosen_at ok j
  have separated : label (compatible f) pool a ≠ label (compatible f) pool b := by
    change label (compatible f) pool (i.val,rows[i.val][choicePos f i]'hi) ≠
      label (compatible f) pool (j.val,rows[j.val][choicePos f j]'hj)
    rw [aEq,bEq]
    exact chosenColor_distinct ok i j apart
  have yes := scheme a aIn b bIn (fun eq => apart (Fin.ext eq))
  simp [separated,compatible,a,b] at yes
  exact yes

#print axioms reject_sound
#print axioms chosen_clash_false

end CanonicalResidual.ChainMatching.Resource
