import AffineConditionalSyndromeBoxScopePeel

/-! A union of faces, edges, and vertices of the Boolean 3-cube has a cheap full cover. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.CubeCost

open Finset
open scoped BigOperators

abbrev Point := Bool × Bool × Bool
abbrev Axis := Fin 3

def coord (p : Point) (i : Axis) : Bool := if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

def flip (p : Point) (i : Axis) : Point :=
  (if i = 0 then !p.1 else p.1, if i = 1 then !p.2.1 else p.2.1, if i = 2 then !p.2.2 else p.2.2)

def opposite (p : Point) : Point := (!p.1,!p.2.1,!p.2.2)

inductive Box where
  | empty
  | vertex (p : Point)
  | edge (p : Point) (i : Axis)
  | face (i : Axis) (b : Bool)
  deriving DecidableEq

def edgePoints (p : Point) (i : Axis) : Finset Point := {p,flip p i}

def region : Box → Finset Point
  | .empty => ∅
  | .vertex p => {p}
  | .edge p i => edgePoints p i
  | .face i b => univ.filter fun p => coord p i = b

def price : Box → Nat
  | .empty | .vertex _ => 0
  | .edge _ _ => 1
  | .face _ _ => 2

def Reaches (box : α → Box) (rows : List α) (p : Point) : Prop :=
  ∃ r ∈ rows, p ∈ region (box r)

def Covers (box : α → Box) (rows : List α) : Prop := ∀ p, Reaches box rows p

private theorem flip_twice (p : Point) (i : Axis) : flip (flip p i) i = p := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

private theorem flip_ne (p : Point) (i : Axis) : flip p i ≠ p := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

private theorem edge_card (p : Point) (i : Axis) : (edgePoints p i).card = 2 := by
  simp [edgePoints,Ne.symm (flip_ne p i)]

private theorem reanchor {p q : Point} {i : Axis} (used : p ∈ edgePoints q i) :
    edgePoints q i = edgePoints p i := by
  simp only [edgePoints,mem_insert,mem_singleton] at used
  rcases used with rfl | rfl
  · rfl
  · rw [edgePoints,edgePoints,flip_twice]
    exact pair_comm _ _

private theorem opposite_edge (p : Point) (i j : Axis) :
    Disjoint (edgePoints p i) (edgePoints (opposite p) j) := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> cases c <;> decide

private theorem opposite_away (p : Point) (i : Axis) : p ∉ edgePoints (opposite p) i := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

private theorem edge_completes (p q : Point) (i : Axis)
    (same : ∀ j : Axis, j ≠ i → coord q j = coord p j) : q ∈ edgePoints p i := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  fin_cases i
  · have hy := same 1 (by decide)
    have hz := same 2 (by decide)
    cases a <;> cases x <;> simp_all [coord,edgePoints,flip]
  · have hx := same 0 (by decide)
    have hz := same 2 (by decide)
    cases b <;> cases y <;> simp_all [coord,edgePoints,flip]
  · have hx := same 0 (by decide)
    have hy := same 1 (by decide)
    cases c <;> cases z <;> simp_all [coord,edgePoints,flip]

private theorem take_many (rel : α → β → Prop) (cost : α → Nat) (rows : List α) (points : Finset β)
    (cap : Nat) (can : ∀ p ∈ points, ∃ r ∈ rows, rel r p ∧ cost r ≤ cap) :
    ∃ selected : List α, selected ⊆ rows ∧ (selected.map cost).sum ≤ cap * points.card ∧
      ∀ p ∈ points, ∃ r ∈ selected, rel r p := by
  classical
  induction points using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert p ps absent ih =>
    obtain ⟨s,subS,costS,yesS⟩ := ih fun q hq => can q (mem_insert_of_mem hq)
    obtain ⟨r,hr,rp,costR⟩ := can p (mem_insert_self _ _)
    refine ⟨r::s,List.cons_subset.mpr ⟨hr,subS⟩,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,card_insert_of_notMem absent,Nat.mul_add,Nat.mul_one]
      omega
    · intro q hq
      rcases mem_insert.mp hq with rfl | others
      · exact ⟨r,List.mem_cons_self,rp⟩
      · obtain ⟨t,ht,tq⟩ := yesS q others
        exact ⟨t,List.mem_cons_of_mem _ ht,tq⟩

private theorem take_points (box : α → Box) (rows : List α) (points : Finset Point) (cap : Nat)
    (can : ∀ p ∈ points, ∃ r ∈ rows, p ∈ region (box r) ∧ price (box r) ≤ cap) :
    ∃ selected : List α, selected ⊆ rows ∧ (selected.map (price ∘ box)).sum ≤ cap * points.card ∧
      ∀ p ∈ points, Reaches box selected p :=
  take_many (fun r p => p ∈ region (box r)) (price ∘ box) rows points cap can

theorem combine_cover {box : α → Box} {rows first rest : List α}
    (hfirst : first ⊆ rows) (hrest : rest ⊆ rows)
    (cover : ∀ p, Reaches box first p ∨ Reaches box rest p) :
    first ++ rest ⊆ rows ∧ Covers box (first ++ rest) := by
  refine ⟨List.append_subset.mpr ⟨hfirst,hrest⟩,fun p => ?_⟩
  rcases cover p with ⟨r,hr,hit⟩ | ⟨r,hr,hit⟩
  · exact ⟨r,List.mem_append_left _ hr,hit⟩
  · exact ⟨r,List.mem_append_right _ hr,hit⟩

private theorem finish {box : α → Box} {rows seeds : List α} {todo : Finset Point}
    (inRows : seeds ⊆ rows) (cost : (seeds.map (price ∘ box)).sum + todo.card ≤ 6)
    (seen : ∀ p, p ∉ todo → Reaches box seeds p)
    (can : ∀ p ∈ todo, ∃ r ∈ rows, p ∈ region (box r) ∧ price (box r) ≤ 1) :
    ∃ picked : List α, picked ⊆ rows ∧ (picked.map (price ∘ box)).sum ≤ 6 ∧ Covers box picked := by
  obtain ⟨ts,sub,costT,hit⟩ := take_points box rows todo 1 can
  have built := combine_cover inRows sub (fun p => by
    by_cases need : p ∈ todo
    · exact Or.inr (hit p need)
    · exact Or.inl (seen p need))
  refine ⟨seeds++ts,built.1,?_,built.2⟩
  simp only [List.map_append,List.sum_append]
  omega

private theorem point_count : Fintype.card Point = 8 := by decide

private theorem no_faces (box : α → Box) (rows : List α)
    (absent : ∀ r ∈ rows, ∀ i b, box r ≠ .face i b) (complete : Covers box rows) :
    ∃ picked : List α, picked ⊆ rows ∧ (picked.map (price ∘ box)).sum ≤ 6 ∧ Covers box picked := by
  classical
  let free : Finset Point := univ.filter fun p => ∃ r ∈ rows, box r = .vertex p
  let todo := freeᶜ
  obtain ⟨zero,subZ,costZ,yesZ⟩ := take_points box rows free 0 (by
    intro p hp
    obtain ⟨r,hr,hb⟩ := (mem_filter.mp hp).2
    exact ⟨r,hr,by simp [hb,region,price]⟩)
  have base (p : Point) (h : p ∉ todo) : Reaches box zero p :=
    yesZ p (by simpa only [todo,mem_compl,not_not] using h)
  have edgeAt (p : Point) (hp : p ∈ todo) :
      ∃ r ∈ rows, ∃ q i, box r = .edge q i ∧ region (box r) = edgePoints p i := by
    obtain ⟨r,hr,hit⟩ := complete p
    cases kind : box r with
    | empty => simp [kind,region] at hit
    | vertex q =>
      have same : p = q := by simpa [kind,region] using hit
      subst q
      exact ((mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _,r,hr,kind⟩)).elim
    | edge q i =>
      have on : p ∈ edgePoints q i := by simpa [kind,region] using hit
      exact ⟨r,hr,q,i,kind,(congrArg region kind).trans (reanchor on)⟩
    | face i b => exact (absent r hr i b kind).elim
  have cheap (p : Point) (hp : p ∈ todo) : ∃ r ∈ rows, p ∈ region (box r) ∧ price (box r) ≤ 1 := by
    obtain ⟨r,hr,q,i,tag,same⟩ := edgeAt p hp
    exact ⟨r,hr,by rw [same]; simp [edgePoints],by simp [tag,price]⟩
  by_cases small : todo.card ≤ 6
  · exact finish subZ (by omega) base cheap
  have high : todo.card ≤ 8 := (card_le_card (subset_univ todo)).trans_eq (card_univ.trans point_count)
  by_cases seven : todo.card = 7
  · have single : (todoᶜ).card = 1 := by rw [card_compl,point_count,seven]
    obtain ⟨q,eqQ⟩ := card_eq_one.mp single
    have bound (p : Point) (away : p ≠ q) : p ∈ todo := by
      by_contra out
      have mem : p ∈ todoᶜ := mem_compl.mpr out
      exact away (by simpa [eqQ] using mem)
    have oppositeIn : opposite q ∈ todo := bound _ (by
      exact fun same => opposite_away q 0 (mem_insert.mpr (Or.inl same.symm)))
    obtain ⟨r,hr,rp,i,tag,same⟩ := edgeAt (opposite q) oppositeIn
    let paid := edgePoints (opposite q) i
    have subset : paid ⊆ todo := fun p hp => bound p (fun eq => by
      have hq : q ∈ paid := by simpa only [eq] using hp
      exact opposite_away q i hq)
    have left : (todo \ paid).card = 5 := by rw [card_sdiff_of_subset subset,edge_card,seven]
    refine finish (seeds := r::zero) (todo := todo \ paid) (List.cons_subset.mpr ⟨hr,subZ⟩) ?_ ?_ ?_
    · simp only [List.map_cons,List.sum_cons,Function.comp_apply,tag,price,left]
      omega
    · intro p no
      by_cases need : p ∈ todo
      · have inEdge : p ∈ paid := by by_contra out; exact no (mem_sdiff.mpr ⟨need,out⟩)
        exact ⟨r,List.mem_cons_self,same.symm ▸ inEdge⟩
      · obtain ⟨s,hs,hp⟩ := base p need
        exact ⟨s,List.mem_cons_of_mem _ hs,hp⟩
    · exact fun p hp => cheap p (mem_sdiff.mp hp).1
  · have eight : todo.card = 8 := by omega
    have whole : todo = univ := eq_univ_of_card todo (eight.trans point_count.symm)
    let p : Point := (false,false,false)
    obtain ⟨r,hr,rp,i,tagR,edgeR⟩ := edgeAt p (by simp [whole])
    obtain ⟨s,hs,sp,j,tagS,edgeS⟩ := edgeAt (opposite p) (by simp [whole])
    let paid := edgePoints p i ∪ edgePoints (opposite p) j
    have paidCard : paid.card = 4 := by
      rw [card_union_of_disjoint (opposite_edge p i j),edge_card,edge_card]
    have left : (todo \ paid).card = 4 := by rw [whole,← compl_eq_univ_sdiff,card_compl,point_count,paidCard]
    refine finish (seeds := [r,s]) (todo := todo \ paid)
      (List.cons_subset.mpr ⟨hr,by simpa using hs⟩) ?_ ?_ ?_
    · simp [tagR,tagS,price,left,Function.comp_apply]
    · intro q no
      have settled : q ∈ paid := by
        by_contra away
        exact no (mem_sdiff.mpr ⟨by simp [whole],away⟩)
      rcases mem_union.mp settled with left | right
      · exact ⟨r,by simp,edgeR.symm ▸ left⟩
      · exact ⟨s,by simp,edgeS.symm ▸ right⟩
    · exact fun q hq => cheap q (mem_sdiff.mp hq).1

private def faceAxes (summary : Axis → Option Bool) : Finset Axis := univ.filter fun i => (summary i).isSome

private def unclaimed (summary : Axis → Option Bool) : Finset Point :=
  univ.filter fun p => (List.finRange 3).all (fun i => summary i != some (coord p i))

private theorem unclaimed_iff (summary : Axis → Option Bool) (p : Point) :
    p ∈ unclaimed summary ↔ ∀ i b, summary i = some b → coord p i ≠ b := by
  simp only [unclaimed,mem_filter,mem_univ,true_and,List.all_eq_true,List.mem_finRange,true_implies,
    bne_iff_ne]
  exact ⟨fun h i b hs eq => h i (eq.symm ▸ hs),fun h i hs => h i _ hs rfl⟩

private def faceProfile (x y z : Option Bool) (i : Axis) : Option Bool :=
  if i = 0 then x else if i = 1 then y else z

private theorem face_count (summary : Axis → Option Bool) :
    (unclaimed summary).card = 2^(3-(faceAxes summary).card) := by
  have eq : summary = faceProfile (summary 0) (summary 1) (summary 2) := by
    funext i
    fin_cases i <;> rfl
  generalize summary 0 = x at eq
  generalize summary 1 = y at eq
  generalize summary 2 = z at eq
  rw [eq]
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> decide

private theorem full_profile {summary : Axis → Option Bool} (h : (faceAxes summary).card = 3) (i : Axis) :
    ∃ b, summary i = some b := by
  have whole : faceAxes summary = univ := eq_univ_of_card (faceAxes summary) (by simpa using h)
  have present : i ∈ faceAxes summary := by rw [whole]; exact mem_univ _
  cases eq : summary i with
  | none => simp [faceAxes,eq] at present
  | some b => exact ⟨b,rfl⟩

private theorem both_else (x y b : Bool) (hx : x ≠ b) (hy : y ≠ b) : x = y := by
  cases b <;> cases x <;> cases y <;> simp_all

theorem six_cover (box : α → Box) (rows : List α) (complete : Covers box rows) :
    ∃ picked : List α, picked ⊆ rows ∧ (picked.map (price ∘ box)).sum ≤ 6 ∧ Covers box picked := by
  classical
  by_cases opposing : ∃ i, ∃ r ∈ rows, ∃ s ∈ rows, box r = .face i false ∧ box s = .face i true
  · obtain ⟨i,r,hr,s,hs,hR,hS⟩ := opposing
    refine ⟨[r,s],List.cons_subset.mpr ⟨hr,by simpa using hs⟩,?_,fun p => ?_⟩
    · simp [hR,hS,price,Function.comp_apply]
    · cases b : coord p i with
      | false => exact ⟨r,by simp,by simp [hR,region,b]⟩
      | true => exact ⟨s,by simp,by simp [hS,region,b]⟩
  let haveFace (i : Axis) (b : Bool) := ∃ r ∈ rows, box r = .face i b
  let summary (i : Axis) : Option Bool :=
    if h : ∃ b, haveFace i b then some (Classical.choose h) else none
  have available {i : Axis} {b : Bool} (known : summary i = some b) : haveFace i b := by
    unfold summary at known
    split at known
    · exact (Option.some.inj known) ▸ Classical.choose_spec _
    · simp at known
  have profile {i : Axis} {b : Bool} (found : haveFace i b) : summary i = some b := by
    have yes : ∃ t, haveFace i t := ⟨b,found⟩
    change (if h : ∃ t, haveFace i t then some (Classical.choose h) else none) = some b
    rw [dite_eq_left yes]
    apply congrArg some
    have chosen := Classical.choose_spec yes
    obtain ⟨r,hr,tagR⟩ := chosen
    obtain ⟨s,hs,tagS⟩ := found
    have same (a b : Bool) (r s : α) (hr : r ∈ rows) (hs : s ∈ rows)
        (tagR : box r = .face i a) (tagS : box s = .face i b) : a = b := by
      cases a <;> cases b
      · rfl
      · exact (opposing ⟨i,r,hr,s,hs,tagR,tagS⟩).elim
      · exact (opposing ⟨i,s,hs,r,hr,tagS,tagR⟩).elim
      · rfl
    exact same _ _ r s hr hs tagR tagS
  let axes := faceAxes summary
  have maxAxes : axes.card ≤ 3 := (card_le_card (subset_univ axes)).trans (by simp)
  have count : (unclaimed summary).card = 2^(3-axes.card) := face_count summary
  by_cases zero : axes.card = 0
  · apply no_faces box rows (complete := complete)
    intro r hr i b tag
    have used : i ∈ axes := by simp [axes,faceAxes,profile ⟨r,hr,tag⟩]
    exact notMem_empty i ((card_eq_zero.mp zero) ▸ used)
  let rel (r : α) (i : Axis) := ∃ b, summary i = some b ∧ box r = .face i b
  have can (i : Axis) (hi : i ∈ axes) : ∃ r ∈ rows, rel r i ∧ price (box r) ≤ 2 := by
    have active := (mem_filter.mp hi).2
    cases h : summary i with
    | none => simp [h] at active
    | some b =>
      obtain ⟨r,hr,tag⟩ := available h
      exact ⟨r,hr,⟨b,h,tag⟩,by simp [tag,price]⟩
  obtain ⟨seeds,inRows,costS,seen⟩ := take_many rel (price ∘ box) rows axes 2 can
  have coverSeeds (p : Point) (outside : p ∉ unclaimed summary) : Reaches box seeds p := by
    have existsAxis : ∃ i, summary i = some (coord p i) := by
      by_contra none
      apply outside
      apply (unclaimed_iff summary p).mpr
      intro i b selected eq
      exact none ⟨i,eq.symm ▸ selected⟩
    obtain ⟨i,hi⟩ := existsAxis
    have inAxes : i ∈ axes := by simp [axes,faceAxes,hi]
    obtain ⟨r,hr,b,bv,tag⟩ := seen i inAxes
    have eq : coord p i = b := Option.some.inj (hi.symm.trans bv)
    exact ⟨r,hr,by simp [tag,region,eq]⟩
  have notFace {p : Point} (hp : p ∈ unclaimed summary) {r : α} (hr : r ∈ rows)
      (hit : p ∈ region (box r)) (i : Axis) (b : Bool) : box r ≠ .face i b := by
    intro tag
    have h := (unclaimed_iff summary p).mp hp i b (profile ⟨r,hr,tag⟩)
    exact h (by simpa [tag,region] using hit)
  by_cases three : axes.card = 3
  · have one : (unclaimed summary).card = 1 := by rw [count,three]; decide
    obtain ⟨p,single⟩ := card_eq_one.mp one
    have hp : p ∈ unclaimed summary := by simp [single]
    obtain ⟨r,hr,present⟩ := complete p
    cases tag : box r with
    | empty => simp [tag,region] at present
    | vertex q =>
      refine ⟨r::seeds,List.cons_subset.mpr ⟨hr,inRows⟩,?_,fun x => ?_⟩
      · simp only [List.map_cons,List.sum_cons,Function.comp_apply,tag,price,zero_add]
        omega
      · by_cases same : x = p
        · subst x; exact ⟨r,List.mem_cons_self,present⟩
        · obtain ⟨t,ht,on⟩ := coverSeeds x (by simp [single,same])
          exact ⟨t,List.mem_cons_of_mem _ ht,on⟩
    | edge q i =>
      have on : p ∈ edgePoints q i := by simpa [tag,region] using present
      have atP := reanchor on
      have ai : i ∈ axes := by
        obtain ⟨b,hb⟩ := full_profile three i
        simp [axes,faceAxes,hb]
      obtain ⟨others,inOthers,costO,seenO⟩ :=
        take_many rel (price ∘ box) rows (axes.erase i) 2 (fun j hj => can j (mem_of_mem_erase hj))
      rw [card_erase_of_mem ai,three] at costO
      refine ⟨r::others,List.cons_subset.mpr ⟨hr,inOthers⟩,?_,fun x => ?_⟩
      · simp only [List.map_cons,List.sum_cons,Function.comp_apply,tag,price]
        omega
      · by_cases already : Reaches box others x
        · obtain ⟨t,ht,on⟩ := already
          exact ⟨t,List.mem_cons_of_mem _ ht,on⟩
        · have agrees (j : Axis) (diff : j ≠ i) : coord x j = coord p j := by
            obtain ⟨b,hb⟩ := full_profile three j
            have hj : j ∈ axes := by simp [axes,faceAxes,hb]
            obtain ⟨t,ht,v,hv,tagT⟩ := seenO j (mem_erase.mpr ⟨diff,hj⟩)
            have vb : v = b := Option.some.inj (hv.symm.trans hb)
            have nx : coord x j ≠ b := by
              intro eq
              exact already ⟨t,ht,by simp [tagT,region,vb,eq]⟩
            have np := (unclaimed_iff summary p).mp hp j b hb
            exact both_else _ _ _ nx np
          refine ⟨r,List.mem_cons_self,?_⟩
          rw [tag,region,atP]
          exact edge_completes p x i agrees
    | face i b => exact (notFace hp hr present i b tag).elim
  · refine finish inRows ?_ coverSeeds (fun p hp => ?_)
    · have bound : 2*axes.card + 2^(3-axes.card) ≤ 6 := by
        have small : axes.card ≤ 2 := by omega
        have pos : 1 ≤ axes.card := by omega
        generalize axes.card = k at pos small ⊢
        interval_cases k <;> decide
      omega
    · obtain ⟨r,hr,hit⟩ := complete p
      refine ⟨r,hr,hit,?_⟩
      cases tag : box r with
      | empty => decide
      | vertex _ => simp [price]
      | edge _ _ => simp [price]
      | face i b => exact (notFace hp hr hit i b tag).elim

end BooleanWitnessAlgebra.Conditional.Syndrome.CubeCost
