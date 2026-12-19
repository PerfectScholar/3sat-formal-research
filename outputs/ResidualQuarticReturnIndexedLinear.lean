
import ResidualQuarticReturnIndexed
import ResidualCoveredPivotLinear

/-! In a linear ternary source, the four parents of a quartic return have a signed pair
that identifies each missing parent uniquely. -/
namespace CanonicalResidual.FourLiteralReturn.Indexed

open Cslib.Logic.PL
open ThreeLiteralClosure (Lit alphabet ordered ordered_idem in_ordered alphabet_contains)
open BoundedInputResolution (opposite without join learn)
open DistinctSupports (support support_mem)
open HornPair (LinearThree)

set_option maxHeartbeats 1800000

private theorem source_names {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (hr : r ∈ f) :
    (r.map Prod.fst).Nodup := (CanonicalResidual.CoveredPivot.Linear.exact_three shape r hr).2

private theorem opp_name (l : Lit) : (opposite l).1 = l.1 := rfl

private theorem opp_involution (l : Lit) : opposite (opposite l) = l := by
  obtain ⟨n,b⟩ := l
  cases b <;> rfl

private theorem opp_ne (l : Lit) : l ≠ opposite l := by
  obtain ⟨n,b⟩ := l
  cases b <;> simp [opposite]

private theorem parent_ne {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat} (hr : r ∈ f)
    {p : Lit} (hit : p ∈ r) (opposed : opposite p ∈ s) : r ≠ s := by
  intro eq
  exact opp_ne p (List.inj_on_of_nodup_map (source_names shape hr) hit (eq.symm ▸ opposed) rfl)

private theorem only_shared {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (different : r ≠ s)
    {u v : Nat} (uR : u ∈ support r) (uS : u ∈ support s)
    (vR : v ∈ support r) (vS : v ∈ support s) : u = v :=
  Finset.card_le_one.mp (shape.2 r hr s hs different) u (Finset.mem_inter.mpr ⟨uR,uS⟩)
    v (Finset.mem_inter.mpr ⟨vR,vS⟩)

private theorem support_of_lit {r : Clause Nat} {l : Lit} (h : l ∈ r) : l.1 ∈ support r :=
  support_mem.mpr ⟨l,h,rfl⟩

private theorem parent_slots {r : Clause Nat} {p : Lit} (hr : p ∈ r) (size : r.length = 3) :
    ∃ x y, r.Perm [p,x,y] := by
  have order := List.perm_cons_erase hr
  have two : (r.erase p).length = 2 := by
    have cap := order.length_eq
    simp only [List.length_cons] at cap
    omega
  cases erased : r.erase p with
  | nil => simp [erased] at two
  | cons x tail =>
    cases tail with
    | nil => simp [erased] at two
    | cons y rest =>
      have empty : rest = [] := by rw [erased] at two; simpa using two
      subst rest
      exact ⟨x,y,erased ▸ order⟩

private theorem map_join {r s : Clause Nat} {p x y z w : Lit}
    (rShape : r.Perm [p,x,y]) (sShape : s.Perm [opposite p,z,w])
    (px : p.1 ≠ x.1) (py : p.1 ≠ y.1) (pz : p.1 ≠ z.1) (pw : p.1 ≠ w.1) :
    (join r s p).Perm [x,y,z,w] := by
  have diff {l m : Lit} (h : l.1 ≠ m.1) : l ≠ m := fun eq => h (congrArg Prod.fst eq)
  have left := rShape.filter (· != p)
  have right := sShape.filter (· != opposite p)
  have inLeft : ([p,x,y] : Clause Nat).filter (· != p) = [x,y] := by
    simp [diff px.symm,diff py.symm]
  have inRight : ([opposite p,z,w] : Clause Nat).filter (· != opposite p) = [z,w] := by
    have hZ : z ≠ opposite p := diff pz.symm
    have hW : w ≠ opposite p := diff pw.symm
    simp [hZ,hW]
  rw [inLeft] at left
  rw [inRight] at right
  exact left.append right

private theorem filter_keeps {f : CNF Nat} {r : Clause Nat}
    (h : r ⊆ alphabet f) (unique : r.Nodup) : (ordered (alphabet f) r).Perm r :=
  (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) unique).mpr
    (fun _ => in_ordered.trans (and_iff_right_of_imp (fun hR => h hR)))

private theorem quartic_origin {f : CNF Nat} (shape : LinearThree f) {row : Clause Nat}
    (seen : row ∈ FourLiteralReturn.quartic f) :
    ∃ p x y z w : Lit, (p,x,y) ∈ index f ∧ (opposite p,z,w) ∈ index f ∧
      ([p,x,y,z,w].map Prod.fst).Nodup ∧ row.Perm [x,y,z,w] := by
  obtain ⟨size,raw,used,rfl⟩ := FourLiteralReturn.mem_quartic.mp seen
  rcases List.mem_append.mp used with old | newer
  · have cap : (ordered (alphabet f) raw).Nodup := (List.nodup_dedup f.flatten).filter _
    have lim : (ordered (alphabet f) raw).length ≤ raw.length :=
      cap.length_le_of_subset (fun _ hr => (in_ordered.mp hr).2)
    rw [size,(shape.1 raw old).1] at lim
    omega
  · obtain ⟨r,hr,stage⟩ := List.mem_flatMap.mp newer
    obtain ⟨s,hs,found⟩ := List.mem_flatMap.mp stage
    obtain ⟨p,source,rfl⟩ := List.mem_map.mp found
    obtain ⟨left,rightTest⟩ := List.mem_filter.mp source
    have right := List.contains_iff_mem.mp rightTest
    have different := parent_ne shape hr left right
    obtain ⟨x,y,rShape⟩ := parent_slots left (shape.1 r hr).1
    obtain ⟨z,w,sShape⟩ := parent_slots right (shape.1 s hs).1
    have leftNames := (rShape.map Prod.fst).nodup_iff.mp (source_names shape hr)
    have rightNames := (sShape.map Prod.fst).nodup_iff.mp (source_names shape hs)
    simp only [List.map_cons,List.map_nil,opp_name,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at leftNames rightNames
    have between (v k : Lit) (vAt : v ∈ [x,y]) (kAt : k ∈ [z,w]) : v.1 ≠ k.1 := by
      intro eq
      have atR : v ∈ r := rShape.mem_iff.mpr (List.mem_cons_of_mem _ vAt)
      have atS : k ∈ s := sShape.mem_iff.mpr (List.mem_cons_of_mem _ kAt)
      have pName : p.1 ∈ support s := support_of_lit (l := opposite p) right
      have same := only_shared shape hr hs different (support_of_lit left) pName
        (support_of_lit atR) (eq.symm ▸ support_of_lit atS)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at vAt
      rcases vAt with rfl | rfl
      · exact leftNames.1.1 same
      · exact leftNames.1.2 same
    have nd : ([p,x,y,z,w].map Prod.fst).Nodup := by
      simp [leftNames.1.1,leftNames.1.2,leftNames.2,rightNames.1.1,rightNames.1.2,rightNames.2,
        between x z (by simp) (by simp),between x w (by simp) (by simp),
        between y z (by simp) (by simp),between y w (by simp) (by simp)]
    have original := map_join rShape sShape leftNames.1.1 leftNames.1.2 rightNames.1.1 rightNames.1.2
    have rawNames := (original.map Prod.fst).nodup_iff.mpr (List.nodup_cons.mp nd).2
    have live : join r s p ⊆ alphabet f := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact ThreeLiteralClosure.alphabet_contains hr (List.mem_filter.mp hl).1
      · exact ThreeLiteralClosure.alphabet_contains hs (List.mem_filter.mp hl).1
    exact ⟨p,x,y,z,w,mem_index.mpr ⟨r,hr,rShape⟩,mem_index.mpr ⟨s,hs,sShape⟩,nd,
      (filter_keeps live (rawNames.of_map _)).trans original⟩

private theorem view_permute {f : CNF Nat} {a b : View}
    (ha : a ∈ index f) (perm : a.row.Perm b.row) : b ∈ index f := by
  obtain ⟨r,hr,old⟩ := mem_index.mp ha
  exact mem_index.mpr ⟨r,hr,old.trans perm⟩

private theorem move_first (p t a : Lit) :
    (View.row (p,t,a)).Perm (View.row (t,p,a)) := List.Perm.swap _ _ _

private theorem move_second (p t a : Lit) :
    (View.row (p,a,t)).Perm (View.row (p,t,a)) := (List.Perm.swap _ _ _).cons _

private structure Rooted (f : CNF Nat) (row : Clause Nat) (t : Lit) where
  pivot : Lit
  face : Lit
  left : Lit
  right : Lit
  near : (t,pivot,face) ∈ index f
  far : (opposite pivot,left,right) ∈ index f
  unique : ([pivot,t,face,left,right].map Prod.fst).Nodup
  picked : (without t row).Perm [face,left,right]

private theorem delete_first {row : Clause Nat} {t a b c : Lit} (order : row.Perm [t,a,b,c])
    (nd : ([t,a,b,c].map Prod.fst).Nodup) : (without t row).Perm [a,b,c] := by
  have all := order.filter (· != t)
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have diff {l : Lit} (h : t.1 ≠ l.1) : l ≠ t := fun eq => h (congrArg Prod.fst eq.symm)
  have reduced : ([t,a,b,c] : Clause Nat).filter (· != t) = [a,b,c] := by
    simp [diff nd.1.1,diff nd.1.2.1,diff nd.1.2.2]
  rw [reduced] at all
  exact all

private def rootLeft {f : CNF Nat} {row : Clause Nat} {p t a b c : Lit}
    (left : (p,t,a) ∈ index f) (right : (opposite p,b,c) ∈ index f)
    (nd : ([p,t,a,b,c].map Prod.fst).Nodup) (order : row.Perm [t,a,b,c]) : Rooted f row t :=
  ⟨p,a,b,c,view_permute left (move_first ..),right,nd,delete_first order (List.nodup_cons.mp nd).2⟩

private theorem rotate_four (a b c d : Lit) :
    ([a,b,c,d] : Clause Nat).Perm [c,d,a,b] := List.perm_append_comm (l₁ := [a,b]) (l₂ := [c,d])

private theorem root_quartic {f : CNF Nat} (shape : LinearThree f) {row : Clause Nat}
    (h : row ∈ FourLiteralReturn.quartic f) {t : Lit} (atRow : t ∈ row) :
    Nonempty (Rooted f row t) := by
  obtain ⟨p,x,y,z,w,left,right,nd,order⟩ := quartic_origin shape h
  have place := order.mem_iff.mp atRow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at place
  rcases place with h | h | h | h
  · subst t
    exact ⟨rootLeft left right nd order⟩
  · subst t
    have swap : ([x,y,z,w] : Clause Nat).Perm [y,x,z,w] := List.Perm.swap _ _ _
    exact ⟨rootLeft (view_permute left (move_second ..)) right
      ((swap.cons p).map Prod.fst |>.nodup_iff.mp nd) (order.trans swap)⟩
  · subst t
    have shift := rotate_four x y z w
    have swapped : (opposite (opposite p),x,y) ∈ index f := by simpa only [opp_involution] using left
    exact ⟨rootLeft right swapped ((shift.cons p).map Prod.fst |>.nodup_iff.mp nd) (order.trans shift)⟩
  · subst t
    have shift : ([x,y,z,w] : Clause Nat).Perm [w,z,x,y] :=
      (rotate_four x y z w).trans (List.Perm.swap _ _ _)
    have swapped : (opposite (opposite p),x,y) ∈ index f := by simpa only [opp_involution] using left
    exact ⟨rootLeft (view_permute right (move_second ..)) swapped
      ((shift.cons p).map Prod.fst |>.nodup_iff.mp nd) (order.trans shift)⟩

private theorem lookup_unique {f : CNF Nat} (shape : LinearThree f) {a b c : Lit}
    (offer : (a,b,c) ∈ index f) (apart : a.1 ≠ b.1) : third (index f) a b = some c := by
  unfold third
  cases picked : (index f).find? (hasPair a b) with
  | none => exact ((List.find?_eq_none.mp picked) _ offer (by simp [hasPair])).elim
  | some v =>
    obtain ⟨x,y,z⟩ := v
    have takePair := List.find?_some (p := hasPair a b) picked
    simp only [hasPair,Bool.and_eq_true,beq_iff_eq] at takePair
    obtain ⟨rfl,rfl⟩ := takePair
    obtain ⟨r,hr,p⟩ := mem_index.mp offer
    obtain ⟨s,hs,q⟩ := mem_index.mp (List.mem_of_find?_eq_some picked)
    have shared : r = s := by
      by_contra diff
      exact apart (only_shared shape hr hs diff
        (support_of_lit (p.mem_iff.mpr (by simp [View.row])))
        (support_of_lit (q.mem_iff.mpr (by simp [View.row])))
        (support_of_lit (p.mem_iff.mpr (by simp [View.row])))
        (support_of_lit (q.mem_iff.mpr (by simp [View.row]))))
    subst s
    have rest := (p.symm.trans q).cons_inv.cons_inv.mem_iff (a := c)
    have eq : c = z := List.mem_singleton.mp (rest.mp List.mem_cons_self)
    simp [eq]

private theorem side_tail {f : CNF Nat} {row : Clause Nat} {t : Lit} (w : Rooted f row t)
    {b : Lit} (seen : b ∈ without t row) (apart : b ≠ w.face) :
    ∃ c : Lit, (opposite w.pivot,b,c) ∈ index f ∧
      ([w.pivot,t,w.face,b,c].map Prod.fst).Nodup ∧ (without t row).Perm [w.face,b,c] := by
  have located := w.picked.mem_iff.mp seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at located
  rcases located.resolve_left apart with eq | eq
  · subst b
    exact ⟨w.right,w.far,w.unique,w.picked⟩
  · subst b
    have reorder : ([w.face,w.left,w.right] : Clause Nat).Perm [w.face,w.right,w.left] :=
      (List.Perm.swap _ _ _).cons _
    have nd := ((reorder.cons t |>.cons w.pivot).map Prod.fst).nodup_iff.mp w.unique
    exact ⟨w.left,view_permute w.far (move_second ..),nd,w.picked.trans reorder⟩

private theorem ordered_congr {letters a b : Clause Nat} (same : ∀ l, l ∈ a ↔ l ∈ b) :
    ordered letters a = ordered letters b := by
  apply List.filter_congr
  intro l _
  exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem,same])

private theorem old_key_fixed (letters raw : Clause Nat) (p : Lit) :
    ordered letters (without p (ordered letters raw)) = without p (ordered letters raw) := by
  have commute : without p (ordered letters raw) = ordered letters (without p raw) := by
    simp only [without,ordered,List.filter_filter]
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]
  rw [commute,ordered_idem]

theorem recover_complete {f : CNF Nat} (shape : LinearThree f) :
    FourLiteralReturn.recover f ⊆ recover f := by
  intro out seen
  obtain ⟨v,r,s,hr,hs,tr,ts,lr,ls⟩ := FourLiteralReturn.recover_iff.mp seen
  let t : Lit := (v,false)
  have flip : opposite t = (v,true) := rfl
  obtain ⟨a⟩ := root_quartic shape hr tr
  obtain ⟨b⟩ := root_quartic shape hs ts
  obtain ⟨i,hi,left⟩ := mem_index.mp a.near
  obtain ⟨j,hj,right⟩ := mem_index.mp b.near
  have tLeft : t ∈ i := left.mem_iff.mpr (by simp [View.row,t])
  have tRight : opposite t ∈ j := right.mem_iff.mpr (by simp [View.row,flip])
  have tName : t.1 ∈ support j := support_of_lit (l := opposite t) tRight
  have apart := parent_ne shape hi tLeft tRight
  have aLit : a.face ∈ i := left.mem_iff.mpr (by simp [View.row])
  have bLit : b.face ∈ j := right.mem_iff.mpr (by simp [View.row])
  have aAway : a.face ≠ b.face := by
    intro eq
    have same := only_shared shape hi hj apart (support_of_lit tLeft) tName
      (support_of_lit aLit) (eq.symm ▸ support_of_lit bLit)
    have localNames := a.unique
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at localNames
    exact localNames.2.1.1 same
  have cross : a.pivot.1 ≠ b.pivot.1 := by
    intro eq
    have pIn : a.pivot ∈ i := left.mem_iff.mpr (by simp [View.row])
    have qIn : b.pivot ∈ j := right.mem_iff.mpr (by simp [View.row])
    have same := only_shared shape hi hj apart (support_of_lit tLeft) tName
      (support_of_lit pIn) (eq.symm ▸ support_of_lit qIn)
    have localNames := a.unique
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at localNames
    exact localNames.1.1 same.symm
  have aOut : a.face ∈ out := lr ▸ (a.picked.mem_iff.mpr (by simp))
  have bOut : b.face ∈ out := ls ▸ (b.picked.mem_iff.mpr (by simp))
  obtain ⟨c,useLeft,ndLeft,permLeft⟩ := side_tail a (lr.symm ▸ bOut) aAway.symm
  obtain ⟨d,useRight,ndRight,permRight⟩ := side_tail b (ls.symm ▸ aOut) aAway
  have agrees : ([a.face,b.face,c] : Clause Nat).Perm [a.face,b.face,d] := by
    exact ((lr ▸ permLeft).symm.trans (ls ▸ permRight)).trans (List.Perm.swap _ _ _)
  have same := (agrees.cons_inv.cons_inv.mem_iff (a := c)).mp List.mem_cons_self
  obtain rfl := List.mem_singleton.mp same
  have four : (names t a.pivot b.pivot a.face b.face c).Nodup := by
    simp only [names,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at ndLeft ndRight ⊢
    grind
  have leftFind := lookup_unique shape useLeft (by
    simp only [opp_name]
    intro eq
    have nd := ndLeft
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    tauto)
  have rightFind := lookup_unique shape useRight (by
    simp only [opp_name]
    intro eq
    have nd := ndRight
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    tauto)
  have got : query (index f) (t,a.pivot,a.face) (opposite t,b.pivot,b.face) =
      some [a.face,b.face,c] := by
    simp [query,leftFind,rightFind,(distinct_iff ..).mpr four]
  have oldFixed : ordered (alphabet f) out = out := by
    obtain ⟨_,c,hc,rfl⟩ := FourLiteralReturn.mem_quartic.mp hr
    rw [← lr]
    exact old_key_fixed ..
  apply mem_recover.mpr
  refine ⟨_,a.near,_,b.near,_,got,?_⟩
  have order : out.Perm [a.face,b.face,c] := lr ▸ permLeft
  exact (ordered_congr (fun l => (order.mem_iff (a := l)).symm)).trans oldFixed

private theorem raw_quartic {f : CNF Nat} {p t a b c : Lit}
    (near : (t,p,a) ∈ index f) (far : (opposite p,b,c) ∈ index f)
    (unique : ([p,t,a,b,c].map Prod.fst).Nodup) :
    let q := ordered (alphabet f) [t,a,b,c]
    q ∈ FourLiteralReturn.quartic f ∧ t ∈ q ∧
      without t q = ordered (alphabet f) [a,b,c] := by
  obtain ⟨r,hr,rShape⟩ := mem_index.mp (view_permute near (move_first t p a))
  obtain ⟨s,hs,sShape⟩ := mem_index.mp far
  have pIn : p ∈ r := rShape.mem_iff.mpr (by simp [View.row])
  have oppIn : opposite p ∈ s := sShape.mem_iff.mpr (by simp [View.row])
  have der : join r s p ∈ learn f 1 := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨s,hs,
      List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨pIn,List.contains_iff_mem.mpr oppIn⟩,rfl⟩⟩⟩)
  have nd := unique
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have order := map_join rShape sShape nd.1.1 nd.1.2.1 nd.1.2.2.1 nd.1.2.2.2
  have live : [t,a,b,c] ⊆ alphabet f := by
    intro l hl
    rcases List.mem_append.mp (order.mem_iff.mpr hl) with one | other
    · exact alphabet_contains hr (List.mem_filter.mp one).1
    · exact alphabet_contains hs (List.mem_filter.mp other).1
  have kept := filter_keeps live ((List.nodup_cons.mp unique).2.of_map _)
  have same : ordered (alphabet f) (join r s p) = ordered (alphabet f) [t,a,b,c] :=
    ordered_congr (fun l => order.mem_iff)
  refine ⟨FourLiteralReturn.mem_quartic.mpr ⟨kept.length_eq,_,der,same⟩,
    kept.mem_iff.mpr List.mem_cons_self,?_⟩
  have deleted := delete_first kept (List.nodup_cons.mp unique).2
  exact (old_key_fixed ..).symm.trans (ordered_congr (fun l => deleted.mem_iff))

theorem recover_sub_old (f : CNF Nat) : recover f ⊆ FourLiteralReturn.recover f := by
  intro row hr
  obtain ⟨a,ha,b,hb,out,hit,rfl⟩ := mem_recover.mp hr
  obtain ⟨c,sign,farA,farB,nd,rfl⟩ := query_spec hit
  have firstNd : ([a.2.1,a.1,a.2.2,b.2.2,c].map Prod.fst).Nodup := by
    simp only [names,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    grind
  have secondNd : ([b.2.1,b.1,b.2.2,a.2.2,c].map Prod.fst).Nodup := by
    simp only [names,List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    rw [sign,opp_name]
    grind
  obtain ⟨rowA,tA,outA⟩ := raw_quartic ha farA firstNd
  obtain ⟨rowB,tB,outB⟩ := raw_quartic hb farB secondNd
  have order : ordered (alphabet f) [b.2.2,a.2.2,c] = ordered (alphabet f) [a.2.2,b.2.2,c] :=
    ordered_congr (fun l => (List.Perm.swap _ _ _).mem_iff)
  let v := a.1.1
  cases bit : a.1.2
  · have tagA : a.1 = (v,false) := Prod.ext rfl bit
    have tagB : b.1 = (v,true) := by rw [sign,tagA]; rfl
    rw [tagA] at rowA tA outA
    rw [tagB] at rowB tB outB
    exact FourLiteralReturn.recover_iff.mpr ⟨v,_,_,rowA,rowB,tA,tB,outA,outB.trans order⟩
  · have tagA : a.1 = (v,true) := Prod.ext rfl bit
    have tagB : b.1 = (v,false) := by rw [sign,tagA]; rfl
    rw [tagA] at rowA tA outA
    rw [tagB] at rowB tB outB
    exact FourLiteralReturn.recover_iff.mpr ⟨v,_,_,rowB,rowA,tB,tA,outB.trans order,outA⟩

theorem recover_same {f : CNF Nat} (shape : LinearThree f) (r : Clause Nat) :
    r ∈ recover f ↔ r ∈ FourLiteralReturn.recover f :=
  ⟨fun h => recover_sub_old f h,fun h => recover_complete shape h⟩

#print axioms recover_complete
#print axioms recover_same

end CanonicalResidual.FourLiteralReturn.Indexed
