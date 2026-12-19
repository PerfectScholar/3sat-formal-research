import AffineConditionalSyndromeFiberLinear

/-! Test joint affine saturation by counting missing mass in local hulls. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

def normalized (m : Nat) (bs : Blocks) : Blocks := bs.map (DensePair.normalize m)

def bases (xs : Blocks) : Blocks := xs.map DensePair.hull

def rankTotal (xs : Blocks) : Nat := ((bases xs).map List.length).sum

def missing (R n r : Nat) : Nat := (2 ^ r - n) * 2 ^ (R-r)

def expense (xs : Blocks) : Nat :=
  (xs.map fun b => missing (rankTotal xs) b.length (DensePair.hull b).length).sum

def recognizes (m : Nat) (bs : Blocks) : Bool :=
  let xs := normalized m bs
  redundant (bases xs) && decide (expense xs < 2 ^ rankTotal xs)

private theorem normalize_width {m : Nat} {bs : Blocks} :
    ∀ b ∈ normalized m bs, ∀ v ∈ b, v.length = m := by
  intro _ hb v used
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb
  obtain ⟨a,ha,rfl⟩ := DensePair.normalize_mem.mp used
  exact length_listXor ..

private theorem normalize_nodup {m : Nat} {bs : Blocks} :
    ∀ b ∈ normalized m bs, b.Nodup := by
  intro _ hb
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
  exact List.nodup_eraseDupsBy_eq _

private theorem hull_source (todo kept : Options) :
    todo.foldl DensePair.extend kept ⊆ todo ++ kept := by
  induction todo generalizing kept with
  | nil => exact fun _ h => h
  | cons v todo ih =>
    intro a ha
    have marked := List.mem_append.mp (ih _ ha)
    apply List.mem_cons.mpr
    rcases marked with here | ext
    · exact Or.inr (List.mem_append_left _ here)
    · unfold DensePair.extend at ext
      split at ext
      · exact Or.inr (List.mem_append_right _ ext)
      · exact (List.mem_cons.mp ext).imp_right (List.mem_append_right _)

private theorem hull_width {m : Nat} {xs : Blocks} (wide : ∀ b ∈ xs, ∀ v ∈ b, v.length = m) :
    ∀ b ∈ bases xs, ∀ v ∈ b, v.length = m := by
  intro _ hb v hv
  obtain ⟨b,here,rfl⟩ := List.mem_map.mp hb
  exact wide b here v (by simpa using hull_source b [] hv)

private theorem choices_indexed (m : Nat) (bs : Blocks) (z : Word m) :
    z ∈ choices m bs ↔ ∃ u : Fin bs.length → Bits, (∀ i, u i ∈ bs[i.val]) ∧
      (∑ i, ofList m (u i)) = z := by
  induction bs generalizing z with
  | nil =>
    change z = 0 ↔ ∃ u : Fin 0 → Bits, (∀ i, u i ∈ ([] : Blocks)[i.val]) ∧ (∑ i, ofList m (u i)) = z
    simp [eq_comm]
  | cons b bs ih =>
    constructor
    · rintro ⟨a,ha,y,hy,eq⟩
      obtain ⟨u,shown,total⟩ := (ih y).mp hy
      refine ⟨Fin.cons a u,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using shown j
      · change (∑ i : Fin (bs.length+1), ofList m ((Fin.cons a u : Fin (bs.length+1) → Bits) i)) = z
        rw [Fin.sum_univ_succ,Fin.cons_zero]
        simp only [Fin.cons_succ,total,eq]
    · rintro ⟨u,shown,total⟩
      let tail := fun i : Fin bs.length => u i.succ
      refine ⟨u 0,shown 0,∑ i, ofList m (tail i), (ih _).mpr ⟨tail,fun i => shown i.succ,rfl⟩,?_⟩
      have split := Fin.sum_univ_succ (fun i : Fin (bs.length+1) => ofList m (u i))
      exact split.symm.trans total

theorem normalized_cover_using {m : Nat} {bs : Blocks} (z : Word m)
    (supply :
      let xs := normalized m bs
      let gs := bases xs
      ∀ allowed : ∀ i : Fin gs.length, Finset (LocalSpace m gs i),
        (∀ i, (allowed i).card = (xs.getD i.val []).length) →
        (∀ i : Fin gs.length, Nat.card (LocalSpace m gs i) = 2 ^ gs[i.val].length) →
        (∀ b ∈ gs, ∀ v ∈ b, v.length = m) →
        z ∈ span m gs.flatten →
        ∃ v : Vectors m gs, sumMap m gs v = z ∧ ∀ i, v i ∈ allowed i) :
    z ∈ choices m (normalized m bs) ↔ z ∈ span m (bases (normalized m bs)).flatten := by
  classical
  let xs := normalized m bs
  let gs := bases xs
  have order : gs.length = xs.length := List.length_map _
  let ix (i : Fin gs.length) : Fin xs.length := i.cast order
  have local_eq (i : Fin gs.length) : gs[i.val] = DensePair.hull xs[(ix i).val] := by
    exact List.getElem_map ..
  have localCover (i : Fin gs.length) (v : Bits) (used : v ∈ xs[(ix i).val]) :
      ofList m v ∈ LocalSpace m gs i := by
    rw [show LocalSpace m gs i = span m (DensePair.hull xs[(ix i).val]) from congrArg (span m) (local_eq i)]
    exact DensePair.hull_covers (normalize_width _ (List.getElem_mem (ix i).isLt)) (own_span m used)
  let encode (i : Fin gs.length) : ↥(xs[(ix i).val].toFinset) ↪ LocalSpace m gs i :=
    { toFun := fun v => ⟨ofList m v.val,localCover i _ (List.mem_toFinset.mp v.property)⟩
      inj' := by
        intro a b eq
        have ha := normalize_width _ (List.getElem_mem (ix i).isLt) _ (List.mem_toFinset.mp a.property)
        have hb := normalize_width _ (List.getElem_mem (ix i).isLt) _ (List.mem_toFinset.mp b.property)
        have same : ofList m a.val = ofList m b.val := congrArg Subtype.val eq
        apply Subtype.ext
        rw [← ofFn_ofList ha,← ofFn_ofList hb,same] }
  let allowed (i : Fin gs.length) : Finset (LocalSpace m gs i) := Finset.univ.map (encode i)
  have allowedSize (i : Fin gs.length) : (allowed i).card = xs[(ix i).val].length := by
    change (Finset.univ.map (encode i)).card = _
    rw [Finset.card_map,Finset.card_univ,Fintype.card_coe,List.toFinset_card_of_nodup]
    exact normalize_nodup _ (List.getElem_mem (ix i).isLt)
  have localCard (i : Fin gs.length) : Nat.card (LocalSpace m gs i) = 2 ^ gs[i.val].length := by
    change Nat.card (span m gs[i.val]) = _
    rw [local_eq]
    exact DensePair.hull_card (normalize_width _ (List.getElem_mem (ix i).isLt))
  constructor
  · intro possible
    obtain ⟨u,chosen,eq⟩ := (choices_indexed m xs z).mp possible
    let v : Vectors m gs := fun i => ⟨ofList m (u (ix i)), localCover i _ (chosen (ix i))⟩
    rw [← range_sum]
    refine LinearMap.mem_range.mpr ⟨v,?_⟩
    change (∑ i : Fin gs.length, ofList m (u (ix i))) = z
    rw [← eq]
    exact Fintype.sum_equiv (Fin.castOrderIso order).toEquiv _ _ (fun _ => rfl)
  · intro inside
    have sizes (i : Fin gs.length) : (allowed i).card = (xs.getD i.val []).length := by
      have inside : i.val < xs.length := (ix i).isLt
      exact (allowedSize i).trans (congrArg List.length (List.getD_eq_getElem xs [] inside).symm)
    obtain ⟨v,total,allowedAll⟩ := supply allowed sizes localCard (hull_width normalize_width) inside
    have witness (i : Fin gs.length) : ∃ a ∈ xs[(ix i).val], ofList m a = (v i : Word m) := by
      obtain ⟨a,_,equal⟩ := Finset.mem_map.mp (allowedAll i)
      exact ⟨a.val,List.mem_toFinset.mp a.property,congrArg Subtype.val equal⟩
    choose a ha ha' using witness
    let u (i : Fin xs.length) := a (i.cast order.symm)
    apply (choices_indexed m xs z).mpr
    refine ⟨u,fun i => ?_,?_⟩
    · exact ha (i.cast order.symm)
    · rw [← total]
      change (∑ i : Fin xs.length, ofList m (u i)) = ∑ i : Fin gs.length, (v i : Word m)
      apply Fintype.sum_equiv (Fin.castOrderIso order.symm).toEquiv
      intro i
      exact ha' (i.cast order.symm)

theorem local_scale {m : Nat} (xs : Blocks)
    (localCard : ∀ i : Fin (bases xs).length,
      Nat.card (LocalSpace m (bases xs) i) = 2 ^ (bases xs)[i.val].length)
    (i : Fin (bases xs).length) :
    Nat.card (LocalSpace m (bases xs) i) * 2 ^ (rankTotal xs - (bases xs)[i.val].length) =
      2 ^ rankTotal xs := by
  have enough : (bases xs)[i.val].length ≤ rankTotal xs :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))
  rw [localCard,← pow_add,Nat.add_sub_of_le enough]

theorem expense_exact {m : Nat} (xs : Blocks)
    (allowed : ∀ i : Fin (bases xs).length, Finset (LocalSpace m (bases xs) i))
    (sizes : ∀ i, (allowed i).card = (xs.getD i.val []).length)
    (localCard : ∀ i : Fin (bases xs).length,
      Nat.card (LocalSpace m (bases xs) i) = 2 ^ (bases xs)[i.val].length) :
    (∑ i, (Nat.card (LocalSpace m (bases xs) i) - (allowed i).card) *
      2 ^ (rankTotal xs - (bases xs)[i.val].length)) = expense xs := by
  let gs := bases xs
  have order : gs.length = xs.length := List.length_map _
  let ix (i : Fin gs.length) : Fin xs.length := i.cast order
  have got (i : Fin gs.length) : xs.getD i.val [] = xs[(ix i).val] :=
    List.getD_eq_getElem _ _ (ix i).isLt
  have local_eq (i : Fin gs.length) : gs[i.val] = DensePair.hull xs[(ix i).val] := List.getElem_map ..
  change (∑ i : Fin gs.length, (Nat.card (LocalSpace m gs i) - (allowed i).card) *
    2 ^ (rankTotal xs - gs[i.val].length)) = _
  unfold expense
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply Fintype.sum_equiv (Fin.castOrderIso order).toEquiv
  intro i
  rw [localCard i,sizes i,got i,local_eq i]
  rfl

theorem normalized_cover {m : Nat} {bs : Blocks} (ok : recognizes m bs = true) (z : Word m) :
    z ∈ choices m (normalized m bs) ↔ z ∈ span m (bases (normalized m bs)).flatten := by
  apply normalized_cover_using z
  dsimp only
  intro allowed sizes localCard wide inside
  let xs := normalized m bs
  let gs := bases xs
  have tested := Bool.and_eq_true_iff.mp ok
  exact cover_fibre z inside (kernel_variation wide tested.1) allowed
    (fun i : Fin gs.length => 2 ^ (rankTotal xs - gs[i.val].length)) (2^rankTotal xs)
    (local_scale xs localCard) ((expense_exact xs allowed sizes localCard).symm ▸ of_decide_eq_true tested.2)

private theorem cancel_word {m : Nat} (w : Word m) : w + w = 0 := by
  funext i
  change w i + w i = (0 : Bool)
  cases w i <;> rfl

theorem shift_choices (m : Nat) (bs : Blocks) (z : Word m) :
    z ∈ choices m bs ↔ z + (bs.map (ofList m ∘ DensePair.anchor)).sum ∈
      choices m (normalized m bs) := by
  induction bs generalizing z with
  | nil =>
    change z = 0 ↔ z + 0 = 0
    rw [add_zero]
  | cons b rest ih =>
    let s := (rest.map (ofList m ∘ DensePair.anchor)).sum
    let a := ofList m (DensePair.anchor b)
    change (∃ v ∈ b, ∃ w ∈ choices m rest, ofList m v + w = z) ↔
      ∃ x ∈ DensePair.normalize m b, ∃ y ∈ choices m (normalized m rest),
        ofList m x + y = z + (a+s)
    constructor
    · rintro ⟨v,hv,w,hw,rfl⟩
      refine ⟨_,DensePair.normalize_mem.mpr ⟨v,hv,rfl⟩,w+s,(ih w).mp hw,?_⟩
      rw [ofList_listXor_pair]
      change (ofList m v + a) + (w+s) = _
      abel
    · rintro ⟨x,hx,y,hy,eq⟩
      obtain ⟨v,hv,rfl⟩ := DensePair.normalize_mem.mp hx
      have undo : (y+s)+s = y := by rw [add_assoc,cancel_word,add_zero]
      have original : y+s ∈ choices m rest := (ih (y+s)).mpr (undo.symm ▸ hy)
      refine ⟨v,hv,y+s,original,?_⟩
      apply add_right_cancel (b := a+s)
      rw [← eq,ofList_listXor_pair]
      change (ofList m v + (y+s)) + (a+s) = (ofList m v+a)+y
      calc
        _ = (ofList m v+a)+y+(s+s) := by abel
        _ = _ := by rw [cancel_word,add_zero]

theorem joint_cover {m : Nat} {bs : Blocks} (ok : recognizes m bs = true) (z : Word m) :
    z ∈ choices m bs ↔ z + (bs.map (ofList m ∘ DensePair.anchor)).sum ∈
      span m (bases (normalized m bs)).flatten :=
  (shift_choices m bs z).trans (normalized_cover ok _)

theorem xor_read {m : Nat} (xs : Options) :
    ofList m (listXor m xs) = (xs.map (ofList m)).sum := by
  calc
    _ = ofList m (listXor m (List.ofFn fun j : Fin xs.length => xs[j])) :=
      congrArg (fun vs => ofList m (listXor m vs)) (@List.ofFn_getElem Bits xs).symm
    _ = _ := by
      rw [listXor_eq_ofFn_sum,ofList_ofFn,← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map xs (ofList m))

def checkSpan (q : Instance) : Bool :=
  inSpan (bases (normalized q.1.length q.2)).flatten
    (listXor q.1.length (q.1 :: q.2.map DensePair.anchor))

def ask (q : Instance) : Option Bool :=
  if recognizes q.1.length q.2 then some (checkSpan q)
  else none

theorem ask_exact {q : Instance} {b : Bool} (ok : ask q = some b) :
    b = true ↔ RePair.HasSum q := by
  unfold ask at ok
  split at ok
  · rename_i cleared
    cases ok
    change _ ↔ ofList q.1.length q.1 ∈ choices q.1.length q.2
    unfold checkSpan
    rw [inSpan_exact,length_listXor,xor_read,List.map_cons,List.sum_cons,List.map_map]
    exact (joint_cover cleared _).symm
  · contradiction

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
