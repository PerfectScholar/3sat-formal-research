import AffineConditionalSyndromeWideCapacity

/-! Share row and column selectors across all literals of a wide disjunction. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid

open Cslib.Logic.PL CanonicalResidual.WideAuxiliary

def stride (m : Nat) : Nat := 2*m+1

def other (base m : Nat) : Nat := base + stride m

def work (base m i : Nat) : Nat := base+m+i

def links (base m i : Nat) : Clause Nat :=
  [(work base m i,false),(base+i,true),(work base m (i+1),true)]

def stripe (base m : Nat) : CNF Nat :=
  [(work base m 0,true)] :: [(work base m m,false)] :: (List.range m).map (links base m)

def cell (r : Clause Nat) (m base i j : Nat) : Clause Nat :=
  [(base+i,false),(other base m+j,false)] ++ (r[i*m+j]?).toList

def grid (r : Clause Nat) (m base : Nat) : CNF Nat :=
  (List.range m).flatMap fun i => (List.range m).map (cell r m base i)

def encode (r : Clause Nat) (m base : Nat) : CNF Nat :=
  stripe base m ++ stripe (other base m) m ++ grid r m base

def auxiliaries (m base : Nat) : Finset Nat := (List.range' base (2*stride m)).toFinset

theorem auxiliary_mem (m base v : Nat) :
    v ∈ auxiliaries m base ↔ base ≤ v ∧ v < base + 2*stride m := by
  simp [auxiliaries,List.mem_range'_1]

theorem auxiliary_count (m base : Nat) : (auxiliaries m base).card = 4*m+2 := by
  rw [auxiliaries,List.toFinset_card_of_nodup (List.nodup_range' ..),List.length_range']
  unfold stride
  omega

private theorem stripe_sound {a : Nat → Bool} {base m : Nat} (model : (stripe base m).eval a = true) :
    ∃ i < m, a (base+i) = true := by
  have holds := (CNF.eval_eq_true_iff ..).mp model
  have starts : a (work base m 0) = true := by
    have unit := holds [(work base m 0,true)] (by simp [stripe])
    simpa [Clause.eval_cons,Literal.eval] using unit
  have ends : a (work base m m) = false := by
    have unit := holds [(work base m m,false)] (by simp [stripe])
    simpa [Clause.eval_cons,Literal.eval] using unit
  by_contra none
  have forwards (i : Nat) (hi : i ≤ m) : a (work base m i) = true := by
    induction i with
    | zero => exact starts
    | succ i ih =>
      have atPrev := ih (by omega)
      have skipped : a (base+i) = false := Bool.eq_false_iff.mpr (fun yes => none ⟨i,by omega,yes⟩)
      have used : links base m i ∈ stripe base m := by
        have h := List.mem_map_of_mem (f := links base m) (List.mem_range.mpr (by omega : i < m))
        simp only [stripe,List.mem_cons]
        exact Or.inr (Or.inr h)
      have success := holds _ used
      simpa [links,Clause.eval_cons,Literal.eval,atPrev,skipped] using success
  have one := forwards m le_rfl
  simp [ends] at one

private theorem stripe_complete {a : Nat → Bool} {base m i : Nat} (inside : i < m)
    (tags : ∀ j < m, a (base+j) = (j == i))
    (states : ∀ j ≤ m, a (work base m j) = decide (j ≤ i)) :
    (stripe base m).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  simp only [stripe,List.mem_cons] at used
  rcases used with rfl | rfl | listed
  · simp [Clause.eval_cons,Literal.eval,states 0 (by omega)]
  · have off : ¬ m ≤ i := by omega
    simp [Clause.eval_cons,Literal.eval,states m le_rfl,off]
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp listed
    have small := List.mem_range.mp hj
    rw [links,Clause.eval_cons,Clause.eval_cons,Clause.eval_cons]
    simp only [Literal.eval,tags j small,states j (by omega),states (j+1) (by omega)]
    by_cases h : j ≤ i
    · by_cases same : j = i
      · simp [same]
      · have goes : j+1 ≤ i := by omega
        simp [h,goes]
    · simp [h]

private def stripeValue (base m chosen v : Nat) : Bool :=
  if v < base+m then v == base+chosen else decide (v ≤ work base m chosen)

private def fill (a : Nat → Bool) (m base i j v : Nat) : Bool :=
  if base ≤ v ∧ v < other base m then stripeValue base m i v
  else if other base m ≤ v ∧ v < other (other base m) m then stripeValue (other base m) m j v
  else a v

private theorem fill_outside (a : Nat → Bool) (m base i j v : Nat) (away : v ∉ auxiliaries m base) :
    fill a m base i j v = a v := by
  have away' := mt (auxiliary_mem m base v).mpr away
  unfold stride at away'
  have left : ¬ (base ≤ v ∧ v < other base m) := by
    unfold other stride
    omega
  have right : ¬ (other base m ≤ v ∧ v < other (other base m) m) := by
    unfold other stride
    omega
  simp [fill,left,right]

private theorem fill_left_tag (a : Nat → Bool) (m base i j k : Nat) (hk : k < m) :
    fill a m base i j (base+k) = (k == i) := by
  have left : base ≤ base+k ∧ base+k < other base m := by unfold other stride; omega
  simp [fill,left,stripeValue,hk]

private theorem fill_right_tag (a : Nat → Bool) (m base i j k : Nat) (hk : k < m) :
    fill a m base i j (other base m+k) = (k == j) := by
  have left : ¬ (base ≤ other base m+k ∧ other base m+k < other base m) := by omega
  have right : other base m ≤ other base m+k ∧ other base m+k < other (other base m) m := by
    unfold other stride
    omega
  rw [fill,ite_eq_right left,ite_eq_left right]
  simp [stripeValue,hk]

private theorem fill_left_state (a : Nat → Bool) (m base i j k : Nat) (hk : k ≤ m) :
    fill a m base i j (work base m k) = decide (k ≤ i) := by
  have left : base ≤ work base m k ∧ work base m k < other base m := by unfold work other stride; omega
  rw [fill,ite_eq_left left]
  simp [stripeValue,work]

private theorem fill_right_state (a : Nat → Bool) (m base i j k : Nat) (hk : k ≤ m) :
    fill a m base i j (work (other base m) m k) = decide (k ≤ j) := by
  have left : ¬ (base ≤ work (other base m) m k ∧ work (other base m) m k < other base m) := by
    unfold work
    omega
  have right : other base m ≤ work (other base m) m k ∧
      work (other base m) m k < other (other base m) m := by unfold work other stride; omega
  rw [fill,ite_eq_right left,ite_eq_left right]
  simp [stripeValue,work]

private theorem grid_mem {r : Clause Nat} {m base i j : Nat} (hi : i < m) (hj : j < m) :
    cell r m base i j ∈ grid r m base := by
  exact List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem (List.mem_range.mpr hj)⟩

private theorem stripe_width (base m : Nat) : ∀ r ∈ stripe base m, r.length ≤ 3 := by
  intro r used
  simp only [stripe,List.mem_cons] at used
  rcases used with rfl | rfl | listed
  · simp
  · simp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    simp [links]

theorem encode_width (r : Clause Nat) (m base : Nat) : ∀ c ∈ encode r m base, c.length ≤ 3 := by
  intro c used
  simp only [encode,List.mem_append] at used
  rcases used with (left | right) | ingrid
  · exact stripe_width base m c left
  · exact stripe_width (other base m) m c right
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp ingrid
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp row
    unfold cell
    cases r[i*m+j]? <;> simp

theorem encode_length (r : Clause Nat) (m base : Nat) :
    (encode r m base).length = m*m+2*m+4 := by
  simp [encode,stripe,grid,List.length_flatMap,List.map_const',List.sum_replicate]
  omega

private theorem grid_divMod {k m : Nat} (inside : k < m*m) :
    k/m < m ∧ k%m < m ∧ k/m*m+k%m = k := by
  have pos : 0 < m := Nat.pos_of_ne_zero (fun eq => by simp [eq] at inside)
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr inside,Nat.mod_lt _ pos,?_⟩
  simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k m

theorem encode_exact (r : Clause Nat) (m base : Nat) (space : r.length ≤ m*m)
    (fresh : ∀ l ∈ r, l.1 < base) : Represents (encode r m base) (auxiliaries m base) r := by
  intro a
  constructor
  · rintro ⟨b,agrees,model⟩
    have component (c : CNF Nat) (sub : c ⊆ encode r m base) : c.eval b = true :=
      (CNF.eval_eq_true_iff ..).mpr fun q hq => (CNF.eval_eq_true_iff ..).mp model q (sub hq)
    obtain ⟨i,hi,selectI⟩ := stripe_sound (component (stripe base m) (fun _ h => by simp [encode,h]))
    obtain ⟨j,hj,selectJ⟩ := stripe_sound (component (stripe (other base m) m) (fun _ h => by simp [encode,h]))
    have tested : (cell r m base i j).eval b = true :=
      (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ (grid_mem hi hj))
    cases h : r[i*m+j]? with
    | none => simp [cell,h,Clause.eval_cons,Literal.eval,selectI,selectJ] at tested
    | some l =>
      have external : l ∈ r := List.mem_of_getElem? h
      have away : l.1 ∉ auxiliaries m base := fun where_ =>
        Nat.not_le_of_lt (fresh l external) ((auxiliary_mem ..).mp where_).1
      have yes : b l.1 = l.2 := by
        simpa [cell,h,Clause.eval_cons,Literal.eval,selectI,selectJ] using tested
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,external,(agrees _ away).symm.trans yes⟩
  · intro model
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp model
    obtain ⟨k,loc⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨hi,hj,cellAt⟩ := grid_divMod ((List.getElem?_eq_some_iff.mp loc).1.trans_le space)
    let i := k/m
    let j := k%m
    let b := fill a m base i j
    have keep (v : Nat) (hv : v ∉ auxiliaries m base) : b v = a v := fill_outside a m base i j v hv
    have left := stripe_complete (a := b) (base := base) (i := i) hi
      (fun t ht => fill_left_tag a m base i j t ht) (fun t ht => fill_left_state a m base i j t ht)
    have right := stripe_complete (a := b) (base := other base m) (i := j) hj
      (fun t ht => fill_right_tag a m base i j t ht) (fun t ht => fill_right_state a m base i j t ht)
    refine ⟨b,keep,?_⟩
    simp only [encode,CNF.eval_append,left,right,Bool.true_and]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨u,hu,rows⟩ := List.mem_flatMap.mp used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rows
    have lu := fill_left_tag a m base i j u (List.mem_range.mp hu)
    have rv := fill_right_tag a m base i j v (List.mem_range.mp hv)
    change b (base+u) = (u == i) at lu
    change b (other base m+v) = (v == j) at rv
    by_cases eu : u = i
    · by_cases ev : v = j
      · subst u v
        have index : i*m+j = k := cellAt
        have away : l.1 ∉ auxiliaries m base := fun where_ =>
          Nat.not_le_of_lt (fresh l hl) ((auxiliary_mem ..).mp where_).1
        have yes := (keep l.1 away).trans on
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,by simp [cell,index,loc],yes⟩
      · have off : b (other base m+v) = false := rv.trans
          (Bool.eq_false_iff.mpr (fun h => ev (beq_iff_eq.mp h)))
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(other base m+v,false),by simp [cell],off⟩
    · have off : b (base+u) = false := lu.trans
        (Bool.eq_false_iff.mpr (fun h => eu (beq_iff_eq.mp h)))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(base+u,false),by simp [cell],off⟩

def scale (r : Clause Nat) : Nat := r.length.sqrt+1

def opening (r : Clause Nat) : Nat := ((r.map Prod.fst).foldl max 0)+1

private theorem fold_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem fold_max_member (xs : List Nat) (a v : Nat) (present : v ∈ xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at present
  | cons x xs ih =>
    rcases List.mem_cons.mp present with rfl | tail
    · exact (le_max_right a v).trans (fold_max_ge xs (max a v))
    · exact ih _ tail

theorem opening_fresh {r : Clause Nat} {l : Literal Nat} (present : l ∈ r) : l.1 < opening r :=
  Nat.lt_succ_of_le (fold_max_member _ 0 _ (List.mem_map_of_mem present))

def automatic (r : Clause Nat) : CNF Nat := encode r (scale r) (opening r)

theorem automatic_exact (r : Clause Nat) : Represents (automatic r) (auxiliaries (scale r) (opening r)) r :=
  encode_exact r _ _ (Nat.le_of_lt (Nat.lt_succ_sqrt _)) (fun _ => opening_fresh)

theorem automatic_width (r : Clause Nat) : ∀ c ∈ automatic r, c.length ≤ 3 :=
  encode_width r _ _

theorem automatic_count (r : Clause Nat) : (auxiliaries (scale r) (opening r)).card = 4*r.length.sqrt+6 := by
  rw [auxiliary_count]
  unfold scale
  omega

theorem automatic_size (r : Clause Nat) : (automatic r).length ≤ r.length+4*r.length.sqrt+7 := by
  rw [automatic,encode_length]
  have root := Nat.sqrt_le r.length
  unfold scale
  nlinarith

end BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid
