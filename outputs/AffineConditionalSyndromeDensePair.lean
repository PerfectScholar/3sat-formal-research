import AffineConditionalSyndromeNative

/-! Find full affine sums of two explicit blocks by counting in their common linear hull. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.DensePair

open Cslib Cslib.BitString
open scoped BigOperators

private theorem word_double {m : Nat} (x : Word m) : x + x = 0 := by
  funext i
  change x i + x i = (0 : Bool)
  cases x i <;> rfl

private theorem word_injective {m : Nat} {x y : Bits} (hx : x.length = m)
    (hy : y.length = m) (same : ofList m x = ofList m y) : x = y := by
  rw [← ofFn_ofList hx, ← ofFn_ofList hy, same]

theorem span_card_le (m : Nat) (vs : Options) :
    Nat.card (span m vs) ≤ 2 ^ vs.length := by
  classical
  let f (coef : Fin vs.length → Bool) : span m vs :=
    ⟨∑ j, coef j • ofList m vs[j],
      (span m vs).sum_mem (fun j _ => (span m vs).smul_mem _ (own_span _ (List.getElem_mem j.isLt)))⟩
  have onto : Function.Surjective f := by
    intro x
    have used : (x : Word m) ∈ span m vs := x.property
    change (x : Word m) ∈ Submodule.span Bool
      (Set.range fun j : Fin vs.length => ofList m vs[j]) at used
    rw [Submodule.mem_span_range_iff_exists_fun] at used
    obtain ⟨c, eq⟩ := used
    exact ⟨c, Subtype.ext eq⟩
  calc
    Nat.card (span m vs) ≤ Nat.card (Fin vs.length → Bool) :=
      Nat.card_le_card_of_surjective f onto
    _ = 2 ^ vs.length := by simp [Nat.card_eq_fintype_card]

theorem dense_sum {m : Nat} {xs ys gen : Options} {z : Word m}
    (wx : ∀ x ∈ xs, x.length = m) (wy : ∀ y ∈ ys, y.length = m)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (sx : ∀ x ∈ xs, ofList m x ∈ span m gen) (sy : ∀ y ∈ ys, ofList m y ∈ span m gen)
    (dense : 2 ^ gen.length < xs.length + ys.length) :
    (∃ x ∈ xs, ∃ y ∈ ys, ofList m x + ofList m y = z) ↔ z ∈ span m gen := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact (span m gen).add_mem (sx x hx) (sy y hy)
  · classical
    intro hz
    by_contra noPair
    let X := xs.toFinset
    let Y := ys.toFinset
    let inject : (↥X ⊕ ↥Y) → span m gen
      | .inl a => ⟨ofList m a.val, sx _ (List.mem_toFinset.mp a.property)⟩
      | .inr b => ⟨z + ofList m b.val, (span m gen).add_mem hz (sy _ (List.mem_toFinset.mp b.property))⟩
    have noCollision (a : X) (b : Y) (h : ofList m a.val = z + ofList m b.val) : False := by
      apply noPair
      refine ⟨a.val, List.mem_toFinset.mp a.property, b.val, List.mem_toFinset.mp b.property, ?_⟩
      rw [h, add_assoc, word_double, add_zero]
    have inj : Function.Injective inject := by
      intro a b eq
      have val := congrArg Subtype.val eq
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          congr 1
          exact Subtype.ext (word_injective (wx _ (List.mem_toFinset.mp a.property))
            (wx _ (List.mem_toFinset.mp b.property)) val)
        | inr b => exact (noCollision a b val).elim
      | inr a =>
        cases b with
        | inl b => exact (noCollision b a val.symm).elim
        | inr b =>
          congr 1
          exact Subtype.ext (word_injective (wy _ (List.mem_toFinset.mp a.property))
            (wy _ (List.mem_toFinset.mp b.property)) (add_left_cancel val))
    have bound := (Nat.card_le_card_of_injective inject inj).trans (span_card_le m gen)
    have sizeX : Fintype.card ↥X = xs.length :=
      (Fintype.card_coe X).trans (List.toFinset_card_of_nodup nx)
    have sizeY : Fintype.card ↥Y = ys.length :=
      (Fintype.card_coe Y).trans (List.toFinset_card_of_nodup ny)
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, sizeX, sizeY] at bound
    omega

def extend (kept : Options) (v : Bits) : Options :=
  if inSpan kept v then kept else v :: kept

def hull (rows : Options) : Options := rows.foldl extend []

private theorem span_le_of_members {m : Nat} {rows : Options} {S : Submodule Bool (Word m)}
    (inside : ∀ v ∈ rows, ofList m v ∈ S) : span m rows ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact inside _ (List.getElem_mem j.isLt)

private theorem extend_covers {m : Nat} {kept : Options} {v : Bits} (width : v.length = m) :
    span m kept ≤ span m (extend kept v) ∧ ofList m v ∈ span m (extend kept v) := by
  by_cases yes : inSpan kept v = true
  · have used := (inSpan_exact ..).mp yes
    rw [width] at used
    simpa [extend, yes] using used
  · simp only [extend, yes]
    exact ⟨span_mono _ (fun _ h => List.mem_cons_of_mem _ h), own_span _ List.mem_cons_self⟩

private theorem fold_covers {m : Nat} (rows kept : Options) (width : ∀ v ∈ rows, v.length = m) :
    span m kept ≤ span m (rows.foldl extend kept) ∧
      ∀ v ∈ rows, ofList m v ∈ span m (rows.foldl extend kept) := by
  induction rows generalizing kept with
  | nil => simp
  | cons v rows ih =>
    have h := extend_covers (kept := kept) (width v List.mem_cons_self)
    have tail := ih (extend kept v) (fun w hw => width w (List.mem_cons_of_mem v hw))
    refine ⟨h.1.trans tail.1, ?_⟩
    simpa only [List.forall_mem_cons, List.foldl_cons] using And.intro (tail.1 h.2) tail.2

theorem hull_covers {m : Nat} {rows : Options} (width : ∀ v ∈ rows, v.length = m) :
    span m rows ≤ span m (hull rows) :=
  span_le_of_members (fold_covers rows [] width).2

abbrev Pair := Options × Options
abbrev AffineBlock := Bits × Options

def anchor (xs : Options) : Bits := xs.headD []

def normalize (m : Nat) (xs : Options) : Options :=
  (xs.map (fun v => listXor m [v, anchor xs])).eraseDupsBy (fun x y => decide (x = y))

theorem normalize_mem {m : Nat} {xs : Options} {v : Bits} :
    v ∈ normalize m xs ↔ ∃ a ∈ xs, listXor m [a, anchor xs] = v := by
  simp only [normalize, List.mem_eraseDupsBy_eq, List.mem_map]

private theorem normalize_width {m : Nat} {xs : Options} {v : Bits} (used : v ∈ normalize m xs) :
    v.length = m := by
  obtain ⟨a, ha, rfl⟩ := normalize_mem.mp used
  exact length_listXor ..

def summarize (m : Nat) (p : Pair) : AffineBlock :=
  (listXor m [anchor p.1, anchor p.2], hull (normalize m p.1 ++ normalize m p.2))

def dense (m : Nat) (p : Pair) : Bool :=
  decide (2 ^ (summarize m p).2.length < (normalize m p.1).length + (normalize m p.2).length)

theorem dense_pair_exact {m : Nat} {p : Pair} {z : Word m} (ok : dense m p = true) :
    (∃ x ∈ p.1, ∃ y ∈ p.2, ofList m x + ofList m y = z) ↔
      z + ofList m (summarize m p).1 ∈ span m (summarize m p).2 := by
  let xs := normalize m p.1
  let ys := normalize m p.2
  have covers : span m (xs ++ ys) ≤ span m (summarize m p).2 :=
    hull_covers (fun v h => (List.mem_append.mp h).elim normalize_width normalize_width)
  have squared : (∃ x ∈ xs, ∃ y ∈ ys,
      ofList m x + ofList m y = z + ofList m (summarize m p).1) ↔
      z + ofList m (summarize m p).1 ∈ span m (summarize m p).2 :=
    dense_sum (fun _ => normalize_width) (fun _ => normalize_width)
      (List.nodup_eraseDupsBy_eq _) (List.nodup_eraseDupsBy_eq _)
      (fun x hx => covers (own_span m (List.mem_append_left _ hx)))
      (fun y hy => covers (own_span m (List.mem_append_right _ hy)))
      (of_decide_eq_true ok)
  rw [← squared]
  have sumShift (x y : Bits) :
      ofList m (listXor m [x, anchor p.1]) + ofList m (listXor m [y, anchor p.2]) =
        (ofList m x + ofList m y) + ofList m (summarize m p).1 := by
    simp only [summarize, ofList_listXor_pair]
    abel
  constructor
  · rintro ⟨x, hx, y, hy, same⟩
    exact ⟨_, normalize_mem.mpr ⟨x, hx, rfl⟩, _, normalize_mem.mpr ⟨y, hy, rfl⟩,
      (sumShift x y).trans (congrArg (· + ofList m (summarize m p).1) same)⟩
  · rintro ⟨v, hv, w, hw, same⟩
    obtain ⟨x, hx, rfl⟩ := normalize_mem.mp hv
    obtain ⟨y, hy, rfl⟩ := normalize_mem.mp hw
    exact ⟨x, hx, y, hy, add_right_cancel ((sumShift x y).symm.trans same)⟩

private theorem span_append (m : Nat) (xs ys : Options) :
    span m (xs ++ ys) = span m xs ⊔ span m ys := by
  apply le_antisymm
  · apply span_le_of_members
    intro v used
    exact (List.mem_append.mp used).elim
      (fun h => Submodule.mem_sup_left (own_span m h))
      (fun h => Submodule.mem_sup_right (own_span m h))
  · exact sup_le (span_mono m (fun _ => List.mem_append_left _))
      (span_mono m (fun _ => List.mem_append_right _))

private theorem span_one (m : Nat) (v : Bits) :
    span m [v] = Submodule.span Bool {ofList m v} := by
  apply congrArg (Submodule.span Bool)
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have zero : j.val = 0 := by
      have bound : j.val < 1 := j.isLt
      omega
    rw [show j = (⟨0, by simp⟩ : Fin [v].length) from Fin.eq_of_val_eq zero]
    rfl
  · rintro rfl
    exact ⟨⟨0, by simp⟩, rfl⟩

private theorem span_cons_card {m : Nat} {v : Bits} {kept : Options}
    (fresh : ofList m v ∉ span m kept) :
    Nat.card (span m (v :: kept)) = 2 * Nat.card (span m kept) := by
  let H := span m kept
  let w := ofList m v
  have sub : H ≤ span m (v :: kept) := span_mono _ (fun _ => List.mem_cons_of_mem _)
  have hw : w ∈ span m (v :: kept) := own_span _ List.mem_cons_self
  let f : (↥H ⊕ ↥H) → span m (v :: kept)
    | .inl a => ⟨a.val, sub a.property⟩
    | .inr a => ⟨w + a.val, (span m (v :: kept)).add_mem hw (sub a.property)⟩
  have noCollision (a b : H) (equal : a.val = w + b.val) : False := by
    have sum := H.add_mem a.property b.property
    rw [equal, add_assoc, word_double, add_zero] at sum
    exact fresh sum
  have inject : Function.Injective f := by
    intro a b h
    have eq := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext eq)
      | inr b => exact (noCollision a b eq).elim
    | inr a =>
      cases b with
      | inl b => exact (noCollision b a eq.symm).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext (add_left_cancel eq))
  have onto : Function.Surjective f := by
    intro a
    have expand : span m (v :: kept) = Submodule.span Bool {w} ⊔ H :=
      (span_append m [v] kept).trans (congrArg (· ⊔ H) (span_one m v))
    have ha := (congrArg (fun S : Submodule Bool (Word m) => a.val ∈ S) expand).mp a.property
    obtain ⟨x, hx, y, hy, same⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    cases c
    · refine ⟨Sum.inl ⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      change y = a.val
      simpa only [← Bool.zero_eq_false, zero_smul, zero_add] using same
    · refine ⟨Sum.inr ⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      change w + y = a.val
      simpa only [← Bool.one_eq_true, one_smul] using same
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inject, onto⟩), Nat.card_sum, two_mul]

theorem hull_card {m : Nat} {rows : Options} (width : ∀ v ∈ rows, v.length = m) :
    Nat.card (span m (hull rows)) = 2 ^ (hull rows).length := by
  have fold (todo kept : Options) (good : Nat.card (span m kept) = 2 ^ kept.length)
      (width : ∀ v ∈ todo, v.length = m) :
      Nat.card (span m (todo.foldl extend kept)) = 2 ^ (todo.foldl extend kept).length := by
    induction todo generalizing kept with
    | nil => exact good
    | cons v todo ih =>
      apply ih (kept := extend kept v) _ (fun w hw => width w (List.mem_cons_of_mem _ hw))
      have size := width v List.mem_cons_self
      by_cases test : inSpan kept v = true
      · simpa [extend, test] using good
      · have fresh : ofList m v ∉ span m kept := by
          rw [← size, ← inSpan_exact]
          exact test
        have next : extend kept v = v :: kept := by simp [extend, test]
        rw [next, List.length_cons, span_cons_card fresh, good, pow_succ]
        exact Nat.mul_comm _ _
  apply fold rows [] _ width
  have bottom : span m [] = ⊥ := by simp [span, Set.range_eq_empty]
  rw [bottom]
  exact Nat.card_unique

theorem dense_exact_count (m : Nat) (p : Pair) :
    dense m p = true ↔ Nat.card (span m (summarize m p).2) <
      (normalize m p.1).length + (normalize m p.2).length := by
  have count : Nat.card (span m (summarize m p).2) = 2 ^ (summarize m p).2.length :=
    hull_card (fun _ h => (List.mem_append.mp h).elim normalize_width normalize_width)
  rw [count]
  simp [dense]

private theorem word_sum {m : Nat} (xs : Options) :
    ofList m (listXor m xs) = (xs.map (ofList m)).sum := by
  calc
    _ = ofList m (listXor m (List.ofFn fun j : Fin xs.length => xs[j])) := by
      exact congrArg (fun vs => ofList m (listXor m vs)) (@List.ofFn_getElem Bits xs).symm
    _ = _ := by
      rw [listXor_eq_ofFn_sum, ofList_ofFn, ← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map xs (ofList m))

def unpack (ps : List Pair) : Blocks :=
  ps.flatMap fun p => [p.1, p.2]

def shifts (m : Nat) (ps : List Pair) : Options :=
  ps.map fun p => (summarize m p).1

def columns (m : Nat) (ps : List Pair) : Options :=
  ps.flatMap fun p => (summarize m p).2

theorem all_dense_exact {m : Nat} {ps : List Pair} {z : Word m}
    (ok : ∀ p ∈ ps, dense m p = true) :
    z ∈ choices m (unpack ps) ↔
      z + (List.map (ofList m) (shifts m ps)).sum ∈ span m (columns m ps) := by
  induction ps generalizing z with
  | nil =>
    have bottom : span m [] = ⊥ := by simp [span, Set.range_eq_empty]
    change z = 0 ↔ z + 0 ∈ span m []
    simp [bottom]
  | cons p ps ih =>
    let a := ofList m (summarize m p).1
    let s := (List.map (ofList m) (shifts m ps)).sum
    let lhs := span m (summarize m p).2
    let rhs := span m (columns m ps)
    let tail (v : Word m) := ih (z := v) (fun q hq => ok q (List.mem_cons_of_mem p hq))
    let pair (v : Word m) := dense_pair_exact (z := v) (ok p List.mem_cons_self)
    rw [show (List.map (ofList m) (shifts m (p :: ps))).sum = a + s from rfl,
      show columns m (p :: ps) = (summarize m p).2 ++ columns m ps from rfl, span_append]
    change (∃ x ∈ p.1, ∃ v ∈ choices m (p.2 :: unpack ps), ofList m x + v = z) ↔
      z + (a + s) ∈ lhs ⊔ rhs
    constructor
    · rintro ⟨x, hx, _, ⟨y, hy, t, ht, rfl⟩, eq⟩
      let b := ofList m x + ofList m y
      have hb : b + a ∈ lhs := (pair b).mp ⟨x, hx, y, hy, rfl⟩
      have hr : t + s ∈ rhs := (tail t).mp ht
      apply Submodule.mem_sup.mpr
      refine ⟨_, hb, _, hr, ?_⟩
      have bz : b + t = z := by simpa only [b, add_assoc] using eq
      rw [← bz]
      abel
    · intro member
      obtain ⟨l, hl, r, hr, total⟩ := Submodule.mem_sup.mp member
      have left : (l + a) + a ∈ lhs := by rwa [add_assoc, word_double, add_zero]
      have right : (r + s) + s ∈ rhs := by rwa [add_assoc, word_double, add_zero]
      obtain ⟨x, hx, y, hy, sum⟩ := (pair (l + a)).mpr left
      refine ⟨x, hx, _, ⟨y, hy, r + s, (tail (r + s)).mpr right, rfl⟩, ?_⟩
      rw [← add_assoc, sum]
      calc
        (l + a) + (r + s) = (l + r) + (a + s) := by abel
        _ = z := by rw [total, add_assoc, word_double, add_zero]

private theorem choices_append {m : Nat} (xs ys : Blocks) (z : Word m) :
    z ∈ choices m (xs ++ ys) ↔ ∃ x ∈ choices m xs, ∃ y ∈ choices m ys, x + y = z := by
  induction xs generalizing z with
  | nil =>
    change z ∈ choices m ys ↔ ∃ x, x = 0 ∧ ∃ y ∈ choices m ys, x + y = z
    simp
  | cons v xs ih =>
    change (∃ b ∈ v, ∃ t ∈ choices m (xs ++ ys), ofList m b + t = z) ↔
      ∃ x ∈ choices m (v :: xs), ∃ y ∈ choices m ys, x + y = z
    constructor
    · rintro ⟨b, hb, t, ht, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := (ih t).mp ht
      exact ⟨_, ⟨b, hb, x, hx, rfl⟩, y, hy, add_assoc ..⟩
    · rintro ⟨_, ⟨b, hb, x, hx, rfl⟩, y, hy, rfl⟩
      exact ⟨b, hb, x + y, (ih (x + y)).mpr ⟨x, hx, y, hy, rfl⟩, (add_assoc ..).symm⟩

theorem dense_with_residual {m : Nat} {ps : List Pair} {rs : Blocks} {z : Word m}
    (ok : ∀ p ∈ ps, dense m p = true) :
    z ∈ choices m (unpack ps ++ rs) ↔
      ∃ r ∈ choices m rs,
        (z + r) + (List.map (ofList m) (shifts m ps)).sum ∈ span m (columns m ps) := by
  rw [choices_append]
  constructor
  · rintro ⟨x, hx, r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [add_assoc x, word_double, add_zero]
    exact (all_dense_exact ok).mp hx
  · rintro ⟨r, hr, h⟩
    exact ⟨z + r, (all_dense_exact ok).mpr h, r, hr, by rw [add_assoc, word_double, add_zero]⟩

def accepts (target : Bits) (ps : List Pair) : Option Bool :=
  if ps.all (dense target.length) then
    some (inSpan (columns target.length ps) (listXor target.length (target :: shifts target.length ps)))
  else none

theorem accepts_exact {target : Bits} {ps : List Pair} {b : Bool}
    (ok : accepts target ps = some b) :
    b = true ↔ ofList target.length target ∈ choices target.length (unpack ps) := by
  unfold accepts at ok
  split at ok
  · rename_i h
    cases ok
    rw [inSpan_exact, length_listXor, word_sum, List.map_cons, List.sum_cons]
    exact (all_dense_exact (List.all_eq_true.mp h)).symm
  · contradiction

end BooleanWitnessAlgebra.Conditional.Syndrome.DensePair
