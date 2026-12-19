import AffineConditionalSyndromeDensePairNative

/-! Compile a common free span to a linear remainder, and project explicit choices before joining. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient

open Cslib Cslib.BitString

abbrev Pivot := Nat × Bits
abbrev Program := List Pivot
abbrev Scan := Options × Program

def resize (m : Nat) (v : Bits) : Bits := listXor m [v, []]

@[simp] theorem resize_length (m : Nat) (v : Bits) : (resize m v).length = m :=
  length_listXor ..

@[simp] private theorem resize_read (m : Nat) (v : Bits) : ofList m (resize m v) = ofList m v := by
  have empty : ofList m [] = 0 := by funext j; rfl
  simp [resize, empty]

def cancel (i : Nat) (p v : Bits) : Bits :=
  if v.getD i false then listXor v.length [v, p] else v

@[simp] theorem cancel_length (i : Nat) (p v : Bits) : (cancel i p v).length = v.length := by
  unfold cancel
  split <;> simp

def scanStep (m : Nat) (s : Scan) (i : Nat) : Scan :=
  match s.1.find? (fun v => v.getD i false) with
  | none => s
  | some p =>
    let row := resize m p
    (s.1.map (cancel i row), s.2 ++ [(i, row)])

def build (m : Nat) (cols : Options) : Program :=
  ((List.range m).foldl (scanStep m) (cols.map (resize m), [])).2

def applyProgram (m : Nat) (ps : Program) (v : Bits) : Bits :=
  ps.foldl (fun w p => cancel p.1 p.2 w) (resize m v)

private def coord (m i : Nat) : Word m →ₗ[Bool] Bool :=
  if h : i < m then LinearMap.proj (⟨i, h⟩ : Fin m) else 0

private theorem coord_read (m i : Nat) (v : Bits) (hv : v.length = m) :
    coord m i (ofList m v) = v.getD i false := by
  by_cases inRange : i < m
  · simp [coord, inRange, ofList]
  · have outside : v.length ≤ i := by omega
    simp [coord, inRange, outside, Bool.zero_eq_false]

private def cancelMap (m i : Nat) (p : Bits) : Word m →ₗ[Bool] Word m :=
  LinearMap.id + (coord m i).smulRight (ofList m p)

private theorem cancel_read {m : Nat} (i : Nat) (p v : Bits) (hv : v.length = m) :
    ofList m (cancel i p v) = cancelMap m i p (ofList m v) := by
  have rhs : cancelMap m i p (ofList m v) =
      ofList m v + v.getD i false • ofList m p := by
    simp only [cancelMap, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      coord_read m i v hv]
  rw [rhs]
  cases bit : v.getD i false
  · have unchanged : cancel i p v = v := by unfold cancel; rw [bit]; rfl
    rw [unchanged, ← Bool.zero_eq_false, zero_smul, add_zero]
  · simp only [cancel, bit, ite_true, hv, ofList_listXor_pair, ← Bool.one_eq_true, one_smul]

private theorem bool_double (b : Bool) : b + b = 0 := by cases b <;> rfl

private theorem double {m : Nat} (v : Word m) : v + v = 0 := by
  funext j
  exact bool_double (v j)

def linear (m : Nat) : Program → Word m →ₗ[Bool] Word m
  | [] => LinearMap.id
  | p :: ps => (linear m ps).comp (cancelMap m p.1 p.2)

private theorem linear_append (m : Nat) (xs ys : Program) :
    linear m (xs ++ ys) = (linear m ys).comp (linear m xs) := by
  induction xs with
  | nil => simp [linear]
  | cons p xs ih =>
    rw [List.cons_append, linear, ih, linear, LinearMap.comp_assoc]

private theorem fold_read {m : Nat} (ps : Program) (v : Bits) (width : v.length = m) :
    ofList m (ps.foldl (fun w p => cancel p.1 p.2 w) v) = linear m ps (ofList m v) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ ((cancel_length ..).trans width), cancel_read p.1 p.2 v width]
    rfl

theorem apply_read (m : Nat) (ps : Program) (v : Bits) :
    ofList m (applyProgram m ps v) = linear m ps (ofList m v) := by
  rw [applyProgram, fold_read ps _ (resize_length ..), resize_read]

theorem apply_length (m : Nat) (ps : Program) (v : Bits) : (applyProgram m ps v).length = m := by
  have preserved (s : Program) (w : Bits) :
      (s.foldl (fun a p => cancel p.1 p.2 a) w).length = w.length := by
    induction s generalizing w with
    | nil => rfl
    | cons p s ih => rw [List.foldl_cons, ih, cancel_length]
  rw [applyProgram, preserved, resize_length]

private theorem span_as_members (m : Nat) (rows : Options) :
    span m rows = Submodule.span Bool {v | ∃ x ∈ rows, ofList m x = v} := by
  apply congrArg (Submodule.span Bool)
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.getElem_mem j.isLt, rfl⟩
  · rintro ⟨x, used, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp used
    exact ⟨⟨i, hi⟩, rfl⟩

private theorem span_map_rows {m : Nat} (rows : Options) (f : Bits → Bits)
    (F : Word m →ₗ[Bool] Word m) (read : ∀ v ∈ rows, ofList m (f v) = F (ofList m v)) :
    span m (rows.map f) = (span m rows).map F := by
  rw [span_as_members, span_as_members, Submodule.map_span]
  apply congrArg (Submodule.span Bool)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨_, ⟨w, hw, rfl⟩, (read w hw).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, List.mem_map_of_mem hv, read v hv⟩

private theorem cancel_span {m : Nat} (i : Nat) (p : Bits) (rows : Options)
    (valid : ∀ v ∈ rows, v.length = m) (hp : ofList m p ∈ span m rows) (x : Word m) :
    cancelMap m i p x ∈ span m (rows.map (cancel i p)) ↔ x ∈ span m rows := by
  rw [span_map_rows rows _ _ (fun v hv => cancel_read i p v (valid v hv))]
  constructor
  · intro used
    obtain ⟨y, hy, eq⟩ := Submodule.mem_map.mp used
    have image : cancelMap m i p y ∈ span m rows :=
      (span m rows).add_mem hy ((span m rows).smul_mem _ hp)
    have restored : cancelMap m i p x + coord m i x • ofList m p = x := by
      change (x + coord m i x • ofList m p) + _ = _
      rw [add_assoc, double, add_zero]
    rw [← restored]
    exact (span m rows).add_mem (eq ▸ image) ((span m rows).smul_mem _ hp)
  · exact Submodule.mem_map_of_mem

private theorem scan_invariant {m : Nat} (todo : List Nat) (s : Scan)
    (validRows : ∀ v ∈ s.1, v.length = m)
    (zeros : ∀ v ∈ s.1, ∀ j : Fin m, j.val ∉ todo → ofList m v j = 0)
    {x : Word m} :
    let done := todo.foldl (scanStep m) s
    (linear m done.2 x = 0 ↔ linear m s.2 x ∈ span m s.1) := by
  induction todo generalizing s with
  | nil =>
    have bot : span m s.1 = ⊥ := by
      rw [span_as_members]
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change ofList m v ∈ (⊥ : Submodule Bool (Word m))
      rw [Submodule.mem_bot]
      funext j
      exact zeros v hv j (by simp)
    simp [bot]
  | cons i todo ih =>
    let z := linear m s.2 x
    cases found : s.1.find? (fun v => v.getD i false) with
    | none =>
      have step : scanStep m s i = s := by unfold scanStep; rw [found]
      have zero (v : Bits) (hv : v ∈ s.1) (j : Fin m) (outside : j.val ∉ todo) :
          ofList m v j = 0 := by
        by_cases atI : j.val = i
        · have missed := List.find?_eq_none.mp found v hv
          have bit : v.getD i false = false := Bool.eq_false_iff.mpr missed
          change v.getD j.val false = false
          rwa [atI]
        · exact zeros v hv j (by simp [outside, atI])
      simpa only [List.foldl_cons, step] using ih s validRows zero
    | some p =>
      let row := resize m p
      let next : Scan := (s.1.map (cancel i row), s.2 ++ [(i, row)])
      have step : scanStep m s i = next := by unfold scanStep; rw [found]
      have hp : p ∈ s.1 := List.mem_of_find?_eq_some found
      have one : p.getD i false = true := List.find?_some (p := fun v : Bits => v.getD i false) found
      have membership : ofList m row ∈ span m s.1 := by simpa [row] using own_span m hp
      have width : ∀ v ∈ next.1, v.length = m := by
        intro v hv
        obtain ⟨old, used, rfl⟩ := List.mem_map.mp hv
        exact (cancel_length ..).trans (validRows old used)
      have zero (v : Bits) (hv : v ∈ next.1) (j : Fin m) (outside : j.val ∉ todo) :
          ofList m v j = 0 := by
        obtain ⟨old, used, rfl⟩ := List.mem_map.mp hv
        rw [cancel_read i row old (validRows old used)]
        change ofList m old j + coord m i (ofList m old) * ofList m row j = 0
        rw [coord_read m i old (validRows old used)]
        by_cases atI : j.val = i
        · have value : ofList m row j = 1 := by
            change ofList m (resize m p) j = 1
            rw [resize_read]
            change p.getD j.val false = true
            rw [atI, one]
          rw [value, mul_one]
          change old.getD j.val false + old.getD i false = 0
          rw [atI, bool_double]
        · have absent : j.val ∉ i :: todo := by simp [outside, atI]
          have zeroRow : ofList m row j = 0 := by
            change ofList m (resize m p) j = 0
            rw [resize_read, zeros p hp j absent]
          rw [zeros old used j absent, zeroRow, mul_zero, add_zero]
      have nextRead : linear m next.2 x = cancelMap m i row z := by
        change linear m (s.2 ++ [(i, row)]) x = _
        rw [linear_append]
        rfl
      simpa only [List.foldl_cons, step] using
        (ih next width zero).trans (nextRead ▸ cancel_span i row s.1 validRows membership z)

theorem build_kernel (m : Nat) (cols : Options) (x : Word m) :
    linear m (build m cols) x = 0 ↔ x ∈ span m cols := by
  have spanResize : span m (cols.map (resize m)) = span m cols := by
    rw [span_map_rows cols (resize m) LinearMap.id (fun v _ => resize_read m v), Submodule.map_id]
  have proof := scan_invariant (m := m) (x := x) (List.range m) (cols.map (resize m), [])
    (fun v hv => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact resize_length ..)
    (fun _ _ j absent => (absent (List.mem_range.mpr j.isLt)).elim)
  exact proof.trans (spanResize ▸ Iff.rfl)

theorem same_remainder {m : Nat} (cols : Options) (x y : Word m) :
    linear m (build m cols) x = linear m (build m cols) y ↔ x + y ∈ span m cols := by
  rw [← build_kernel, map_add]
  constructor
  · intro equal
    rw [equal, double]
  · intro zero
    calc
      _ = (linear m (build m cols) x + linear m (build m cols) y) +
          linear m (build m cols) y := by rw [add_assoc, double, add_zero]
      _ = _ := by rw [zero, zero_add]

def projectBlock (m : Nat) (ps : Program) (rows : Options) : Options :=
  (rows.map (applyProgram m ps)).eraseDupsBy (fun x y => decide (x = y))

def projectBlocks (m : Nat) (ps : Program) (blocks : Blocks) : Blocks :=
  blocks.map (projectBlock m ps)

theorem project_span (m : Nat) (ps : Program) (blocks : Blocks) :
    span m (projectBlocks m ps blocks).flatten = (span m blocks.flatten).map (linear m ps) := by
  have membership (v : Bits) : v ∈ (projectBlocks m ps blocks).flatten ↔
      v ∈ blocks.flatten.map (applyProgram m ps) := by
    simp only [projectBlocks, List.mem_flatten, List.mem_map, projectBlock]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, used⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp used)
      exact ⟨x, ⟨b, hb, hx⟩, rfl⟩
    · rintro ⟨x, ⟨b, hb, hx⟩, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem hx)⟩
  have sameSpan : span m (projectBlocks m ps blocks).flatten =
      span m (blocks.flatten.map (applyProgram m ps)) := by
    exact le_antisymm (span_mono _ (fun v => (membership v).mp))
      (span_mono _ (fun v => (membership v).mpr))
  rw [sameSpan, span_map_rows _ _ _ (fun v _ => apply_read m ps v)]

theorem quotient_cut_balance {m : Nat} (cols : Options)
    (left right : Submodule Bool (Word m)) :
    let f := linear m (build m cols)
    let H := span m cols
    cutRank (left.map f) (right.map f) + cutRank left H + cutRank right H =
      cutRank left right + cutRank (left ⊔ right) H := by
  let f := linear m (build m cols)
  let H := span m cols
  have kf : LinearMap.ker f = H := by
    ext x
    exact LinearMap.mem_ker.trans (build_kernel m cols x)
  have l := finrank_map_add_finrank_inf_ker_bool f left
  have r := finrank_map_add_finrank_inf_ker_bool f right
  have s := finrank_map_add_finrank_inf_ker_bool f (left ⊔ right)
  rw [kf] at l r s
  rw [Submodule.map_sup] at s
  have before := finrank_sup_add_finrank_inf_bool left right
  have after := finrank_sup_add_finrank_inf_bool (left.map f) (right.map f)
  change cutRank (left.map f) (right.map f) + cutRank left H + cutRank right H =
    cutRank left right + cutRank (left ⊔ right) H
  simp only [cutRank, finrank_submoduleZModIso]
  omega

theorem projected_cut_balance (m : Nat) (cols : Options) (blocks : Blocks) (i : Nat) :
    let H := span m cols
    let left := span m (blocks.take i).flatten
    let right := span m (blocks.drop i).flatten
    let out := projectBlocks m (build m cols) blocks
    cutRank (span m (out.take i).flatten) (span m (out.drop i).flatten) +
      cutRank left H + cutRank right H = cutRank left right + cutRank (left ⊔ right) H := by
  dsimp only
  have take : (projectBlocks m (build m cols) blocks).take i =
      projectBlocks m (build m cols) (blocks.take i) := by simp only [projectBlocks, List.map_take]
  have drop : (projectBlocks m (build m cols) blocks).drop i =
      projectBlocks m (build m cols) (blocks.drop i) := by simp only [projectBlocks, List.map_drop]
  rw [take, drop, project_span, project_span]
  exact quotient_cut_balance cols _ _

theorem choices_project (m : Nat) (ps : Program) (blocks : Blocks) (u : Word m) :
    u ∈ choices m (projectBlocks m ps blocks) ↔
      ∃ v ∈ choices m blocks, linear m ps v = u := by
  induction blocks generalizing u with
  | nil =>
    change u = 0 ↔ ∃ v, v = 0 ∧ linear m ps v = u
    simp only [exists_eq_left, map_zero, eq_comm]
  | cons block blocks ih =>
    change (∃ a ∈ projectBlock m ps block, ∃ b ∈ choices m (projectBlocks m ps blocks),
      ofList m a + b = u) ↔ ∃ v ∈ choices m (block :: blocks), linear m ps v = u
    constructor
    · rintro ⟨a, ha, b, hb, total⟩
      rw [projectBlock, List.mem_eraseDupsBy_eq, List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := (ih b).mp hb
      refine ⟨ofList m x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
      simpa only [map_add, apply_read] using total
    · rintro ⟨v, ⟨x, hx, y, hy, rfl⟩, total⟩
      refine ⟨applyProgram m ps x, ?_, linear m ps y, (ih _).mpr ⟨y, hy, rfl⟩, ?_⟩
      · exact List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem hx)
      · simpa only [map_add, apply_read] using total

private theorem choices_perm {m : Nat} {xs ys : Blocks} (perm : xs.Perm ys) :
    choices m xs = choices m ys := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [choices, ih]
  | swap a b rest =>
    ext z
    change (∃ y ∈ b, ∃ w ∈ choices m (a :: rest), ofList m y + w = z) ↔
      (∃ x ∈ a, ∃ w ∈ choices m (b :: rest), ofList m x + w = z)
    constructor
    · rintro ⟨y, hy, _, ⟨x, hx, r, hr, rfl⟩, h⟩
      exact ⟨x, hx, _, ⟨y, hy, r, hr, rfl⟩, (add_left_comm ..).trans h⟩
    · rintro ⟨x, hx, _, ⟨y, hy, r, hr, rfl⟩, h⟩
      exact ⟨y, hy, _, ⟨x, hx, r, hr, rfl⟩, (add_left_comm ..).trans h⟩
  | trans _ _ lhs rhs => exact lhs.trans rhs

private theorem xor_read {m : Nat} (xs : Options) :
    ofList m (listXor m xs) = (xs.map (ofList m)).sum := by
  calc
    _ = ofList m (listXor m (List.ofFn fun j : Fin xs.length => xs[j])) :=
      congrArg (fun vs => ofList m (listXor m vs)) (@List.ofFn_getElem Bits xs).symm
    _ = _ := by
      rw [listXor_eq_ofFn_sum, ofList_ofFn, ← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map xs (ofList m))

abbrev Mixed := Bits × List DensePair.Pair × Blocks

def selected (m : Nat) (ps : List DensePair.Pair) : List DensePair.Pair :=
  ps.filter (DensePair.dense m)

def residual (m : Nat) (ps : List DensePair.Pair) (rows : Blocks) : Blocks :=
  DensePair.unpack (ps.filter (fun p => !DensePair.dense m p)) ++ rows

def loadProjection (q : Mixed) : Program :=
  build q.1.length (DensePair.columns q.1.length (selected q.1.length q.2.1))

def prepare (q : Mixed) : Instance :=
  let m := q.1.length
  let prog := loadProjection q
  let adjusted := listXor m (q.1 :: DensePair.shifts m (selected m q.2.1))
  (applyProgram m prog adjusted, projectBlocks m prog (residual m q.2.1 q.2.2))

theorem prepare_exact (q : Mixed) :
    ofList q.1.length q.1 ∈ choices q.1.length (DensePair.unpack q.2.1 ++ q.2.2) ↔
      ofList (prepare q).1.length (prepare q).1 ∈ choices (prepare q).1.length (prepare q).2 := by
  let m := q.1.length
  let fixed := selected m q.2.1
  let rem := residual m q.2.1 q.2.2
  let z := ofList m q.1
  let prog := loadProjection q
  let shift := ((DensePair.shifts m fixed).map (ofList m)).sum
  have all : ∀ p ∈ fixed, DensePair.dense m p = true := fun p hp => (List.mem_filter.mp hp).2
  have order : (DensePair.unpack fixed ++ rem).Perm (DensePair.unpack q.2.1 ++ q.2.2) := by
    have p := ((List.filter_append_perm (DensePair.dense m) q.2.1).flatMap_right
      (fun w => [w.1, w.2])).append_right q.2.2
    simpa only [DensePair.unpack, List.flatMap_append, List.append_assoc, fixed, selected, rem, residual] using p
  have width : (prepare q).1.length = m := apply_length ..
  rw [width, ← choices_perm order, DensePair.dense_with_residual all]
  change (∃ r ∈ choices m rem, (z + r) + shift ∈ span m (DensePair.columns m fixed)) ↔
    ofList m (applyProgram m prog (listXor m (q.1 :: DensePair.shifts m fixed))) ∈
      choices m (projectBlocks m prog rem)
  rw [apply_read, xor_read, List.map_cons, List.sum_cons, choices_project]
  have align (r : Word m) : (z + r) + shift = r + (z + shift) := by abel
  exact exists_congr (fun r => and_congr_right fun _ => by
    rw [align]
    exact (same_remainder (DensePair.columns m fixed) r (z + shift)).symm)

def solve (cap : Nat) (q : Mixed) : Option Bool :=
  let data := prepare q
  run cap data.1 data.2

theorem solve_exact {cap : Nat} {q : Mixed} {b : Bool} (ok : solve cap q = some b) :
    b = true ↔ ofList q.1.length q.1 ∈ choices q.1.length (DensePair.unpack q.2.1 ++ q.2.2) :=
  (run_exact ok).trans (prepare_exact q).symm

def automatic (q : Mixed) : Option Bool := adaptive (prepare q)

theorem automatic_exact {q : Mixed} {b : Bool} (ok : automatic q = some b) :
    b = true ↔ ofList q.1.length q.1 ∈ choices q.1.length (DensePair.unpack q.2.1 ++ q.2.2) :=
  (adaptive_exact ok).trans (prepare_exact q).symm

end BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient
