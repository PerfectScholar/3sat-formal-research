import SupportBlindNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! Recover the shared constant gadget by clause incidence, without a label convention. -/
namespace SupportBlindRecovery

open Cslib Cslib.Complexity Cslib.Logic.PL DistinctSupports DistinctSupportPins SupportBlindReduction
open Turing.MultiTapeTM

variable {U V : Type} [DecidableEq U] [DecidableEq V]

def touches (v : V) (c : Clause V) : Bool := c.any fun l => decide (l.1 = v)

theorem touches_iff (v : V) (c : Clause V) : touches v c = true ↔ v ∈ support c := by
  simp [touches, List.any_eq_true, support_mem]

/-- Count clauses containing the variable, irrespective of polarity or order. -/
def degree (f : CNF V) (v : V) : Nat := (f.filter (touches v)).length

def active (f : CNF V) (c : Clause V) : Bool := c.all fun l => decide (4 ≤ degree f l.1)

/-- Keep the clauses all of whose variables have degree at least four in the input. -/
def findPins (f : CNF V) : CNF V := f.filter (active f)

private theorem degree_append (f g : CNF V) (v : V) : degree (f ++ g) v = degree f v + degree g v := by
  simp [degree, List.filter_append]

private theorem touches_relabel (g : U → V) (inj : Function.Injective g) (v : U) (c : Clause U) :
    touches (g v) (c.relabel g) = touches v c := by
  simp [touches, Clause.relabel, List.any_map, Function.comp_def, inj.eq_iff]

theorem degree_relabel (g : U → V) (inj : Function.Injective g) (f : CNF U) (v : U) :
    degree (f.relabel g) (g v) = degree f v := by
  simp only [degree, CNF.relabel, List.filter_map, Function.comp_def, touches_relabel g inj,
    List.length_map]

theorem findPins_relabel (g : U → V) (inj : Function.Injective g) (f : CNF U) :
    findPins (f.relabel g) = (findPins f).relabel g := by
  have accepts (c : Clause U) : active (f.relabel g) (c.relabel g) = active f c := by
    simp [active, Clause.relabel, List.all_map, Function.comp_def, degree_relabel g inj]
  unfold findPins CNF.relabel
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun c _ => accepts c

theorem degree_perm {f g : CNF V} (perm : f.Perm g) (v : V) : degree f v = degree g v :=
  (perm.filter (touches v)).length_eq

theorem findPins_perm {f g : CNF V} (perm : f.Perm g) : (findPins f).Perm (findPins g) := by
  have same : active f = active g := by
    funext c
    simp [active, degree_perm perm]
  unfold findPins
  rw [← same]
  exact perm.filter (active f)

private theorem flatMap_one {A B : Type} (xs : List A) (unique : xs.Nodup)
    (atIndex : A) (present : atIndex ∈ xs) (g : A → List B)
    (empty : ∀ x ∈ xs, x ≠ atIndex → g x = []) : xs.flatMap g = g atIndex := by
  induction xs with
  | nil => simp at present
  | cons a tail ih =>
    obtain ⟨notTail, nodup⟩ := List.nodup_cons.mp unique
    by_cases same : a = atIndex
    · subst a
      have rest : tail.flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun x h =>
        empty x (List.mem_cons_of_mem _ h) (fun eq => notTail (eq ▸ h))
      simp [rest]
    · have inTail := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      rw [List.flatMap_cons, empty a (by simp) same, List.nil_append]
      exact ih nodup inTail fun x h => empty x (List.mem_cons_of_mem _ h)

private theorem main_touches (f : CNF V) (i k : Fin f.length) (j : Fin 3) :
    touches (copy i j) (buildMain f k) = true ↔ i = k := by
  fin_cases j <;> simp [touches_iff, buildMain, support_triple, copy]

private theorem wire_touches {m : Nat} (i k : Fin m) (j s : Fin 3) (l : Option (Literal V))
    (c : Clause (Labels m V)) (row : c ∈ linksAt k s l) :
    touches (copy i j) c = true ↔ i = k ∧ j = s := by
  cases l with
  | none =>
    obtain rfl := List.mem_singleton.mp row
    simp [touches_iff, support_triple, copy, pad]
  | some lit =>
    simp only [linksAt, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl | rfl <;> simp [touches_iff, support_triple, copy, source, pad]

private theorem main_incidence (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    (main f).filter (touches (copy i j)) = [buildMain f i] := by
  rw [main, List.map_eq_flatMap, List.filter_flatMap]
  have one := flatMap_one (List.finRange f.length) (List.nodup_finRange _) i (List.mem_finRange _)
    (fun k => [buildMain f k].filter (touches (copy i j))) (by
      intro k _ notSame
      simp [main_touches, Ne.symm notSame])
  simpa [main_touches] using one

private theorem wire_incidence (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    (wires f).filter (touches (copy i j)) = linksAt i j (slot f i j) := by
  let localRows (k : Fin f.length) (s : Fin 3) :=
    (linksAt k s (slot f k s)).filter (touches (copy i j))
  have emptyRows (k : Fin f.length) (s : Fin 3) (different : ¬ (i = k ∧ j = s)) :
      localRows k s = [] :=
    List.filter_eq_nil_iff.mpr fun c used h => different ((wire_touches i k j s _ c used).mp h)
  unfold wires
  simp only [List.filter_flatMap]
  change (List.finRange f.length).flatMap (fun k => (List.finRange 3).flatMap (localRows k)) = _
  rw [flatMap_one _ (List.nodup_finRange _) i (List.mem_finRange _) _ (by
    intro k _ ne
    exact List.flatMap_eq_nil_iff.mpr fun s _ => emptyRows k s (fun h => ne h.1.symm))]
  rw [flatMap_one _ (List.nodup_finRange _) j (List.mem_finRange _) _ (by
    intro s _ ne
    exact emptyRows i s (fun h => ne h.2.symm))]
  exact List.filter_eq_self.mpr fun c hc => (wire_touches i i j j _ c hc).mpr ⟨rfl, rfl⟩

private theorem pins_no_copies {m : Nat} (i : Fin m) (j : Fin 3) :
    (pins.relabel (pad (V := V))).filter (touches (copy i j)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc inC
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
  rw [touches_iff, support_relabel] at inC
  obtain ⟨p, _, same⟩ := Finset.mem_image.mp inC
  simp [pad, copy] at same

theorem copy_degree_exact (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    degree (encoded f) (copy i j) = 1 + (linksAt i j (slot f i j)).length := by
  simp [encoded, degree, main_incidence, wire_incidence, pins_no_copies, Nat.add_comm]

theorem copy_degree_le_three (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    degree (encoded f) (copy i j) ≤ 3 := by
  rw [copy_degree_exact]
  cases slot f i j <;> simp [linksAt]

omit [DecidableEq V] in
private theorem pad_injective {m : Nat} :
    Function.Injective (pad (V := V) (m := m)) := by
  intro a b h
  simpa [pad] using h

private theorem pin_degrees (c : Clause (Fin 8)) (hc : c ∈ pins) (l : Literal (Fin 8)) (hl : l ∈ c) :
    4 ≤ degree pins l.1 := by
  have checked : (pins.all fun d => active pins d) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked c hc) l hl)

private theorem keep_pins (f : CNF V) :
    (pins.relabel pad).filter (active (encoded f)) = pins.relabel pad := by
  apply List.filter_eq_self.mpr
  intro c hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
  refine List.all_eq_true.mpr fun l hl => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  have low := pin_degrees g hg k hk
  apply decide_eq_true
  change 4 ≤ degree (encoded f) (pad k.1)
  rw [encoded, degree_append, degree_relabel pad pad_injective]
  omega

private theorem reject_copy (f : CNF V) (c : Clause (Labels f.length V))
    (i : Fin f.length) (j : Fin 3) (present : touches (copy i j) c = true) :
    active (encoded f) c = false := by
  have low := copy_degree_le_three f i j
  obtain ⟨l, hl, label⟩ := support_mem.mp ((touches_iff _ _).mp present)
  apply Bool.eq_false_iff.mpr
  intro all
  have enough := of_decide_eq_true (List.all_eq_true.mp all l hl)
  rw [label] at enough
  omega

theorem findPins_encoded (f : CNF V) : findPins (encoded f) = pins.relabel pad := by
  have withoutMain : (main f).filter (active (encoded f)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [reject_copy f (buildMain f i) i 0 ((main_touches f i i 0).mpr rfl)]
  have withoutWires : (wires f).filter (active (encoded f)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨i, _, rows⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, row⟩ := List.mem_flatMap.mp rows
    simp [reject_copy f c i j ((wire_touches i i j j _ c row).mpr ⟨rfl, rfl⟩)]
  change ((main f ++ wires f) ++ pins.relabel pad).filter (active (encoded f)) = _
  simp [List.filter_append, withoutMain, withoutWires, keep_pins]

/-- Only the proof uses the renaming and the row permutation. The filter uses its input alone. -/
theorem findPins_renamed (f : CNF U) (g : Labels f.length U → V)
    (inj : Function.Injective g) (h : CNF V) (perm : h.Perm ((encoded f).relabel g)) :
    (findPins h).Perm ((pins.relabel pad).relabel g) := by
  simpa [findPins_relabel g inj, findPins_encoded] using findPins_perm perm

private def omitPins (names : List V) (c : Clause V) : Clause V :=
  c.filter fun l => decide (l.1 ∉ names)

private def sourceFrom (names : List V) (v : V) (c : Clause V) : Option V :=
  match omitPins names c with
  | [a, b] =>
    if v = a.1 ∧ a.2 = false ∧ b.2 = true then some b.1
    else if v = b.1 ∧ b.2 = false ∧ a.2 = true then some a.1
    else none
  | _ => none

private def uniqueName : List V → Option V
  | [v] => some v
  | _ => none

private def sourceName (names : List V) (f : CNF V) (v : V) : Option V :=
  uniqueName ((f.filter (touches v)).filterMap (sourceFrom names v))

private def restoreClause (names : List V) (f : CNF V) (c : Clause V) : Clause V :=
  c.filterMap fun l => (sourceName names f l.1).map fun v => (v, l.2)

private def recoverBody (names : List V) (f : CNF V) : CNF V :=
  (f.filter fun c => decide ((omitPins names c).length = 3)).map (restoreClause names f)

/-- Recover the source clauses on the image of the reduction, using no label convention. -/
def recover (f : CNF V) : CNF V := recoverBody (findPins f).vars f

theorem recover_width {f : CNF V} {width : Nat} (bounded : ∀ c ∈ f, c.length ≤ width) :
    ∀ c ∈ recover f, c.length ≤ width := by
  intro c hc
  obtain ⟨original,seen,rfl⟩ := List.mem_map.mp hc
  exact (List.length_filterMap_le _ _).trans (bounded original (List.mem_filter.mp seen).1)

private abbrev fixedRows {m : Nat} {V : Type} : CNF (Labels m V) :=
  pins.relabel pad

private abbrev fixedNames {m : Nat} {V : Type} : List (Labels m V) := (fixedRows (m := m) (V := V)).vars

omit [DecidableEq V] in
@[simp]
private theorem source_not_fixed {m : Nat} (v : V) :
    source (m := m) v ∉ (fixedNames : List (Labels m V)) := by
  simp [fixedNames, fixedRows, CNF.vars_relabel, List.mem_map, source, pad]

omit [DecidableEq V] in
@[simp]
private theorem copy_not_fixed {m : Nat} (i : Fin m) (j : Fin 3) :
    copy (V := V) i j ∉ (fixedNames : List (Labels m V)) := by
  simp [fixedNames, fixedRows, CNF.vars_relabel, List.mem_map, copy, pad]

omit [DecidableEq V] in
@[simp]
private theorem pad_three_fixed {m : Nat} :
    (pad 3 : Labels m V) ∈ fixedNames := by
  rw [show (fixedNames : List (Labels m V)) = pins.vars.map pad from CNF.vars_relabel _ _]
  exact List.mem_map.mpr ⟨3, by decide, rfl⟩

omit [DecidableEq V] in
@[simp]
private theorem pad_four_fixed {m : Nat} :
    (pad 4 : Labels m V) ∈ fixedNames := by
  rw [show (fixedNames : List (Labels m V)) = pins.vars.map pad from CNF.vars_relabel _ _]
  exact List.mem_map.mpr ⟨4, by decide, rfl⟩

private theorem omit_main (f : CNF V) (i : Fin f.length) :
    omitPins fixedNames (buildMain f i) = buildMain f i := by
  simp [buildMain, omitPins]

private theorem omit_pin_row {m : Nat} (c : Clause (Labels m V)) (hc : c ∈ fixedRows) :
    omitPins fixedNames c = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l hl kept
  have member : l.1 ∈ (fixedNames : List (Labels m V)) :=
    CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩
  simp only [decide_eq_true_eq, member, not_true_eq_false] at kept

private theorem omit_wire_width {m : Nat} (i : Fin m) (j : Fin 3)
    (l : Option (Literal V)) (c : Clause (Labels m V)) (hc : c ∈ linksAt i j l) :
    (omitPins fixedNames c).length ≤ 2 := by
  cases l with
  | none =>
    obtain rfl := List.mem_singleton.mp hc
    simp [omitPins]
  | some l =>
    simp only [linksAt, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [omitPins]

private theorem sourceName_copy (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    sourceName fixedNames (encoded f) (copy i j) = (slot f i j).map (source ∘ Prod.fst) := by
  have head : sourceFrom fixedNames (copy i j) (buildMain f i) = none := by
    rw [sourceFrom, omit_main]
    rfl
  have inc : (encoded f).filter (touches (copy i j)) = buildMain f i :: linksAt i j (slot f i j) := by
    simp [encoded, List.filter_append, main_incidence, wire_incidence, pins_no_copies]
  rw [sourceName, inc, List.filterMap_cons_none head]
  have distinct (v : V) : copy (V := V) i j ≠ source v := by simp [copy, source]
  cases slot f i j <;>
    simp [linksAt, sourceFrom, omitPins, uniqueName, distinct]

private theorem recover_rows (f : CNF V) :
    (encoded f).filter (fun c => decide ((omitPins fixedNames c).length = 3)) = main f := by
  have keep : (main f).filter (fun c => decide ((omitPins fixedNames c).length = 3)) = main f := by
    apply List.filter_eq_self.mpr
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    rw [omit_main]
    rfl
  have dropWires : (wires f).filter (fun c => decide ((omitPins fixedNames c).length = 3)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc accepted
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    have short := omit_wire_width i j (slot f i j) c hj
    have length := of_decide_eq_true accepted
    omega
  have dropPins : (fixedRows (m := f.length) (V := V)).filter
      (fun c => decide ((omitPins fixedNames c).length = 3)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp [omit_pin_row c hc]
  simp only [encoded, List.filter_append, keep, dropWires, List.append_nil, dropPins]

omit [DecidableEq V] in
private theorem restore_literal {m : Nat} (l : Option (Literal V)) :
    ((l.map (source (m := m) ∘ Prod.fst)).map (fun v => (v, (l.map Prod.snd).getD true))) =
      l.map (Prod.map (source (m := m)) id) := by
  cases l <;> rfl

private theorem recover_row (f : CNF V) (i : Fin f.length) (width : (f.get i).length ≤ 3) :
    (buildMain f i).filterMap (fun l => (sourceName fixedNames (encoded f) l.1).map fun v => (v, l.2)) =
      (f.get i).relabel source := by
  simp only [buildMain, List.filterMap_cons, List.filterMap_nil, sourceName_copy, restore_literal, slot]
  generalize f.get i = c at width ⊢
  cases c with
  | nil => rfl
  | cons a c =>
    cases c with
    | nil => rfl
    | cons b c =>
      cases c with
      | nil => rfl
      | cons d c =>
        cases c with
        | nil => rfl
        | cons e c => simp at width; omega

theorem recover_encoded (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) :
    recover (encoded f) = f.relabel source := by
  rw [recover, findPins_encoded, recoverBody, recover_rows]
  unfold main CNF.relabel restoreClause
  rw [List.map_map]
  have same (i : Fin f.length) :
      (buildMain f i).filterMap (fun l => (sourceName fixedNames (encoded f) l.1).map fun v => (v, l.2)) =
        (f.get i).relabel source :=
    recover_row f i (width _ (List.get_mem _ _))
  simp only [Function.comp_def]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_finRange]
  exact same ⟨i, by simpa using hi'⟩

private theorem omitPins_relabel (g : U → V) (inj : Function.Injective g)
    (names : List U) (c : Clause U) :
    omitPins (names.map g) (c.relabel g) = (omitPins names c).relabel g := by
  have member (u : U) : g u ∈ names.map g ↔ u ∈ names := by
    simp [List.mem_map, inj.eq_iff]
  simp only [omitPins, Clause.relabel, List.filter_map, Function.comp_def, Prod.map_fst, member]

private theorem sourceFrom_relabel (g : U → V) (inj : Function.Injective g)
    (names : List U) (v : U) (c : Clause U) :
    sourceFrom (names.map g) (g v) (c.relabel g) = (sourceFrom names v c).map g := by
  unfold sourceFrom
  rw [omitPins_relabel g inj]
  generalize omitPins names c = row
  rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · rfl
  · rfl
  · simp only [Clause.relabel, List.map_cons, List.map_nil, Prod.map_fst, Prod.map_snd, id_eq, inj.eq_iff]
    split_ifs <;> rfl
  · rfl

omit [DecidableEq U] [DecidableEq V] in
private theorem uniqueName_map (g : U → V) (names : List U) :
    uniqueName (names.map g) = (uniqueName names).map g := by
  rcases names with _ | ⟨v, _ | ⟨w, names⟩⟩ <;> rfl

private theorem sourceName_relabel (g : U → V) (inj : Function.Injective g)
    (names : List U) (f : CNF U) (v : U) :
    sourceName (names.map g) (f.relabel g) (g v) = (sourceName names f v).map g := by
  unfold sourceName CNF.relabel
  rw [List.filter_map, List.filterMap_map, ← uniqueName_map, List.map_filterMap]
  simp only [Function.comp_def, touches_relabel g inj, sourceFrom_relabel g inj]

private theorem restoreClause_relabel (g : U → V) (inj : Function.Injective g)
    (names : List U) (f : CNF U) (c : Clause U) :
    restoreClause (names.map g) (f.relabel g) (c.relabel g) =
      (restoreClause names f c).relabel g := by
  unfold restoreClause Clause.relabel
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext l
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, sourceName_relabel g inj]
  cases sourceName names f l.1 <;> rfl

theorem recover_relabel (g : U → V) (inj : Function.Injective g) (f : CNF U) :
    recover (f.relabel g) = (recover f).relabel g := by
  rw [recover, findPins_relabel g inj, CNF.vars_relabel, recover]
  let names := (findPins f).vars
  have selected : (fun c : Clause U => decide ((omitPins (names.map g) (c.relabel g)).length = 3)) =
      (fun c : Clause U => decide ((omitPins names c).length = 3)) := by
    funext c
    simp [omitPins_relabel g inj]
  change ((f.relabel g).filter fun c => decide ((omitPins (names.map g) c).length = 3)).map
      (restoreClause (names.map g) (f.relabel g)) =
    CNF.relabel g ((f.filter fun c => decide ((omitPins names c).length = 3)).map (restoreClause names f))
  unfold CNF.relabel
  simp only [List.filter_map, List.map_map, Function.comp_def, selected]
  apply List.map_inj_left.mpr
  intro c _
  exact restoreClause_relabel g inj names f c

private theorem omitPins_names_perm {a b : List V} (perm : a.Perm b) (c : Clause V) :
    omitPins a c = omitPins b c := by
  unfold omitPins
  exact List.filter_congr fun l _ => by simp [perm.mem_iff]

omit [DecidableEq V] in
private theorem uniqueName_perm {a b : List V} (perm : a.Perm b) :
    uniqueName a = uniqueName b := by
  rcases a with _ | ⟨v, _ | ⟨w, a⟩⟩
  · rw [perm.nil_eq]
  · rw [perm.singleton_eq]
  · have size := perm.length_eq
    rcases b with _ | ⟨x, _ | ⟨y, b⟩⟩
    · simp at size
    · simp at size
    · rfl

private theorem sourceName_perm {a b : List V} {f h : CNF V}
    (names : a.Perm b) (rows : f.Perm h) (v : V) : sourceName a f v = sourceName b h v := by
  unfold sourceName
  have same : sourceFrom a v = sourceFrom b v := by
    funext c
    simp [sourceFrom, omitPins_names_perm names]
  rw [← same]
  exact uniqueName_perm ((rows.filter (touches v)).filterMap (sourceFrom a v))

theorem recover_perm {f h : CNF V} (rows : f.Perm h) : (recover f).Perm (recover h) := by
  have names : (findPins f).vars.Perm (findPins h).vars := by
    simpa only [CNF.vars, List.flatten_eq_flatMap] using
      (((findPins_perm rows).flatMap_right id).map Prod.fst)
  change ((f.filter fun c => decide ((omitPins (findPins f).vars c).length = 3)).map
      (restoreClause (findPins f).vars f)).Perm
    ((h.filter fun c => decide ((omitPins (findPins h).vars c).length = 3)).map
      (restoreClause (findPins h).vars h))
  have selected : (fun c : Clause V => decide ((omitPins (findPins f).vars c).length = 3)) =
      (fun c : Clause V => decide ((omitPins (findPins h).vars c).length = 3)) := by
    funext c
    rw [omitPins_names_perm names]
  have restored : restoreClause (findPins f).vars f = restoreClause (findPins h).vars h := by
    funext c
    simp [restoreClause, sourceName_perm names rows]
  rw [← selected, ← restored]
  exact (rows.filter _).map _

theorem recover_renamed (f : CNF U) (width : ∀ c ∈ f, c.length ≤ 3)
    (g : Labels f.length U → V) (inj : Function.Injective g) (h : CNF V)
    (rows : h.Perm ((encoded f).relabel g)) :
    (recover h).Perm ((f.relabel source).relabel g) := by
  simpa [recover_relabel g inj, recover_encoded f width] using recover_perm rows

theorem recover_preserves_eval (f : CNF U) (width : ∀ c ∈ f, c.length ≤ 3)
    (g : Labels f.length U → V) (inj : Function.Injective g) (h : CNF V)
    (rows : h.Perm ((encoded f).relabel g)) (a : V → Bool) :
    (recover h).eval a = f.eval (a ∘ g ∘ source) := by
  have restored := recover_renamed f width g inj h rows
  have relabelEval : ((f.relabel source).relabel g).eval a = f.eval (a ∘ g ∘ source) := by
    simp [Function.comp_def]
  rw [← relabelEval, Bool.eq_iff_iff]
  constructor <;> intro sat <;> apply (CNF.eval_eq_true_iff _ _).mpr <;> intro c hc
  · exact (CNF.eval_eq_true_iff _ _).mp sat c (restored.mem_iff.mpr hc)
  · exact (CNF.eval_eq_true_iff _ _).mp sat c (restored.mem_iff.mp hc)

omit [DecidableEq V] in
private theorem sat_perm {f h : CNF V} (rows : f.Perm h) : f.Satisfiable ↔ h.Satisfiable := by
  constructor
  · rintro ⟨a, sat⟩
    refine ⟨a, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    exact (CNF.eval_eq_true_iff _ _).mp sat c (rows.mem_iff.mpr hc)
  · rintro ⟨a, sat⟩
    refine ⟨a, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    exact (CNF.eval_eq_true_iff _ _).mp sat c (rows.mem_iff.mp hc)

theorem recover_preserves_sat (f : CNF U) (width : ∀ c ∈ f, c.length ≤ 3)
    (g : Labels f.length U → V) (inj : Function.Injective g) (h : CNF V)
    (rows : h.Perm ((encoded f).relabel g)) : (recover h).Satisfiable ↔ h.Satisfiable := by
  have sourceInj : Function.Injective (source (m := f.length) (V := U)) :=
    fun _ _ eq => Sum.inl.inj eq
  calc
    (recover h).Satisfiable ↔ ((f.relabel source).relabel g).Satisfiable :=
      sat_perm (recover_renamed f width g inj h rows)
    _ ↔ (f.relabel source).Satisfiable := CNF.satisfiable_relabel inj _
    _ ↔ f.Satisfiable := CNF.satisfiable_relabel sourceInj _
    _ ↔ (encoded f).Satisfiable := (equisatisfiable f width).symm
    _ ↔ ((encoded f).relabel g).Satisfiable := (CNF.satisfiable_relabel inj _).symm
    _ ↔ h.Satisfiable := (sat_perm rows).symm

/-- The same syntactic inverse without its image hypothesis can change satisfiability. -/
theorem distinct_three_counterexample :
    ∃ f : CNF Nat, DistinctThree f ∧ ¬ f.Satisfiable ∧ (recover f).Satisfiable := by
  let f : CNF Nat := CNF.relabel Fin.val (excluded :: pins)
  refine ⟨f, (nativeShapeCheck_iff f).mp (by decide), ?_, ?_⟩
  · exact fun sat => contradictory_extension ((CNF.satisfiable_relabel Fin.val_injective _).mp sat)
  · exact ⟨fun _ => false, by decide⟩

open ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit

@[fun_prop]
private theorem touches_poly :
    ComputableInPolyTime (fun x : Nat × Clause Nat => touches x.1 x.2)
      (encPair encNat encCl) encBool := by
  unfold touches
  fun_prop

@[fun_prop]
private theorem degree_poly :
    ComputableInPolyTime (fun x : CNF Nat × Nat => degree x.1 x.2)
      (encPair encCNF encNat) encUnary := by
  unfold degree
  fun_prop

@[fun_prop]
private theorem active_poly :
    ComputableInPolyTime (fun x : CNF Nat × Clause Nat => active x.1 x.2)
      (encPair encCNF encCl) encBool := by
  unfold active
  fun_prop

@[fun_prop]
theorem findPins_poly :
    ComputableInPolyTime (findPins (V := Nat)) encCNF encCNF :=
  filterWithInput id' active_poly

private theorem filterMap_poly {A B C : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {encC : C ↪ List Bool} {items : A → List B} {f : A → B → Option C}
    (hItems : ComputableInPolyTime items encA (encList encB))
    (hF : ComputableInPolyTime (fun p : A × B => f p.1 p.2) (encPair encA encB) (encOption encC)) :
    ComputableInPolyTime (fun a => (items a).filterMap (f a)) encA (encList encC) := by
  have singleton : ComputableInPolyTime Option.toList (encOption encC) (encList encC) := by
    have program := optionElimWithInput (body := fun (_ : Option C) c => [c])
      (id' (encIn := encOption encC)) (const [])
      (cons' (snd (encOption encC) encC) (const []))
    exact program.of_enc_eq (fun a => by cases a <;> rfl)
  have code := flatMapWithInput (f := fun a b => (f a b).toList) hItems (singleton.comp hF)
  have same (a : A) (l : List B) :
      l.filterMap (f a) = l.flatMap (fun b => (f a b).toList) := by
    induction l with
    | nil => rfl
    | cons b l ih => cases h : f a b <;> simp [h, ih]
  exact code.of_enc_eq (fun a => congrArg (encList encC) (same a (items a)))

@[fun_prop]
private theorem omitPins_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => omitPins p.1 p.2)
      (encPair encNames encCl) encCl := by
  unfold omitPins
  fun_prop

@[fun_prop]
private theorem sourceFrom_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Clause Nat => sourceFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encNat) encCl) (encOption encNat) := by
  let scan (p : (List Nat × Nat) × Clause Nat) : Option Nat :=
    let rows := omitPins p.1.1 p.2
    let a := rows.headD (0, false)
    let b := rows.tail.headD (0, false)
    if rows.length = 2 then
      if p.1.2 = a.1 ∧ a.2 = false ∧ b.2 = true then some b.1
      else if p.1.2 = b.1 ∧ b.2 = false ∧ a.2 = true then some a.1
      else none
    else none
  have eq (p : (List Nat × Nat) × Clause Nat) : sourceFrom p.1.1 p.1.2 p.2 = scan p := by
    unfold sourceFrom scan
    rcases omitPins p.1.1 p.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> simp
  have time : ComputableInPolyTime scan (encPair (encPair encNames encNat) encCl) (encOption encNat) := by
    unfold scan
    fun_prop
  exact time.of_enc_eq (fun p => congrArg (encOption encNat) (eq p))

@[fun_prop]
private theorem uniqueName_poly :
    ComputableInPolyTime (uniqueName (V := Nat)) encNames (encOption encNat) := by
  have eq : uniqueName = fun l : List Nat => if l.length = 1 then some (l.headD 0) else none := by
    funext l
    rcases l with _ | ⟨x, _ | ⟨y, tail⟩⟩ <;> simp [uniqueName]
  rw [eq]
  fun_prop

private theorem sourceName_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat => sourceName p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encCNF) encNat) (encOption encNat) := by
  let encIn := encPair (encPair encNames encCNF) encNat
  have selected : ComputableInPolyTime
      (fun p : (List Nat × CNF Nat) × Nat => p.1.2.filter (touches p.2)) encIn encCNF := by
    fun_prop
  have body : ComputableInPolyTime
      (fun p : ((List Nat × CNF Nat) × Nat) × Clause Nat => sourceFrom p.1.1.1 p.1.2 p.2)
      (encPair encIn encCl) (encOption encNat) := by
    have input := fst encIn encCl
    exact sourceFrom_poly.comp ((input.fst'.fst'.prod input.snd').prod (snd encIn encCl))
  exact uniqueName_poly.comp (filterMap_poly (f := fun p c => sourceFrom p.1.1 p.2 c) selected body)

set_option maxHeartbeats 1200000 in
private theorem restoreClause_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Clause Nat => restoreClause p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encCNF) encCl) encCl := by
  let encParam := encPair encNames encCNF
  let encIn := encPair encParam encCl
  let encArg := encPair encIn encLit
  have value : ComputableInPolyTime
      (fun p : ((List Nat × CNF Nat) × Clause Nat) × Literal Nat =>
        sourceName p.1.1.1 p.1.1.2 p.2.1)
      encArg (encOption encNat) :=
    sourceName_poly.comp ((fst encIn encLit).fst'.prod (snd encIn encLit).fst')
  have output := (snd encArg encNat).prod (fst encArg encNat).snd'.snd'
  have body := optionMapWithInput (encC := encLit) (f := fun p v => (v, p.2.2)) value output
  exact filterMap_poly (f := fun p l =>
    (sourceName p.1.1 p.1.2 l.1).map (fun v => (v, l.2))) (snd encParam encCl) body

set_option maxHeartbeats 1200000 in
private theorem recoverBody_poly :
    ComputableInPolyTime (fun p : List Nat × CNF Nat => recoverBody p.1 p.2)
      (encPair encNames encCNF) encCNF := by
  let encIn := encPair encNames encCNF
  have shorten : ComputableInPolyTime
      (fun p : (List Nat × CNF Nat) × Clause Nat => omitPins p.1.1 p.2)
      (encPair encIn encCl) encCl :=
    omitPins_poly.comp ((fst encIn encCl).fst'.prod (snd encIn encCl))
  have test : ComputableInPolyTime
      (fun p : (List Nat × CNF Nat) × Clause Nat => decide ((omitPins p.1.1 p.2).length = 3))
      (encPair encIn encCl) encBool :=
    decide_eq' ((length_list encLit).comp shorten) (const 3)
  have selected : ComputableInPolyTime
      (fun p : List Nat × CNF Nat => p.2.filter fun c => decide ((omitPins p.1 c).length = 3))
      encIn encCNF :=
    filterWithInput (test := fun (p : List Nat × CNF Nat) (c : Clause Nat) =>
      decide ((omitPins p.1 c).length = 3)) (snd encNames encCNF) test
  exact mapWithInput (f := fun (p : List Nat × CNF Nat) (c : Clause Nat) =>
    restoreClause p.1 p.2 c) selected restoreClause_poly

set_option maxHeartbeats 1200000 in
theorem recover_poly : ComputableInPolyTime (recover (V := Nat)) encCNF encCNF := by
  have names : ComputableInPolyTime (fun f : CNF Nat => (findPins f).vars) encCNF encNames :=
    (CNF.computableInPolyTime_vars encNat).comp findPins_poly
  exact recoverBody_poly.comp (names.prod id')

namespace Scope

/-- A two-name row left after stripping the pins proposes an unoriented partner. -/
def partner (names : List V) (v : V) (r : Clause V) : Option V :=
  let rest := omitPins names r
  let a := (rest.headD (v, false)).1
  let b := (rest.tail.headD (v, false)).1
  if rest.length = 2 then
    if v = a then some b else if v = b then some a else none
  else none

def agreed (xs : List V) : Option V :=
  match xs with
  | [] => none
  | a :: rest => if rest.all (fun v => decide (v = a)) then some a else none

theorem agreed_some {xs : List V} {v : V} :
    agreed xs = some v ↔ v ∈ xs ∧ ∀ w ∈ xs, w = v := by
  cases xs with
  | nil => simp [agreed]
  | cons a rest =>
    simp only [agreed]
    by_cases checked : rest.all (fun v => decide (v = a)) = true
    · rw [ite_eq_left checked]
      simp only [Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl, fun w h => h.elim id
          (fun hw => of_decide_eq_true (List.all_eq_true.mp checked w hw))⟩
      · exact fun ⟨_, h⟩ => h a (Or.inl rfl)
    · rw [ite_eq_right checked]
      constructor
      · simp
      · rintro ⟨_, h⟩
        have same := h a List.mem_cons_self
        subst v
        exact (checked (List.all_eq_true.mpr fun _ hw =>
          decide_eq_true (h _ (List.mem_cons_of_mem _ hw)))).elim

def name (names : List V) (f : CNF V) (v : V) : Option V :=
  agreed ((f.filter (touches v)).filterMap (partner names v))

def project (names : List V) (f : CNF V) (r : Clause V) : List V :=
  r.filterMap fun l => name names f l.1

def selected (names : List V) (f : CNF V) : CNF V :=
  f.filter fun r => decide ((omitPins names r).length = 3)

def scopes (f : CNF V) : List (List V) :=
  let names := (findPins f).vars
  (selected names f).map (project names f)

private theorem name_copy (f : CNF V) (i : Fin f.length) (j : Fin 3) :
    name fixedNames (encoded f) (copy i j) = (slot f i j).map (source ∘ Prod.fst) := by
  have head : partner fixedNames (copy i j) (buildMain f i) = none := by
    rw [partner, omit_main]
    rfl
  have inc : (encoded f).filter (touches (copy i j)) = buildMain f i :: linksAt i j (slot f i j) := by
    simp [encoded, List.filter_append, main_incidence, wire_incidence, pins_no_copies]
  rw [name, inc, List.filterMap_cons_none head]
  cases slot f i j <;> simp [linksAt, partner, omitPins, agreed]

private theorem scope_row (f : CNF V) (i : Fin f.length) (width : (f.get i).length ≤ 3) :
    project fixedNames (encoded f) (buildMain f i) = (f.get i).map (source ∘ Prod.fst) := by
  simp only [project, buildMain, List.filterMap_cons, List.filterMap_nil, name_copy, slot]
  generalize f.get i = c at width ⊢
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩
  all_goals first | rfl | (simp at width; omega)

theorem scopes_encoded (f : CNF V) (width : ∀ r ∈ f, r.length ≤ 3) :
    scopes (encoded f) = f.map (List.map (source ∘ Prod.fst)) := by
  rw [scopes, findPins_encoded, selected, recover_rows]
  unfold main
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
  exact scope_row f ⟨i, by simpa using hi'⟩ (width _ (List.get_mem _ _))

private theorem agreed_relabel (fn : U → V) (inj : Function.Injective fn) (xs : List U) :
    agreed (xs.map fn) = (agreed xs).map fn := by
  cases xs <;> simp [agreed, List.all_map, Function.comp_def, inj.eq_iff]

private theorem partner_relabel (fn : U → V) (inj : Function.Injective fn)
    (names : List U) (v : U) (r : Clause U) :
    partner (names.map fn) (fn v) (r.relabel fn) = (partner names v r).map fn := by
  unfold partner
  rw [omitPins_relabel fn inj]
  generalize omitPins names r = rest
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · rfl
  · rfl
  · change (if fn v = fn a.1 then some (fn b.1) else if fn v = fn b.1 then some (fn a.1) else none) =
      (if v = a.1 then some b.1 else if v = b.1 then some a.1 else none).map fn
    simp only [inj.eq_iff]
    split_ifs <;> rfl
  · rfl

private theorem name_relabel (fn : U → V) (inj : Function.Injective fn)
    (names : List U) (f : CNF U) (v : U) :
    name (names.map fn) (f.relabel fn) (fn v) = (name names f v).map fn := by
  unfold name CNF.relabel
  rw [List.filter_map, List.filterMap_map, ← agreed_relabel fn inj, List.map_filterMap]
  simp only [Function.comp_def, touches_relabel fn inj, partner_relabel fn inj]

theorem scopes_relabel (fn : U → V) (inj : Function.Injective fn) (f : CNF U) :
    scopes (f.relabel fn) = (scopes f).map (List.map fn) := by
  simp only [scopes]
  rw [findPins_relabel fn inj, CNF.vars_relabel]
  unfold selected
  change (((f.map (Clause.relabel fn)).filter _).map _) = _
  simp only [List.filter_map, List.map_map, Function.comp_def, omitPins_relabel fn inj]
  simp only [Clause.relabel, List.length_map]
  apply List.map_congr_left
  intro r _
  simp only [project, List.filterMap_map, List.map_filterMap, Function.comp_def,
    Prod.map_fst, name_relabel fn inj]

private theorem agreed_perm {a b : List V} (p : a.Perm b) : agreed a = agreed b := by
  apply Option.ext
  intro v
  simp only [agreed_some, p.mem_iff]

theorem scopes_perm {f g : CNF V} (p : f.Perm g) : (scopes f).Perm (scopes g) := by
  have names : (findPins f).vars.Perm (findPins g).vars := by
    simpa only [CNF.vars, List.flatten_eq_flatMap] using
      (((findPins_perm p).flatMap_right id).map Prod.fst)
  have keep (r : Clause V) : omitPins (findPins f).vars r = omitPins (findPins g).vars r :=
    omitPins_names_perm names r
  have same (v : V) : name (findPins f).vars f v = name (findPins g).vars g v := by
    unfold name
    have fn : partner (findPins f).vars v = partner (findPins g).vars v := by
      funext r
      simp [partner, keep r]
    rw [fn]
    exact agreed_perm ((p.filter (touches v)).filterMap _)
  simp only [scopes, selected]
  have test : (fun r : Clause V => decide ((omitPins (findPins f).vars r).length = 3)) =
      fun r => decide ((omitPins (findPins g).vars r).length = 3) := by
    funext r
    rw [keep r]
  have view : project (findPins f).vars f = project (findPins g).vars g := by
    funext r
    simp only [project, same]
  rw [test, view]
  exact (p.filter _).map _

theorem scopes_map (fn : Literal V → Literal V) (preserve : ∀ l, (fn l).1 = l.1) (f : CNF V) :
    scopes (f.map (List.map fn)) = scopes f := by
  have touch (v : V) (r : Clause V) : touches v (r.map fn) = touches v r := by
    simp only [touches, List.any_map, Function.comp_def, preserve]
  have deg (v : V) : degree (f.map (List.map fn)) v = degree f v := by
    simp only [degree, List.filter_map, Function.comp_def, touch, List.length_map]
  have activeMap (r : Clause V) : active (f.map (List.map fn)) (r.map fn) = active f r := by
    simp only [active, List.all_map, Function.comp_def, preserve, deg]
  have pins : (findPins (f.map (List.map fn))).vars = (findPins f).vars := by
    unfold findPins CNF.vars
    simp only [List.filter_map, Function.comp_def, activeMap, List.map_flatten, List.map_map, preserve]
  have stripped (names : List V) (r : Clause V) :
      omitPins names (r.map fn) = (omitPins names r).map fn := by
    simp only [omitPins, List.filter_map, Function.comp_def, preserve]
  have part (names : List V) (v : V) (r : Clause V) :
      partner names v (r.map fn) = partner names v r := by
    unfold partner
    rw [stripped]
    generalize omitPins names r = rest
    rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · rfl
    · rfl
    · simp only [List.map_cons, List.map_nil, List.headD_cons, List.tail_cons, preserve]
      rfl
    · rfl
  have nameMap (names : List V) (v : V) : name names (f.map (List.map fn)) v = name names f v := by
    simp only [name, List.filter_map, List.filterMap_map, Function.comp_def, touch, part]
  simp only [scopes, pins, selected, List.filter_map, List.map_map, Function.comp_def,
    stripped, List.length_map, project, List.filterMap_map, preserve, nameMap]
  rfl

private theorem partner_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Clause Nat => partner p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encNat) encCl) (encOption encNat) := by
  unfold partner
  fun_prop

private theorem agreed_poly : ComputableInPolyTime (agreed (V := Nat)) encNames (encOption encNat) := by
  let run (xs : List Nat) := if xs.isEmpty then none
    else if xs.all (fun v => decide (v = xs.headD 0)) then some (xs.headD 0) else none
  have runPoly : ComputableInPolyTime run encNames (encOption encNat) := by
    unfold run
    fun_prop
  apply runPoly.of_enc_eq
  intro xs
  cases xs <;> simp [run, agreed]

private theorem name_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat => name p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encCNF) encNat) (encOption encNat) := by
  let encIn := encPair (encPair encNames encCNF) encNat
  have incident : ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat =>
      p.1.2.filter (touches p.2)) encIn encCNF := by fun_prop
  let input := fst encIn encCl
  have body : ComputableInPolyTime (fun p : ((List Nat × CNF Nat) × Nat) × Clause Nat =>
      partner p.1.1.1 p.1.2 p.2) (encPair encIn encCl) (encOption encNat) :=
    partner_poly.comp ((input.fst'.fst'.prod input.snd').prod (snd encIn encCl))
  exact agreed_poly.comp (filterMap_poly
    (f := fun (p : (List Nat × CNF Nat) × Nat) r => partner p.1.1 p.2 r) incident body)

set_option maxHeartbeats 1200000 in
private theorem project_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Clause Nat => project p.1.1 p.1.2 p.2)
      (encPair (encPair encNames encCNF) encCl) encNames := by
  let encParam := encPair encNames encCNF
  let encIn := encPair encParam encCl
  have value : ComputableInPolyTime (fun p : ((List Nat × CNF Nat) × Clause Nat) × Literal Nat =>
      name p.1.1.1 p.1.1.2 p.2.1) (encPair encIn encLit) (encOption encNat) :=
    name_poly.comp ((fst encIn encLit).fst'.prod (snd encIn encLit).fst')
  exact filterMap_poly
    (f := fun (p : (List Nat × CNF Nat) × Clause Nat) l => name p.1.1 p.1.2 l.1)
    (snd encParam encCl) value

set_option maxHeartbeats 1200000 in
theorem scopes_poly : ComputableInPolyTime (scopes (V := Nat)) encCNF (encList encNames) := by
  let encIn := encPair encNames encCNF
  let p := fst encIn encCl
  let row := snd encIn encCl
  have shorten := omitPins_poly.comp (p.fst'.prod row)
  have test : ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Clause Nat =>
      decide ((omitPins p.1.1 p.2).length = 3)) (encPair encIn encCl) encBool :=
    decide_eq' ((length_list encLit).comp shorten) (const 3)
  have chosen : ComputableInPolyTime (fun p : List Nat × CNF Nat => selected p.1 p.2) encIn encCNF :=
    filterWithInput (snd encNames encCNF) test
  have names := (CNF.computableInPolyTime_vars encNat).comp findPins_poly
  exact (mapWithInput (f := fun (p : List Nat × CNF Nat) r => project p.1 p.2 r) chosen project_poly).comp
    (names.prod id')

end Scope

end SupportBlindRecovery

#print axioms SupportBlindRecovery.copy_degree_exact
#print axioms SupportBlindRecovery.findPins_encoded
#print axioms SupportBlindRecovery.findPins_renamed
#print axioms SupportBlindRecovery.findPins_poly
#print axioms SupportBlindRecovery.recover_encoded
#print axioms SupportBlindRecovery.recover_renamed
#print axioms SupportBlindRecovery.recover_preserves_eval
#print axioms SupportBlindRecovery.recover_preserves_sat
#print axioms SupportBlindRecovery.distinct_three_counterexample
#print axioms SupportBlindRecovery.recover_poly
#print axioms SupportBlindRecovery.Scope.scopes_encoded
#print axioms SupportBlindRecovery.Scope.scopes_map
#print axioms SupportBlindRecovery.Scope.scopes_poly
