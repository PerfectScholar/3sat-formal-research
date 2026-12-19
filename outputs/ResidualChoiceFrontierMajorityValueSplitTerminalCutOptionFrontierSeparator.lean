import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponents
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator

open Merge (Edges)
open IncidentEquality (Projection)
open IncidentEquality.Batch (lookup renameQuery)

set_option maxHeartbeats 1400000

def boundaryNames (q : Query) (candidates : List Nat) : List Nat :=
  (candidates.filter fun x => !Ports.isPort q.2 x).dedup

theorem boundaryNames_exact {q : Query} {candidates : List Nat} {x : Nat} :
    x ∈ boundaryNames q candidates ↔ x ∈ candidates ∧ x ≠ q.2.1 ∧ x ≠ q.2.2 := by
  simp only [boundaryNames,List.mem_dedup,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => (not_congr (Ports.isPort_exact ..)).trans not_or)

def port (pins : Ports.Ends) (b : Bool) : Nat := if b then pins.1 else pins.2

def labels (pins : Ports.Ends) (ks : List Nat) (word : List Bool) : Edges :=
  (ks.zip word).map fun (v,flag) => (v,port pins flag)

def conditioned (q : Query) (ks : List Nat) (word : List Bool) : Query :=
  renameQuery q (labels q.2 ks word)

private theorem lookup_absent {es : Edges} {x : Nat} (absent : ∀ e ∈ es, e.1 ≠ x) : lookup es x = x := by
  unfold lookup
  cases h : es.find? (fun p => p.1 == x) with
  | none => rfl
  | some e =>
    have finds := List.find?_some (p := fun (p : Link) => p.1 == x) h
    exact (absent e (List.mem_of_find?_eq_some h) (beq_iff_eq.mp finds)).elim

private theorem lookup_model {a : Nat → Bool} {es : Edges}
    (constant : ∀ e ∈ es, a e.1 = a e.2) (x : Nat) : a (lookup es x) = a x := by
  unfold lookup
  cases h : es.find? (fun p => p.1 == x) with
  | none => rfl
  | some e =>
    have finds := List.find?_some (p := fun (p : Link) => p.1 == x) h
    have eq := beq_iff_eq.mp finds
    have same := constant e (List.mem_of_find?_eq_some h)
    change a e.2 = a x
    exact same.symm.trans (congrArg a eq)

private theorem labels_keys {pins : Ports.Ends} {ks : List Nat} {word : List Bool} {e : Link}
    (used : e ∈ labels pins ks word) : e.1 ∈ ks := by
  obtain ⟨⟨x,b⟩,found,rfl⟩ := List.mem_map.mp used
  exact (List.of_mem_zip found).1

private theorem zip_model (a : Nat → Bool) {ks : List Nat} {x : Nat} {b : Bool}
    (used : (x,b) ∈ ks.zip (ks.map a)) : a x = b := by
  induction ks with
  | nil => exact (List.not_mem_nil used).elim
  | cons u tail ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at used
    rcases used with first | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      rfl
    · exact ih later

private theorem port_model {q : Query} {a : Nat → Bool}
    (hi : a q.2.1 = true) (lo : a q.2.2 = false) (b : Bool) : a (port q.2 b) = b := by
  cases b <;> simp [port,hi,lo]

theorem conditioned_pins {q : Query} {ks : List Nat} (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks)
    (word : List Bool) :
    (conditioned q ks word).2 = q.2 := by
  unfold conditioned renameQuery
  apply Prod.ext
  · exact lookup_absent (fun e used eq => hi (eq ▸ labels_keys used))
  · exact lookup_absent (fun e used eq => lo (eq ▸ labels_keys used))

theorem conditioned_sound {q : Query} {ks : List Nat} {word : List Bool}
    (has : Pinned (conditioned q ks word)) : Pinned q := by
  let ρ := lookup (labels q.2 ks word)
  have view : Projection q (conditioned q ks word) ρ := ⟨rfl,rfl⟩
  obtain ⟨a,source,yes,no⟩ := has
  exact ⟨a ∘ ρ,(view.source_exact a).mp source,yes,no⟩

private theorem conditioned_from_values {q : Query} {ks : List Nat} {word : List Bool} {a : Nat → Bool}
    (model : SignedSharing.Source q.1 a) (yes : a q.2.1 = true) (no : a q.2.2 = false)
    (agrees : ∀ x b, (x,b) ∈ ks.zip word → a x = b) :
    Pinned (conditioned q ks word) := by
  let es := labels q.2 ks word
  have respected : ∀ e ∈ es, a e.1 = a e.2 := by
    intro e used
    obtain ⟨⟨x,b⟩,found,rfl⟩ := List.mem_map.mp used
    exact (agrees x b found).trans (port_model yes no b).symm
  have preserve := lookup_model respected
  have same : a ∘ lookup es = a := funext preserve
  have view : Projection q (conditioned q ks word) (lookup es) := ⟨rfl,rfl⟩
  refine ⟨a,(view.source_exact a).mpr (same.symm ▸ model),?_,?_⟩
  · exact (preserve q.2.1).trans yes
  · exact (preserve q.2.2).trans no

theorem conditioned_model {q : Query} {ks : List Nat} {a : Nat → Bool}
    (model : SignedSharing.Source q.1 a) (yes : a q.2.1 = true) (no : a q.2.2 = false) :
    Pinned (conditioned q ks (ks.map a)) :=
  conditioned_from_values model yes no (fun _ _ seen => zip_model a seen)

private theorem lookup_label_of_zip {pins : Ports.Ends} {ks : List Nat} {word : List Bool}
    (distinct : ks.Nodup) {x : Nat} {b : Bool} (used : (x,b) ∈ ks.zip word) :
    lookup (labels pins ks word) x = port pins b := by
  induction ks generalizing word with
  | nil => exact (List.not_mem_nil used).elim
  | cons h rest ih =>
    cases word with
    | nil => simp at used
    | cons tag tags =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
      simp only [List.zip_cons_cons,List.mem_cons] at used
      rcases used with first | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
        simp [labels,lookup]
      · have apart : h ≠ x := fun eq => fresh (eq.symm ▸ (List.of_mem_zip later).1)
        have same : lookup (labels pins (h::rest) (tag::tags)) x = lookup (labels pins rest tags) x := by
          simp [labels,lookup,apart]
        exact same.trans (ih nd later)

theorem lookup_label_outside {pins : Ports.Ends} {ks : List Nat} {word : List Bool} {x : Nat}
    (outside : x ∉ ks) : lookup (labels pins ks word) x = x :=
  lookup_absent (fun _ used eq => outside (eq ▸ labels_keys used))

theorem lookup_label_inside {pins : Ports.Ends} {ks : List Nat} {word : List Bool} {x : Nat}
    (distinct : ks.Nodup) (full : word.length = ks.length) (inside : x ∈ ks) :
    lookup (labels pins ks word) x = pins.1 ∨ lookup (labels pins ks word) x = pins.2 := by
  have paired : ∃ b, (x,b) ∈ ks.zip word := by
    induction ks generalizing word with
    | nil => simp at inside
    | cons k tail ih =>
      cases word with
      | nil => simp at full
      | cons b rest =>
        rcases List.mem_cons.mp inside with rfl | later
        · exact ⟨b,List.mem_cons_self⟩
        · obtain ⟨value,seen⟩ := ih (List.nodup_cons.mp distinct).2 (by simpa using full) later
          exact ⟨value,List.mem_cons_of_mem _ seen⟩
  obtain ⟨b,used⟩ := paired
  rw [lookup_label_of_zip distinct used]
  cases b <;> simp [port]

theorem lookup_model_word (pins : Ports.Ends) {ks : List Nat} (distinct : ks.Nodup)
    (a : Nat → Bool) (x : Nat) :
    lookup (labels pins ks (ks.map a)) x = if x ∈ ks then port pins (a x) else x := by
  by_cases inside : x ∈ ks
  · have paired : (x,a x) ∈ ks.zip (ks.map a) := by
      induction ks with
      | nil => exact (List.not_mem_nil inside).elim
      | cons k rest ih =>
        rcases List.mem_cons.mp inside with rfl | used
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (List.nodup_cons.mp distinct).2 used)
    rw [lookup_label_of_zip distinct paired,if_pos inside]
  · rw [lookup_label_outside inside,if_neg inside]

theorem conditioned_spec {q : Query} {ks : List Nat} {word : List Bool} (distinct : ks.Nodup)
    (hi : q.2.1 ∉ ks) (lo : q.2.2 ∉ ks) :
    Pinned (conditioned q ks word) ↔
      ∃ a, SignedSharing.Source q.1 a ∧ a q.2.1 = true ∧ a q.2.2 = false ∧
        ∀ x b, (x,b) ∈ ks.zip word → a x = b := by
  constructor
  · rintro ⟨a,model,yes,no⟩
    let ρ := lookup (labels q.2 ks word)
    have view : Projection q (conditioned q ks word) ρ := ⟨rfl,rfl⟩
    refine ⟨a ∘ ρ,(view.source_exact a).mp model,yes,no,?_⟩
    have newPins := conditioned_pins hi lo word
    rw [newPins] at yes no
    intro x b seen
    change a (lookup (labels q.2 ks word) x) = b
    rw [lookup_label_of_zip distinct seen]
    exact port_model yes no b
  · rintro ⟨a,model,yes,no,agrees⟩
    exact conditioned_from_values model yes no agrees

def casesAt (width : Nat) (ks : List Nat) : List (List Bool) :=
  (wordTable width).getD ks.length []

theorem casesAt_exact {k : Nat} {ks : List Nat} (small : ks.length ≤ k) :
    casesAt k ks = words ks.length := by
  let cover : Edges := ks.map fun x => (x,x)
  have size : cover.length = ks.length := List.length_map _
  have enough : cover.length ≤ k := size ▸ small
  simpa only [masks,casesAt,size] using masks_are_words (cover := cover) enough

theorem assignments_count {k : Nat} {ks : List Nat} (small : ks.length ≤ k) :
    (casesAt k ks).length = 2^ks.length := by rw [casesAt_exact small,words_count]

theorem conditioned_union {q : Query} {ks : List Nat} {k : Nat} (small : ks.length ≤ k) :
    (∃ word ∈ casesAt k ks, Pinned (conditioned q ks word)) ↔ Pinned q := by
  constructor
  · rintro ⟨_,_,valid⟩
    exact conditioned_sound valid
  · rintro ⟨a,src,yes,no⟩
    refine ⟨ks.map a,?_,conditioned_model src yes no⟩
    rw [casesAt_exact small,words_exact,List.length_map]

def either (results : List (Option Bool)) : Option Bool :=
  if results.contains (some true) then some true
  else if results.all (fun answer => answer == some false) then some false else none

theorem either_true (results : List (Option Bool)) :
    either results = some true ↔ some true ∈ results := by
  by_cases yes : some true ∈ results
  · simp [either,yes]
  · simp [either,yes]

theorem either_false (results : List (Option Bool)) :
    either results = some false ↔ ∀ result ∈ results, result = some false := by
  by_cases yes : some true ∈ results
  · have notAll : ¬ ∀ result ∈ results, result = some false := by
      intro h
      have wrong := h _ yes
      contradiction
    simp [either,yes,notAll]
  · simp [either,yes,List.all_eq_true,beq_iff_eq]

def localResults (cap width : Nat) (q : Query) (ks : List Nat) : List (Option Bool) :=
  (casesAt width ks).map fun w => Components.solve cap (conditioned q ks w)

def limited (cap width : Nat) (q : Query) (ks : List Nat) : Option Bool :=
  if ks.length ≤ width then either (localResults cap width q ks) else none

def solve (cap width : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  limited cap width q (boundaryNames q candidates)

theorem solve_sound {cap width : Nat} {q : Query} {candidates : List Nat} {answer : Bool}
    (hit : solve cap width q candidates = some answer) : answer = true ↔ Pinned q := by
  let ks := boundaryNames q candidates
  by_cases small : ks.length ≤ width
  · have iffUnion := conditioned_union (q := q) small
    have out : either (localResults cap width q ks) = some answer := by simpa [solve,limited,ks,small] using hit
    cases answer
    · have bad := (either_false _).mp out
      have notPinned : ¬ Pinned q := by
        intro yes
        obtain ⟨w,used,works⟩ := iffUnion.mpr yes
        have answerCase := bad _ (List.mem_map_of_mem (f := fun w => Components.solve cap (conditioned q ks w)) used)
        exact Bool.noConfusion ((Components.solve_sound answerCase).mpr works)
      simp [notPinned]
    · obtain ⟨w,used,answerCase⟩ := List.mem_map.mp ((either_true _).mp out)
      have works := (Components.solve_sound answerCase).mp rfl
      exact ⟨fun _ => iffUnion.mp ⟨w,used,works⟩,fun _ => rfl⟩
  · simp [solve,limited,ks,small] at hit

theorem solve_total {cap width : Nat} {q : Query} {candidates : List Nat}
    (small : (boundaryNames q candidates).length ≤ width)
    (all : ∀ w ∈ casesAt width (boundaryNames q candidates),
      ∃ value, Components.solve cap (conditioned q (boundaryNames q candidates) w) = some value) :
    ∃ answer, solve cap width q candidates = some answer := by
  let ks := boundaryNames q candidates
  by_cases yes : some true ∈ localResults cap width q ks
  · have hit := (either_true _).mpr yes
    exact ⟨true,by simpa [solve,limited,ks,small] using hit⟩
  · have no : either (localResults cap width q ks) = some false := by
      apply (either_false _).mpr
      intro result seen
      obtain ⟨w,used,rfl⟩ := List.mem_map.mp seen
      obtain ⟨b,answer⟩ := all w used
      cases b
      · exact answer
      · exact (yes (List.mem_map.mpr ⟨w,used,answer⟩)).elim
    exact ⟨false,by simpa [solve,limited,ks,small] using no⟩

theorem solve_total_at_part_size {cap width k : Nat} {q : Query} {candidates : List Nat}
    (small : (boundaryNames q candidates).length ≤ width) (budget : 2^k ≤ cap)
    (partsSmall : ∀ w ∈ casesAt width (boundaryNames q candidates), let fixed := conditioned q (boundaryNames q candidates) w;
      ∀ region ∈ Ports.parts fixed.1 fixed.2, (Ports.body fixed.1 region).length ≤ k) :
    ∃ answer, solve cap width q candidates = some answer :=
  solve_total small (fun w used => Components.solve_total_at_part_size budget (partsSmall w used))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
