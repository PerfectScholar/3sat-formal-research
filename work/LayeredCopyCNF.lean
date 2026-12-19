import AffineHullBlindCNF
import ImplicationAffineHull

/-! Stretch copy cycles so that every bounded sample of clauses has full affine span. -/

namespace LayeredCopyCNF

open AffinePivotDefect (F₂ bit_cases)
open AffineHullBlindCNF (Source sourceCNF implication decode)
open ImplicationAffineHull Cslib.Logic.PL

abbrev Slot (m : Nat) := Fin m × Fin 3
abbrev Variable (I : Type) (m r : Nat) := I ⊕ (Slot m × (Unit ⊕ (Bool × Fin r)))
abbrev Token (m r : Nat) := Fin m ⊕ (Slot m × Bool × Fin (r + 1))
abbrev Owner (I : Type) (m : Nat) := I ⊕ Slot m

variable {I : Type} {m r : Nat}

def occurrence (k : Slot m) : Variable I m r := .inr (k, .inl ())
def interior (k : Slot m) (back : Bool) (j : Fin r) : Variable I m r := .inr (k, .inr (back, j))
def label (f : Source I m) (k : Slot m) : I := (f k.1 k.2).1
def sign (f : Source I m) (k : Slot m) : Bool := (f k.1 k.2).2

def startVar (f : Source I m) (k : Slot m) (back : Bool) : Variable I m r :=
  if back then occurrence k else .inl (label f k)

def port (f : Source I m) (k : Slot m) (back : Bool) (r j : Nat) : Variable I m r :=
  if zero : j = 0 then startVar f k back
  else if middle : j ≤ r then interior k back ⟨j - 1, by omega⟩
  else startVar f k (!back)

private def phase : Variable I m r → Nat
  | .inl _ | .inr (_, .inl _) => 0
  | .inr (_, .inr (_, i)) => i.val + 1

private def startOwner (f : Source I m) (k : Slot m) (back : Bool) : Owner I m :=
  if back then .inr k else .inl (label f k)

private def owner (f : Source I m) (cut : Fin (r + 1)) : Variable I m r → Owner I m
  | .inl v => .inl v
  | .inr (k, .inl _) => .inr k
  | .inr (k, .inr (back, i)) =>
    if i.val + 1 ≤ cut.val then startOwner f k back else startOwner f k (!back)

private theorem phase_port (f : Source I m) (k : Slot m) (back : Bool) (j : Nat) :
    phase (port f k back r j) = if j ≤ r then j else 0 := by
  by_cases zero : j = 0
  · subst j
    cases back <;> simp [port, startVar, occurrence, phase]
  · by_cases middle : j ≤ r
    · simp [port, zero, middle, interior, phase]
      omega
    · cases back <;> simp [port, zero, middle, startVar, occurrence, phase]

private theorem owner_port (f : Source I m) (cut : Fin (r + 1))
    (k : Slot m) (back : Bool) (j : Nat) :
    owner f cut (port f k back r j) =
      if j ≤ cut.val then startOwner f k back else startOwner f k (!back) := by
  by_cases zero : j = 0
  · subst j
    cases back <;> simp [port, startVar, occurrence, owner, startOwner]
  · by_cases middle : j ≤ r
    · have same : j - 1 + 1 = j := by omega
      simp [port, zero, middle, interior, owner, same]
    · have beyond : ¬ j ≤ cut.val := by have := cut.isLt; omega
      cases back <;> simp [port, zero, middle, startVar, occurrence, owner, beyond, startOwner]

private def rank (cut : Fin (r + 1)) (x : Variable I m r) : Nat :=
  if cut.val < phase x then phase x - (cut.val + 1) else (r - cut.val) + phase x

private theorem kept_edge (f : Source I m) (cut i : Fin (r + 1))
    (different : i ≠ cut) (k : Slot m) (back : Bool) :
    owner f cut (port f k back r i.val) = owner f cut (port f k back r (i.val + 1)) ∧
      rank cut (port f k back r i.val) < rank cut (port f k back r (i.val + 1)) := by
  have separated : i.val ≠ cut.val := fun equal => different (Fin.ext equal)
  have iBound := i.isLt
  have cutBound := cut.isLt
  constructor
  · rw [owner_port, owner_port]
    have threshold : i.val ≤ cut.val ↔ i.val + 1 ≤ cut.val := by omega
    simp only [threshold]
  · have atStart : i.val ≤ r := by omega
    simp only [rank, phase_port, ite_eq_left atStart]
    by_cases edgeEnd : i.val + 1 ≤ r
    · simp only [ite_eq_left edgeEnd]
      split_ifs <;> omega
    · have notZero : ¬ cut.val < 0 := Nat.not_lt_zero _
      simp only [ite_eq_right edgeEnd, ite_eq_right notZero]
      split_ifs <;> omega

def clause (f : Source I m) : Token m r → Clause (Variable I m r)
  | .inl c => (List.finRange 3).map fun i => (occurrence (c, i), sign f (c, i))
  | .inr (k, back, i) => implication (port f k back r i.val) (port f k back r (i.val + 1))

def bitValue (s : Bool) : F₂ := if s then 1 else 0

theorem decode_eq_bit {A : Type} (x : A → F₂) (a : A) (s : Bool) :
    decode x a = s ↔ x a = bitValue s := by
  rcases bit_cases (x a) with h | h <;> cases s <;> simp [decode, bitValue, h]

theorem implication_bits {A : Type} (x : A → F₂) (a b : A) :
    (implication a b).eval (decode x) = true ↔ (x a = 1 → x b = 1) := by
  by_cases ha : x a = 1 <;> by_cases hb : x b = 1 <;>
    simp [implication, decode, ha, hb]

def selectedEdges (f : Source I m) (chosen : List (Token m r)) : Variable I m r → Variable I m r → Prop :=
  fun a b => ∃ k back i, Sum.inr (k, back, i) ∈ chosen ∧
    a = port f k back r i.val ∧ b = port f k back r (i.val + 1)

def selectedMain (chosen : List (Token m r)) : Set (Fin m) := {c | Sum.inl c ∈ chosen}

theorem chosen_model (f : Source I m) (chosen : List (Token m r)) (x : Variable I m r → F₂) :
    CNF.eval (decode x) (chosen.map (clause f)) = true ↔
      Model (selectedEdges f chosen) (selectedMain chosen)
        (fun c i => occurrence (c, i)) (fun c i => bitValue (sign f (c, i))) x := by
  rw [CNF.eval_map_eq_true_iff]
  have mainExact (c : Fin m) :
      (clause f (Sum.inl c : Token m r)).eval (decode x) = true ↔
        ∃ i, x (occurrence (c, i)) = bitValue (sign f (c, i)) := by
    rw [clause, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨lit, present, trueValue⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
      exact ⟨i, (decode_eq_bit _ _ _).mp trueValue⟩
    · rintro ⟨i, trueValue⟩
      exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, (decode_eq_bit _ _ _).mpr trueValue⟩
  constructor
  · intro all
    constructor
    · rintro _ _ ⟨k, back, i, present, rfl, rfl⟩
      exact (implication_bits _ _ _).mp (all _ present)
    · exact fun c present => (mainExact c).mp (all _ present)
  · rintro ⟨edges, mains⟩ (c | ⟨k, back, i⟩) present
    · exact (mainExact c).mpr (mains c present)
    · exact (implication_bits _ _ _).mpr (edges _ _ ⟨k, back, i, present, rfl, rfl⟩)

private def usedLayers (chosen : List (Token m r)) : Finset (Fin (r + 1)) :=
  (chosen.filterMap fun
    | .inl _ => none
    | .inr (_, _, i) => some i).toFinset

private theorem missing_layer (chosen : List (Token m r)) (small : chosen.length ≤ r) :
    ∃ cut, cut ∉ usedLayers chosen := by
  classical
  by_contra absent
  have all : (Finset.univ : Finset (Fin (r + 1))) ⊆ usedLayers chosen :=
    fun i _ => by_contra fun missing => absent ⟨i, missing⟩
  have bound := Finset.card_le_card all
  have length : (usedLayers chosen).card ≤ chosen.length := by
    unfold usedLayers
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  simp at bound
  omega

private theorem used_of_edge {chosen : List (Token m r)} {k : Slot m} {back : Bool}
    {i : Fin (r + 1)} (present : Sum.inr (k, back, i) ∈ chosen) : i ∈ usedLayers chosen := by
  simp only [usedLayers, List.mem_toFinset, List.mem_filterMap]
  exact ⟨_, present, rfl⟩

theorem bounded_selection_full_hull [Fintype I] [DecidableEq I] (f : Source I m)
    (chosen : List (Token m r)) (small : chosen.length ≤ r) :
    affineSpan F₂ {x : Variable I m r → F₂ | CNF.eval (decode x) (chosen.map (clause f)) = true} = ⊤ := by
  obtain ⟨cut, omitted⟩ := missing_layer chosen small
  have modelEq : {x : Variable I m r → F₂ | CNF.eval (decode x) (chosen.map (clause f)) = true} =
      {x | Model (selectedEdges f chosen) (selectedMain chosen)
        (fun c i => occurrence (c, i)) (fun c i => bitValue (sign f (c, i))) x} := by
    ext x
    exact chosen_model f chosen x
  rw [modelEq]
  let base : Owner I m → F₂ := fun
    | .inl _ => 0
    | .inr k => bitValue (sign f k)
  apply separated_dag_full_hull _ _ _ _ (owner f cut) (rank cut) base
  · rintro _ _ ⟨k, back, i, member, rfl, rfl⟩
    apply kept_edge
    intro equal
    exact omitted (equal ▸ used_of_edge member)
  · intro c _
    change Sum.inr (c, (0 : Fin 3)) ≠ (Sum.inr (c, (1 : Fin 3)) : Owner I m)
    simp
  · intro _ _ _
    rfl

def armTokens (k : Slot m) (r : Nat) : List (Token m r) :=
  (List.finRange (r + 1)).flatMap fun i => [.inr (k, false, i), .inr (k, true, i)]

def tokens (m r : Nat) : List (Token m r) :=
  (List.finRange m).flatMap fun c => .inl c ::
    (List.finRange 3).flatMap fun i => armTokens (c, i) r

theorem tokens_all (t : Token m r) : t ∈ tokens m r := by
  cases t with
  | inl c => exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_self⟩
  | inr rest =>
    obtain ⟨⟨c, i⟩, back, k⟩ := rest
    refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩⟩)⟩
    cases back <;> simp

def encoding (f : Source I m) (r : Nat) : CNF (Variable I m r) := (tokens m r).map (clause f)

theorem encoding_length (f : Source I m) (r : Nat) :
    (encoding f r).length = m * (1 + 6 * (r + 1)) := by
  by_cases zero : m = 0
  · subst m
    simp [encoding, tokens]
  · simp [encoding, tokens, armTokens, List.length_flatMap, Nat.mul_comm, zero]
    omega

theorem encoding_width (f : Source I m) (r : Nat) : ∀ c ∈ encoding f r, c.length ≤ 3 := by
  intro c member
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp member
  rcases t with j | ⟨k, back, i⟩ <;> simp [clause, implication]

private theorem choose_tokens (f : Source I m) (chosen : CNF (Variable I m r))
    (fromEncoding : ∀ c ∈ chosen, c ∈ encoding f r) :
    ∃ ts : List (Token m r), ts.map (clause f) = chosen ∧ ts.length = chosen.length := by
  induction chosen with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c rest ih =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (fromEncoding c List.mem_cons_self)
    obtain ⟨ts, equal, count⟩ := ih fun d hd => fromEncoding d (List.mem_cons_of_mem _ hd)
    exact ⟨t :: ts, by simp [equal], by simp [count]⟩

theorem bounded_subformula_full_hull [Fintype I] [DecidableEq I] (f : Source I m)
    (chosen : CNF (Variable I m r)) (fromEncoding : ∀ c ∈ chosen, c ∈ encoding f r)
    (small : chosen.length ≤ r) :
    affineSpan F₂ {x : Variable I m r → F₂ | chosen.eval (decode x) = true} = ⊤ := by
  obtain ⟨ts, rfl, count⟩ := choose_tokens f chosen fromEncoding
  apply bounded_selection_full_hull f ts
  omega

theorem bounded_sweep_fixed [Fintype I] [DecidableEq I] {W : Type}
    [AddCommGroup W] [Module F₂ W] (f : Source I m)
    (blocks : List (AffineHullPropagation.Block (Variable I m r → F₂) W))
    (locality : ∀ b ∈ blocks, ∃ chosen : CNF (Variable I m r),
      (∀ c ∈ chosen, c ∈ encoding f r) ∧ chosen.length ≤ r ∧
        b.view ⁻¹' b.allowed = {x | chosen.eval (decode x) = true}) :
    AffineHullPropagation.sweep blocks ⊤ = ⊤ := by
  apply (AffineHullPropagation.sweep_fixed_iff _ _).mpr
  intro block member
  obtain ⟨chosen, membership, small, exactView⟩ := locality block member
  apply AffineHullPropagation.top_fixed_of_full_hull
  rw [exactView, bounded_subformula_full_hull f chosen membership small]

def underlying (f : Source I m) : Variable I m r → I
  | .inl value => value
  | .inr (k, _) => label f k

private theorem port_underlying (f : Source I m) (k : Slot m) (back : Bool) (r j : Nat) :
    underlying f (port f k back r j) = label f k := by
  by_cases zero : j = 0 <;> by_cases middle : j ≤ r <;>
    cases back <;> simp [port, zero, middle, startVar, occurrence, interior, underlying]

abbrev allEdges (f : Source I m) (r : Nat) := selectedEdges f (tokens m r)

private theorem edge_at (f : Source I m) (k : Slot m) (back : Bool) (i : Fin (r + 1)) :
    allEdges f r (port f k back r i.val) (port f k back r (i.val + 1)) :=
  ⟨k, back, i, tokens_all _, rfl, rfl⟩

private theorem arm_segment (f : Source I m) (k : Slot m) (back : Bool) (first last : Nat)
    (ordered : first ≤ last) (inRange : last ≤ r + 1) :
    Reach (allEdges f r) (port f k back r first) (port f k back r last) := by
  induction last with
  | zero =>
    have same : first = 0 := by omega
    subst first
    exact .refl
  | succ last ih =>
    by_cases same : first = last + 1
    · subst first
      exact .refl
    · exact (ih (by omega) (by omega)).tail (edge_at f k back ⟨last, by omega⟩)

private theorem endpoints (f : Source I m) (k : Slot m) :
    Reach (allEdges f r) (.inl (label f k)) (occurrence k) ∧
    Reach (allEdges f r) (occurrence k) (.inl (label f k)) := by
  constructor
  · simpa [port, startVar] using arm_segment (r := r) f k false 0 (r + 1) (by omega) le_rfl
  · simpa [port, startVar] using arm_segment (r := r) f k true 0 (r + 1) (by omega) le_rfl

private theorem own_paths (f : Source I m) (x : Variable I m r) :
    Reach (allEdges f r) (.inl (underlying f x)) x ∧
      Reach (allEdges f r) x (.inl (underlying f x)) := by
  rcases x with value | ⟨k, marker | ⟨back, i⟩⟩
  · exact ⟨.refl, .refl⟩
  · cases marker
    exact endpoints f k
  · have pos : i.val + 1 ≠ 0 := by omega
    have bounded : i.val + 1 ≤ r := i.isLt
    have mid : port f k back r (i.val + 1) = interior k back i := by
      simp [port, bounded]
    have initial := arm_segment (r := r) f k back 0 (i.val + 1) (by omega) (by omega)
    have later := arm_segment (r := r) f k back (i.val + 1) (r + 1) (by omega) le_rfl
    have between : Reach (allEdges f r) (startVar f k back) (interior k back i) ∧
        Reach (allEdges f r) (interior k back i) (startVar f k (!back)) := by
      exact ⟨by simpa [port, pos, bounded, mid] using initial,
        by simpa [mid, port, pos, bounded] using later⟩
    cases back
    · exact ⟨between.1, between.2.trans (endpoints f k).2⟩
    · exact ⟨(endpoints f k).1.trans between.1, between.2⟩

private theorem reaches_same_origin (f : Source I m) {x y : Variable I m r}
    (there : Reach (allEdges f r) x y) : underlying f x = underlying f y := by
  induction there with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨k, back, i, _, left, right⟩ := edge
    rw [right, port_underlying, ← port_underlying f k back r i.val, ← left]
    exact ih

theorem scc_exact (f : Source I m) (x y : Variable I m r) :
    (Reach (allEdges f r) x y ∧ Reach (allEdges f r) y x) ↔ underlying f x = underlying f y := by
  constructor
  · exact fun paths => reaches_same_origin f paths.1
  · intro same
    obtain ⟨fromX, toX⟩ := own_paths f x
    obtain ⟨fromY, toY⟩ := own_paths f y
    rw [← same] at fromY toY
    exact ⟨toX.trans fromY, toY.trans fromX⟩

private theorem source_rows (f : Source I m) (x : I → F₂) :
    (sourceCNF f).eval (decode x) = true ↔
      ∀ c, ∃ i, x (label f (c, i)) = bitValue (sign f (c, i)) := by
  have three : List.finRange 3 = [0, 1, 2] := by decide
  have written (c : Fin m) : [f c 0, f c 1, f c 2] = (List.finRange 3).map (f c) := by
    rw [three]
    rfl
  rw [sourceCNF, CNF.eval_map_eq_true_iff]
  constructor
  · intro all c
    have h := all c (List.mem_finRange c)
    rw [written, Clause.eval_eq_true_iff] at h
    obtain ⟨lit, inList, fits⟩ := h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp inList
    exact ⟨i, (decode_eq_bit _ _ _).mp fits⟩
  · intro all c _
    obtain ⟨i, fits⟩ := all c
    rw [written, Clause.eval_eq_true_iff]
    exact ⟨f c i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, (decode_eq_bit _ _ _).mpr fits⟩

private theorem decode_bitValue {A : Type} (b : A → Bool) :
    decode (fun i => bitValue (b i)) = b := by
  funext i
  cases h : b i <;> simp [decode, bitValue, h]

theorem contract_implications_exact {A : Type} (formula : CNF A) (edge : A → A → Prop)
    (representative : A → A)
    (supplied : ∀ a b, edge a b → implication a b ∈ formula)
    (connected : ∀ a, Reach edge a (representative a) ∧ Reach edge (representative a) a) :
    (formula.relabel representative).Satisfiable ↔ formula.Satisfiable := by
  constructor
  · rintro ⟨assignment, fits⟩
    exact ⟨assignment ∘ representative, by simpa only [CNF.eval_relabel] using fits⟩
  · rintro ⟨assignment, fits⟩
    let bits : A → F₂ := fun i => bitValue (assignment i)
    have reads : decode bits = assignment := decode_bitValue assignment
    have valid : Respects edge bits := by
      intro a b present
      apply (implication_bits bits a b).mp
      rw [reads]
      exact (CNF.eval_eq_true_iff _ _).mp fits _ (supplied a b present)
    have agrees : assignment ∘ representative = assignment := by
      funext a
      have equal := (strong_component_iff_equal edge a (representative a)).mp
        (connected a) bits valid
      have decoded := congrArg (fun bit : F₂ => decide (bit = 1)) equal
      change decode bits a = decode bits (representative a) at decoded
      rw [reads] at decoded
      exact decoded.symm
    exact ⟨assignment, by simpa only [CNF.eval_relabel, agrees] using fits⟩

theorem encoding_exact (f : Source I m) (r : Nat) :
    (encoding f r).Satisfiable ↔ (sourceCNF f).Satisfiable := by
  constructor
  · rintro ⟨y, trueFormula⟩
    let x := fun v => bitValue (y v)
    have passes : (encoding f r).eval (decode x) = true := by
      rw [show decode x = y from decode_bitValue y]
      exact trueFormula
    obtain ⟨edges, main⟩ := (chosen_model f (tokens m r) x).mp passes
    refine ⟨decode (x ∘ Sum.inl), (source_rows f _).mpr fun c => ?_⟩
    obtain ⟨i, chosen⟩ := main c (tokens_all _)
    have equal := (strong_component_iff_equal _ _ _).mp (endpoints (r := r) f (c, i)) x edges
    exact ⟨i, equal.trans chosen⟩
  · rintro ⟨y, trueFormula⟩
    let x : I → F₂ := fun v => bitValue (y v)
    have passes : (sourceCNF f).eval (decode x) = true := by
      rw [show decode x = y from decode_bitValue y]
      exact trueFormula
    let extended : Variable I m r → F₂ := x ∘ underlying f
    refine ⟨decode extended, (chosen_model f (tokens m r) extended).mpr ⟨?_, ?_⟩⟩
    · rintro _ _ ⟨k, back, i, _, rfl, rfl⟩ active
      simpa [extended, port_underlying] using active
    · exact fun c _ => (source_rows f x).mp passes c

theorem arbitrary_exact_width_three [Fintype I] [DecidableEq I] (f : CNF I)
    (width : ∀ c ∈ f, c.length = 3) (r : Nat) :
    ∃ g : CNF (Variable I f.length r), g.length = f.length * (1 + 6 * (r + 1)) ∧
      (∀ c ∈ g, c.length ≤ 3) ∧ (g.Satisfiable ↔ f.Satisfiable) ∧
      ∀ chosen : CNF (Variable I f.length r), (∀ c ∈ chosen, c ∈ g) → chosen.length ≤ r →
        affineSpan F₂ {x : Variable I f.length r → F₂ | chosen.eval (decode x) = true} = ⊤ := by
  let source := AffineHullBlindCNF.sourceFromCNF f width
  refine ⟨encoding source r, encoding_length _ _, encoding_width _ _, ?_, ?_⟩
  · rw [encoding_exact, AffineHullBlindCNF.sourceFromCNF_replays]
  · exact fun chosen present small => bounded_subformula_full_hull source chosen present small

end LayeredCopyCNF

#print axioms LayeredCopyCNF.bounded_selection_full_hull
#print axioms LayeredCopyCNF.encoding_length
#print axioms LayeredCopyCNF.encoding_width
#print axioms LayeredCopyCNF.bounded_subformula_full_hull
#print axioms LayeredCopyCNF.bounded_sweep_fixed
#print axioms LayeredCopyCNF.scc_exact
#print axioms LayeredCopyCNF.contract_implications_exact
#print axioms LayeredCopyCNF.encoding_exact
#print axioms LayeredCopyCNF.arbitrary_exact_width_three
