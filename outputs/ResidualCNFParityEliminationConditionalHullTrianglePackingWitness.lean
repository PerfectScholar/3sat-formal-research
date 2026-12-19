import ResidualCNFParityEliminationConditionalHullTrianglePacking

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking

open Cslib.Logic.PL Cslib.Complexity
open ConditionalHull.Controls (replace)

set_option maxHeartbeats 6700000
set_option maxRecDepth 17500

def Compatible (p q : Pin) : Prop :=
  name p.1 < name q.1 ∧ (p.2 = true ∨ q.2 = true ∨ ¬ Conflict p.1 q.1)

instance (p q : Pin) : Decidable (Compatible p q) := by
  unfold Compatible
  infer_instance

def banned (p : Pin) (s : Slot) : Bool :=
  if p.2 then s == p.1 else decide (Conflict p.1 s)

def high (p q : Pin) (s : Slot) : Bool := banned p s || banned q s

def pick (p q : Pin) (i : Block) : Colour :=
  if i = p.1.1 ∧ p.2 = false then p.1.2
  else if i = q.1.1 ∧ q.2 = false then q.1.2
  else ((List.ofFn (id : Colour → Colour)).find? fun c => !high p q (i,c)).getD 0

private def slotBit (p q : Pin) (s : Slot) : Bool := decide (s.2 ≠ pick p q s.1)

private theorem compatible_distinct {p q : Pin} (ok : Compatible p q) : p.1 ≠ q.1 :=
  fun same => (Nat.ne_of_lt ok.1) (congrArg name same)

private theorem both_low_compatible {p q : Pin} (ok : Compatible p q)
    (lp : p.2 = false) (lq : q.2 = false) : ¬ Conflict p.1 q.1 := by
  simpa [lp,lq] using ok.2

private theorem zero_unbanned {p q : Pin} (apart : p.1 ≠ q.1)
    (okay : p.2 = true ∨ q.2 = true ∨ ¬ Conflict p.1 q.1) (low : p.2 = false) :
    high p q p.1 = false := by
  have self : banned p p.1 = false := by simp [banned,low,Conflict]
  unfold high
  rw [self]
  cases bit : q.2
  · have free : ¬ Conflict p.1 q.1 := by simpa [low,bit] using okay
    have reverse : ¬ Conflict q.1 p.1 := fun rel => free (conflict_symm rel)
    simp [banned,bit,reverse]
  · simp [banned,bit,apart]

private theorem excludes_one {p : Pin} {i : Block} (notHere : ¬ (i = p.1.1 ∧ p.2 = false))
    {c : Colour} (bad : banned p (i,c) = true) : c = p.1.2 := by
  cases bit : p.2
  · have rel : Conflict p.1 (i,c) := by simpa [banned,bit] using bad
    rcases rel.2 with same | same
    · exact (notHere ⟨same.symm,bit⟩).elim
    · exact same.symm
  · have eq : (i,c) = p.1 := by simpa [banned,bit] using bad
    exact congrArg Prod.snd eq

private theorem pick_allowed {p q : Pin} (ok : Compatible p q) (i : Block) :
    high p q (i,pick p q i) = false := by
  have different := compatible_distinct ok
  by_cases left : i = p.1.1 ∧ p.2 = false
  · have eq : (i,p.1.2) = p.1 := Prod.ext left.1 rfl
    simpa [pick,left,eq] using zero_unbanned different ok.2 left.2
  · by_cases right : i = q.1.1 ∧ q.2 = false
    · have eq : (i,q.1.2) = q.1 := Prod.ext right.1 rfl
      have swapped : q.2 = true ∨ p.2 = true ∨ ¬ Conflict q.1 p.1 := by
        rcases ok.2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr fun rel => h (conflict_symm rel))
      rw [pick,ite_eq_right left,ite_eq_left right,eq]
      simpa only [high,Bool.or_comm] using zero_unbanned (Ne.symm different) swapped right.2
    · have palette : ∀ x y : Colour, ∃ c : Colour, c ≠ x ∧ c ≠ y := by decide +kernel
      obtain ⟨c,awayP,awayQ⟩ := palette p.1.2 q.1.2
      have allowed (v : Colour) (a : v ≠ p.1.2) (b : v ≠ q.1.2) :
          (!high p q (i,v)) = true := by
        have one : banned p (i,v) = false := by
          cases hx : banned p (i,v)
          · rfl
          · exact (a (excludes_one left hx)).elim
        have two : banned q (i,v) = false := by
          cases hy : banned q (i,v)
          · rfl
          · exact (b (excludes_one right hy)).elim
        simp [high,one,two]
      cases found : (List.ofFn (id : Colour → Colour)).find? (fun v => !high p q (i,v)) with
      | none =>
        have miss := List.find?_eq_none.mp found c (List.mem_ofFn.mpr ⟨c,rfl⟩)
        simp [allowed c awayP awayQ] at miss
      | some v =>
        have pass := List.find?_some (p := fun c : Colour => !high p q (i,c)) found
        unfold pick
        rw [ite_eq_right left,ite_eq_right right,found]
        change high p q (i,v) = false
        cases checked : high p q (i,v) <;> simp_all

private theorem local_choices (p q : Pin) (ok : Compatible p q) :
    slotBit p q p.1 = p.2 ∧ slotBit p q q.1 = q.2 ∧
      ∀ s, high p q s = true → slotBit p q s = true := by
  have positive (s : Slot) (h : high p q s = true) : slotBit p q s = true := by
    apply decide_eq_true_eq.mpr
    intro same
    have eq : s = (s.1,pick p q s.1) := Prod.ext rfl same
    rw [eq,pick_allowed ok] at h
    contradiction
  refine ⟨?_,?_,positive⟩
  · cases bit : p.2
    · simp [slotBit,pick,bit]
    · exact positive _ (by simp [high,banned,bit])
  · cases bit : q.2
    · have notFirst : ¬ (q.1.1 = p.1.1 ∧ p.2 = false) := by
        rintro ⟨same,both⟩
        exact both_low_compatible ok both bit ⟨compatible_distinct ok,Or.inl same.symm⟩
      simp [slotBit,pick,bit,notFirst]
    · exact positive _ (by simp [high,banned,bit])

def cutOf (cs : Block → Colour) (v : Nat) : Bool :=
  (List.ofFn (id : Block → Block)).any fun i => v == 3*i.val + (3-(cs i).val)

private theorem cutOf_on (cs : Block → Colour) (i : Block) (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 3) :
    cutOf cs (3*i.val+d) = (d == 3-(cs i).val) := by
  apply Bool.eq_iff_iff.mpr
  rw [cutOf,List.any_eq_true]
  constructor
  · rintro ⟨j,_,hit⟩
    have eq := beq_iff_eq.mp hit
    have valid := (cs j).isLt
    have same : i = j := Fin.ext (by omega)
    subst j
    exact beq_iff_eq.mpr (by omega)
  · intro hit
    exact ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,beq_iff_eq.mpr (congrArg (3*i.val + ·) (beq_iff_eq.mp hit))⟩

private theorem edge_cut (cs : Block → Colour) (s : Slot) :
    edgeBit (cutOf cs) (edge s) = decide (s.2 ≠ cs s.1) := by
  obtain ⟨i,c⟩ := s
  fin_cases c
  · change (cutOf cs (3*i.val+1) ^^ cutOf cs (3*i.val+2)) = decide ((0 : Colour) ≠ cs i)
    rw [cutOf_on cs i 1 (by decide) (by decide),cutOf_on cs i 2 (by decide) (by decide)]
    generalize cs i = colour
    fin_cases colour <;> decide
  · change (cutOf cs (3*i.val+1) ^^ cutOf cs (3*i.val+3)) = decide ((1 : Colour) ≠ cs i)
    rw [cutOf_on cs i 1 (by decide) (by decide),cutOf_on cs i 3 (by decide) (by decide)]
    generalize cs i = colour
    fin_cases colour <;> decide
  · change (cutOf cs (3*i.val+2) ^^ cutOf cs (3*i.val+3)) = decide ((2 : Colour) ≠ cs i)
    rw [cutOf_on cs i 2 (by decide) (by decide),cutOf_on cs i 3 (by decide) (by decide)]
    generalize cs i = colour
    fin_cases colour <;> decide

private def model (p q : Pin) : Potential := cutOf (pick p q)

private theorem model_name (p q : Pin) (s : Slot) : cutLabels (model p q) (name s) = slotBit p q s := by
  exact (cutLabels_key _ _).trans (edge_cut _ _)

private def centre (p q : Pin) (v : Nat) : Bool :=
  !(((v == name p.1) && !p.2) || ((v == name q.1) && !q.2))

private theorem centre_low (p q : Pin) (s : Slot) :
    centre p q (name s) = false ↔ (s = p.1 ∧ p.2 = false) ∨ (s = q.1 ∧ q.2 = false) := by
  have neg (b : Bool) : (!b) = false ↔ b = true := by cases b <;> decide
  have pos (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [centre,neg,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,name_injective.eq_iff,pos]

private theorem centre_pins {p q : Pin} (ok : Compatible p q) :
    centre p q (name p.1) = p.2 ∧ centre p q (name q.1) = q.2 := by
  have different : name p.1 ≠ name q.1 := Nat.ne_of_lt ok.1
  cases bp : p.2 <;> cases bq : q.2 <;> simp [centre,different,Ne.symm different,bp,bq]

private theorem centre_frame {p q : Pin} (ok : Compatible p q) : (labelFrame input).eval (centre p q) = true := by
  apply (frame_eval _).mpr
  intro x y related
  by_cases yesX : centre p q (name x) = true
  · exact Or.inl yesX
  by_cases yesY : centre p q (name y) = true
  · exact Or.inr yesY
  have zx := (centre_low p q x).mp (by cases h : centre p q (name x) <;> simp_all)
  have zy := (centre_low p q y).mp (by cases h : centre p q (name y) <;> simp_all)
  exfalso
  rcases zx with ⟨rfl,hx⟩ | ⟨rfl,hx⟩ <;> rcases zy with ⟨same,hy⟩ | ⟨same,hy⟩ <;> subst y
  · exact related.1 rfl
  · simpa [hx,hy,related] using ok.2
  · simpa [hx,hy,conflict_symm related] using ok.2
  · exact related.1 rfl

private theorem model_neighbor_high {p q : Pin} (ok : Compatible p q) {x y : Slot}
    (related : Conflict x y) (zero : centre p q (name y) = false) :
    cutLabels (model p q) (name x) = true := by
  have forced : high p q x = true := by
    rcases (centre_low p q y).mp zero with ⟨rfl,low⟩ | ⟨rfl,low⟩
    · simp [high,banned,low,conflict_symm related]
    · simp [high,banned,low,conflict_symm related]
  rw [model_name]
  exact (local_choices p q ok).2.2 x forced

private theorem altered_frame {p q : Pin} (ok : Compatible p q) (v : Nat) :
    (labelFrame input).eval (replace (centre p q) (cutLabels (model p q)) v) = true := by
  apply (frame_eval _).mpr
  intro x y related
  by_cases onX : name x = v
  · have offY : name y ≠ v := fun h => related.1 (name_injective (onX.trans h.symm))
    cases old : centre p q (name y)
    · exact Or.inl (by simpa [replace,onX] using model_neighbor_high ok related old)
    · exact Or.inr (by simp [replace,offY,old])
  · by_cases onY : name y = v
    · cases old : centre p q (name x)
      · exact Or.inr (by simpa [replace,onY] using model_neighbor_high ok (conflict_symm related) old)
      · exact Or.inl (by simp [replace,onX,old])
    · simpa [replace,onX,onY] using (frame_eval _).mp (centre_frame ok) x y related

def named (p q : Pin) : Query := ((name p.1,p.2),(name q.1,q.2))

theorem compatible_slice_live {p q : Pin} (ok : Compatible p q) :
    XORSAT.Satisfiable (slice state (named p q)) := by
  have centerPins := centre_pins ok
  have modelPins : cutLabels (model p q) (name p.1) = p.2 ∧ cutLabels (model p q) (name q.1) = q.2 := by
    rw [model_name,model_name]
    have verified := local_choices p q ok
    exact ⟨verified.1,verified.2.1⟩
  apply realized_slice_live shape (named p q) (model p q) (centre p q)
  · exact (withPair_exact _ _ _).mpr ⟨centerPins.1,centerPins.2,centre_frame ok⟩
  · intro v _ different
    have offP : name p.1 ≠ v := by
      intro on
      subst v
      exact different (modelPins.1.trans centerPins.1.symm)
    have offQ : name q.1 ≠ v := by
      intro on
      subst v
      exact different (modelPins.2.trans centerPins.2.symm)
    exact (withPair_exact _ _ _).mpr
      ⟨by simpa [replace,named,offP] using centerPins.1,
        by simpa [replace,named,offQ] using centerPins.2,altered_frame ok v⟩

theorem live : LiveSlices state := by
  rintro ⟨⟨x,b⟩,⟨y,c⟩⟩ queried ⟨a,model⟩
  have queryData : x ∈ state.2.vars ∧ y ∈ state.2.vars ∧ x < y :=
    (queries_mem (s := state)).mp queried
  obtain ⟨seenX,seenY,order⟩ := queryData
  change x ∈ (labelFrame input).vars at seenX
  change y ∈ (labelFrame input).vars at seenY
  obtain ⟨u,sameX⟩ := frame_name (v := x) seenX
  obtain ⟨w,sameY⟩ := frame_name (v := y) seenY
  change (withPair (labelFrame input) ((x,b),(y,c))).eval a = true at model
  rw [sameX,sameY] at model order ⊢
  have data : a (name u) = b ∧ a (name w) = c ∧ (labelFrame input).eval a = true :=
    (withPair_exact (labelFrame input) ((name u,b),(name w,c)) a).mp model
  obtain ⟨hx,hy,frame⟩ := data
  have ok : Compatible (u,b) (w,c) := by
    refine ⟨order,?_⟩
    by_cases related : Conflict u w
    · rcases (frame_eval _).mp frame u w related with good | good
      · exact Or.inl (hx.symm.trans good)
      · exact Or.inr (Or.inl (hy.symm.trans good))
    · exact Or.inr (Or.inr related)
  change XORSAT.Satisfiable (slice state (named (u,b) (w,c)))
  exact compatible_slice_live ok

theorem pair_sweep_fixed (n : Nat) : Same state (repeats n state) :=
  every_round_fixed (frame_width shape) live n

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair.Stability.TrianglePacking

