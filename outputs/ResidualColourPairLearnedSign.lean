import ResidualColourSignedDominanceNative

/-! Learn signed relations that follow from membership and conditional parity. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open SignedTwin (Boundary readBoundary equality)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)

abbrev Flags := Bool × Bool
abbrev Rows := List (Edge × Flags)

def binary (p : Pattern) : CNF Nat := Feedback.Pair.premise p (Feedback.Pair.execute p)

def underOff (p : Pattern) (o : Oracle) (e : Edge) : List Nat :=
  Feedback.under p o (e.1,false) ++ Feedback.under p o (e.2,false)

def parity (p : Pattern) (o : Oracle) (e : Edge) : XORSAT.System := Feedback.system p (underOff p o e)

def forbids (s : XORSAT.System) (e : Edge) (different : Bool) : Bool :=
  !XORSAT.solve (Feedback.equation different e :: s)

def noMembers (o : Oracle) (e : Edge) : Bool := precedes o (e.1,true) (e.2,false)

def noNonmembers (o : Oracle) (e : Edge) : Bool := precedes o (e.1,false) (e.2,true)

def mark (b : Boundary) (o : Oracle) (s : XORSAT.System) (e : Edge) : Flags :=
  let offImpossible := noNonmembers o e
  let odd := adjacent b.1 e.1 e.2 || (noMembers o e && (offImpossible || forbids s e false))
  let even := adjacent (equality b) e.1 e.2 || offImpossible || forbids s e true
  (odd,even)

def flags (p : Pattern) (o : Oracle) (e : Edge) : Flags :=
  mark (readBoundary p) o (parity p o e) e

def rows (p : Pattern) (o : Oracle) : Rows :=
  (PairQuotient.pool (erase p).1).map fun e => (e,flags p o e)

def oddList (rs : Rows) : List Edge := (rs.filter fun r => r.2.1).map Prod.fst

def evenList (rs : Rows) : List Edge := (rs.filter fun r => r.2.2).map Prod.fst

def fill (names : List Nat) (rs : Rows) : Boundary := ((names,oddList rs),evenList rs)

def learned (p : Pattern) : Boundary :=
  let facts := rows p (build (binary p))
  fill (erase p).1 facts

private theorem different_tints (h a b : Hue) (ha : a ≠ h) (hb : b ≠ h) :
    remainingBit h a = remainingBit h b ↔ a = b := by
  revert h a b
  decide +kernel

theorem source_signs {p : Pattern} {f : Nat → Hue} {h : Hue} (fit : Proper (erase p) f)
    (supports : ∀ e ∈ table p,allows f e h) : ResidualSigns p (membership f h) (remainingBit h ∘ f) := by
  constructor
  · intro e used a b same
    obtain ⟨u,v⟩ := exterior_edge_names used
    have equal := (different_tints h _ _ (of_decide_eq_false a) (of_decide_eq_false b)).mp same
    exact fit _ u _ v (adjacent_iff.mpr (.inl used)) equal
  · intro e used a b
    rcases supports e used with equals | isLeft | isRight
    · exact congrArg (remainingBit h) equals
    · exact (of_decide_eq_false a isLeft.symm).elim
    · exact (of_decide_eq_false b isRight.symm).elim

theorem binary_valid {p : Pattern} {f : Nat → Hue} {h : Hue} (fit : Proper (erase p) f)
    (supports : ∀ e ∈ table p,allows f e h) : (binary p).eval (membership f h) = true := by
  rw [binary,Feedback.Pair.execute_eq]
  exact Feedback.Pair.run_sound (model_frame fit supports) (source_signs fit supports) _

theorem binary_width (p : Pattern) : ∀ c ∈ binary p,c.length ≤ 2 :=
  Feedback.Pair.premise_width p (Feedback.Pair.execute p)

private theorem consequence {p : Pattern} {z : Nat → Bool} (sat : (binary p).eval z = true)
    {a b : Feedback.Lit} (yes : precedes (build (binary p)) a b = true) (first : z a.1 = a.2) :
    z b.1 = b.2 :=
  beq_iff_eq.mp ((GuardImplicationTable.precedes_exact (binary_width p) a b).mp yes z sat (beq_iff_eq.mpr first))

private theorem underOff_subset {p : Pattern} {z : Nat → Bool} (sat : (binary p).eval z = true)
    {e : Edge} (u : z e.1 = false) (v : z e.2 = false) :
    underOff p (build (binary p)) e ⊆ Feedback.outside p z := by
  intro x listed
  rcases List.mem_append.mp listed with first | second
  · obtain ⟨live,rule⟩ := List.mem_filter.mp first
    exact List.mem_filter.mpr ⟨live,by simp [consequence sat rule u]⟩
  · obtain ⟨live,rule⟩ := List.mem_filter.mp second
    exact List.mem_filter.mpr ⟨live,by simp [consequence sat rule v]⟩

private theorem parity_model {p : Pattern} {z d : Nat → Bool} (sat : (binary p).eval z = true)
    (signs : ResidualSigns p z d) {e : Edge} (u : z e.1 = false) (v : z e.2 = false) :
    (parity p (build (binary p)) e).Holds d := by
  have sub := underOff_subset sat u v
  have absent {x : Nat} (used : x ∈ Feedback.outside p z) : z x = false := by
    simpa using (List.mem_filter.mp used).2
  exact (Feedback.system_exact ..).mpr ⟨fun e live a b =>
    signs.1 e live (absent (sub a)) (absent (sub b)),
    fun e live a b => signs.2 e live (absent (sub a)) (absent (sub b))⟩

private theorem equation_if (e : Edge) (d : Nat → Bool) (q : Bool) :
    (Feedback.equation q e).Holds d ↔ ((d e.1 != d e.2) = q) := by
  unfold Feedback.equation AffineEquation.Holds
  cases q <;> cases h : d e.1 <;> cases k : d e.2 <;> simp [h,k] <;> decide

private theorem refuted_extension {s : XORSAT.System} {e : Edge} {q : Bool} {d : Nat → Bool}
    (bad : forbids s e q = true) (fit : s.Holds d) : ¬ (Feedback.equation q e).Holds d := by
  intro satisfies
  have yes : XORSAT.solve (Feedback.equation q e :: s) = true := (XORSAT.solve_eq_true_iff _).mpr
    ⟨d,fun c hc => (List.mem_cons.mp hc).elim (fun h => h.symm ▸ satisfies) (fit c)⟩
  simp [forbids,yes] at bad

theorem flags_odd_sound {p : Pattern} {f : Nat → Hue} {h : Hue}
    (fit : Proper (erase p) f) (supports : ∀ e ∈ table p,allows f e h) {e : Edge}
    (uLive : e.1 ∈ (erase p).1) (vLive : e.2 ∈ (erase p).1)
    (marked : (flags p (build (binary p)) e).1 = true) : f e.1 ≠ f e.2 := by
  have cases := Bool.or_eq_true_iff.mp marked
  rcases cases with old | implies
  · exact fit _ uLive _ vLive old
  · obtain ⟨sameHueImpossible,test⟩ := Bool.and_eq_true_iff.mp implies
    intro equal
    let z := membership f h
    have sat : (binary p).eval z = true := binary_valid fit supports
    have zEqual : z e.1 = z e.2 := congrArg (fun a : Hue => decide (a = h)) equal
    cases u : z e.1 with
    | true =>
      have outside : z e.2 = false := consequence sat sameHueImpossible u
      exact Bool.false_ne_true (outside.symm.trans (zEqual.symm.trans u))
    | false =>
      have v : z e.2 = false := zEqual.symm.trans u
      rcases Bool.or_eq_true_iff.mp test with impossible | conflict
      · have inside : z e.2 = true := consequence sat impossible u
        exact Bool.false_ne_true (v.symm.trans inside)
      · let d := remainingBit h ∘ f
        have works := parity_model sat (source_signs fit supports) u v
        have wrong := refuted_extension conflict works
        apply wrong
        exact (equation_if ..).mpr (bne_eq_false_iff_eq.mpr (congrArg (remainingBit h) equal))

theorem flags_even_sound {p : Pattern} {f : Nat → Hue} {h : Hue}
    (fit : Proper (erase p) f) (supports : ∀ e ∈ table p,allows f e h) {e : Edge}
    (marked : (flags p (build (binary p)) e).2 = true) : allows f e h := by
  rcases Bool.or_eq_true_iff.mp marked with old | conflict
  · rcases Bool.or_eq_true_iff.mp old with prior | either
    · rcases adjacent_iff.mp prior with ahead | back
      · exact supports e ahead
      · rcases supports (e.2,e.1) back with eq | u | v
        · exact .inl eq.symm
        · exact .inr (.inr u)
        · exact .inr (.inl v)
    · let z := membership f h
      have sat : (binary p).eval z = true := binary_valid fit supports
      cases a : z e.1 with
      | true => exact .inr (.inl (of_decide_eq_true a).symm)
      | false => exact .inr (.inr (of_decide_eq_true (consequence sat either a)).symm)
  · let z := membership f h
    cases a : z e.1 with
    | true => exact .inr (.inl (of_decide_eq_true a).symm)
    | false =>
      cases b : z e.2 with
      | true => exact .inr (.inr (of_decide_eq_true b).symm)
      | false =>
        have sat : (binary p).eval z = true := binary_valid fit supports
        have someModel := parity_model sat (source_signs fit supports) a b
        have wrong := refuted_extension conflict someModel
        refine .inl ((different_tints h _ _ (of_decide_eq_false a) (of_decide_eq_false b)).mp ?_)
        by_contra unequal
        exact wrong ((equation_if ..).mpr (bne_iff_ne.mpr unequal))

theorem oddList_exact (p : Pattern) (o : Oracle) (e : Edge) :
    e ∈ oddList (rows p o) ↔ e ∈ PairQuotient.pool (erase p).1 ∧ (flags p o e).1 = true := by
  constructor
  · intro used
    obtain ⟨r,haveRow,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,marked⟩ := List.mem_filter.mp haveRow
    obtain ⟨e,ee,rfl⟩ := List.mem_map.mp listed
    exact ⟨ee,marked⟩
  · intro h
    exact List.mem_map.mpr ⟨(e,flags p o e),List.mem_filter.mpr ⟨List.mem_map_of_mem h.1,h.2⟩,rfl⟩

theorem evenList_exact (p : Pattern) (o : Oracle) (e : Edge) :
    e ∈ evenList (rows p o) ↔ e ∈ PairQuotient.pool (erase p).1 ∧ (flags p o e).2 = true := by
  constructor
  · intro used
    obtain ⟨r,haveRow,rfl⟩ := List.mem_map.mp used
    obtain ⟨listed,marked⟩ := List.mem_filter.mp haveRow
    obtain ⟨e,ee,rfl⟩ := List.mem_map.mp listed
    exact ⟨ee,marked⟩
  · intro h
    exact List.mem_map.mpr ⟨(e,flags p o e),List.mem_filter.mpr ⟨List.mem_map_of_mem h.1,h.2⟩,rfl⟩

theorem learned_odd_extends {p : Pattern} {u v : Nat} (hu : u ∈ (erase p).1) (hv : v ∈ (erase p).1)
    (edge : adjacent (erase p) u v = true) : adjacent (learned p).1 u v = true := by
  apply adjacent_iff.mpr
  rcases le_total u v with le | le
  · exact .inl ((oddList_exact ..).mpr ⟨PairQuotient.mem_pool.mpr ⟨hu,hv,le⟩,
      Bool.or_eq_true_iff.mpr (.inl edge)⟩)
  · exact .inr ((oddList_exact ..).mpr ⟨PairQuotient.mem_pool.mpr ⟨hv,hu,le⟩,
      Bool.or_eq_true_iff.mpr (.inl ((adjacent_symm ..).trans edge))⟩)

theorem learned_even_extends {p : Pattern} {e : Edge} (used : e ∈ table p) :
    adjacent (equality (learned p)) e.1 e.2 = true := by
  obtain ⟨hu,hv⟩ := table_names used
  have pool := PairQuotient.mem_pool.mpr ⟨hu,hv,(table_ordered used).le⟩
  have old : adjacent (equality (readBoundary p)) e.1 e.2 = true := adjacent_iff.mpr (.inl used)
  exact adjacent_iff.mpr (.inl ((evenList_exact ..).mpr ⟨pool,Bool.or_eq_true_iff.mpr
    (.inl (Bool.or_eq_true_iff.mpr (.inl old)))⟩))

theorem learned_odd_valid {p : Pattern} {f : Nat → Hue} {h : Hue} (fit : Proper (erase p) f)
    (supports : ∀ e ∈ table p,allows f e h) : Proper (learned p).1 f := by
  have forward (u v : Nat) (hit : (u,v) ∈ (learned p).1.2) : f u ≠ f v := by
    obtain ⟨inPool,marked⟩ := (oddList_exact p (build (binary p)) (u,v)).mp hit
    obtain ⟨first,last,_⟩ := PairQuotient.mem_pool.mp inPool
    exact flags_odd_sound fit supports first last marked
  intro u _ v _ edge
  rcases adjacent_iff.mp edge with direct | reverse
  · exact forward _ _ direct
  · exact (forward _ _ reverse).symm

theorem learned_even_valid {p : Pattern} {f : Nat → Hue} {h : Hue} (fit : Proper (erase p) f)
    (supports : ∀ e ∈ table p,allows f e h) : ∀ e ∈ (learned p).2,allows f e h := by
  intro e used
  exact flags_even_sound fit supports ((evenList_exact p (build (binary p)) e).mp used).2

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign
