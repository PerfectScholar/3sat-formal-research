import AffineRejectionGraph
import PolarityRejectionParityCNF
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF

/-! A linear-size 3-CNF whose rejected boundary is the AND graph. -/

namespace AffineRejectionGraph

open AffinePivotDefect (F₂ bit_cases)
open AffineUnionProjection AffineWitnessCoverLower Cslib.Logic.PL

inductive Signal where
  | left | right | reported | product | different

abbrev Variable (n : Nat) := Fin n × Signal

def andRows {V : Type} (left right out : V) : CNF V :=
  [[(left, false), (right, false), (out, true)],
    [(left, true), (out, false)], [(right, true), (out, false)]]

theorem andRows_exact {V : Type} (x : V → Bool) (left right out : V) :
    (andRows left right out).eval x = true ↔ x out = (x left && x right) := by
  cases hl : x left <;> cases hr : x right <;> cases ho : x out <;>
    simp [andRows, hl, hr, ho]

def gateRows {n : Nat} (i : Fin n) : CNF (Variable n) :=
  andRows (i, .left) (i, .right) (i, .product) ++
    PolarityProjection.xorRows (i, .product) (i, .reported) (i, .different)

def rawMismatch (n : Nat) : CNF (Variable n) :=
  ((List.finRange n).map fun i => ((i, .different), true)) ::
    (List.finRange n).flatMap gateRows

def mismatch3CNF (n : Nat) : CNF (Variable n ⊕ (Nat × Nat)) :=
  (rawMismatch n).to3CNF

theorem mismatch3CNF_width {n : Nat} {c : Clause (Variable n ⊕ (Nat × Nat))}
    (present : c ∈ mismatch3CNF n) : c.length ≤ 3 :=
  CNF.length_le_three_of_mem_to3CNF present

theorem mismatch3CNF_count (n : Nat) :
    (mismatch3CNF n).length = max 1 (n - 2) + 7 * n := by
  have blockCount (l : List (Fin n)) :
      (l.flatMap (fun _ => ([1, 1, 1, 1, 1, 1, 1] : List Nat))).sum = l.length * 7 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp [ih, Nat.add_mul]
      omega
  rw [mismatch3CNF, CNF.length_to3CNF]
  simp [rawMismatch, gateRows, andRows, PolarityProjection.xorRows, List.map_flatMap,
    blockCount, Nat.mul_comm]

theorem mismatch3CNF_linear (n : Nat) : (mismatch3CNF n).length ≤ 8 * n + 1 := by
  rw [mismatch3CNF_count]
  have bound : max 1 (n - 2) ≤ n + 1 := max_le (by omega) (by omega)
  omega

private theorem raw_local {n : Nat} (a : Variable n → Bool) :
    (rawMismatch n).eval a = true ↔
      (∃ i, a (i, .different) = true) ∧
      ∀ i, a (i, .product) = (a (i, .left) && a (i, .right)) ∧
        a (i, .different) = Bool.xor (a (i, .product)) (a (i, .reported)) := by
  rw [rawMismatch, CNF.eval_cons, Bool.and_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨someClause, gates⟩
    obtain ⟨lit, listed, holds⟩ := (Clause.eval_eq_true_iff _ _).mp someClause
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp listed
    refine ⟨⟨i, holds⟩, fun j => ?_⟩
    simpa [gateRows, Bool.and_eq_true_iff, andRows_exact, PolarityProjection.xorRows_exact]
      using gates j (List.mem_finRange j)
  · rintro ⟨⟨i, bad⟩, gates⟩
    refine ⟨(Clause.eval_eq_true_iff _ _).mpr ⟨_, List.mem_map.mpr
      ⟨i, List.mem_finRange i, rfl⟩, bad⟩, fun j _ => ?_⟩
    simpa [gateRows, Bool.and_eq_true_iff, andRows_exact, PolarityProjection.xorRows_exact]
      using gates j

def readBit (x : F₂) : Bool := decide (x = 1)

private theorem readBit_injective : Function.Injective readBit := by
  intro a b
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    rw [ha, hb] <;> decide

private theorem readBit_mul (a b : F₂) : readBit (a * b) = (readBit a && readBit b) := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    rw [ha, hb] <;> decide

private theorem different_iff (a b : Bool) : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

def Matches {n : Nat} (a : Variable n → Bool) (p : Ambient n) : Prop :=
  ∀ i, a (i, .left) = readBit (p.1 i).1 ∧ a (i, .right) = readBit (p.1 i).2 ∧
    a (i, .reported) = readBit (p.2 i)

private def fill {n : Nat} (p : Ambient n) : Variable n → Bool
  | (i, .left) => readBit (p.1 i).1
  | (i, .right) => readBit (p.1 i).2
  | (i, .reported) => readBit (p.2 i)
  | (i, .product) => readBit (andOutput p.1 i)
  | (i, .different) => Bool.xor (readBit (andOutput p.1 i)) (readBit (p.2 i))

private theorem raw_projection {n : Nat} (p : Ambient n) :
    (∃ a, Matches a p ∧ (rawMismatch n).eval a = true) ↔ ¬ Graph p := by
  constructor
  · rintro ⟨a, consistent, holds⟩ equal
    obtain ⟨⟨i, different⟩, rows⟩ := (raw_local a).mp holds
    obtain ⟨left, right, reported⟩ := consistent i
    have yes : a (i, .product) = readBit (andOutput p.1 i) := by
      rw [(rows i).1, left, right]
      exact (readBit_mul _ _).symm
    have bad := (rows i).2
    rw [different, yes, reported] at bad
    have same : p.2 i = andOutput p.1 i := congrFun equal i
    rw [same] at bad
    exact ((different_iff _ _).mp bad.symm) rfl
  · intro different
    have existsAt : ∃ i, p.2 i ≠ andOutput p.1 i := by
      by_contra no
      push Not at no
      exact different (funext no)
    obtain ⟨i, differentAt⟩ := existsAt
    refine ⟨fill p, fun _ => ⟨rfl, rfl, rfl⟩, (raw_local _).mpr ⟨⟨i, ?_⟩, ?_⟩⟩
    · apply (different_iff _ _).mpr
      exact fun equal => differentAt (readBit_injective equal.symm)
    · intro j
      exact ⟨readBit_mul _ _, rfl⟩

def ExtendsMismatch {n : Nat} (p : Ambient n) : Prop :=
  ∃ a, Matches (a ∘ Sum.inl) p ∧ (mismatch3CNF n).eval a = true

theorem mismatch3CNF_projection {n : Nat} (p : Ambient n) : ExtendsMismatch p ↔ ¬ Graph p := by
  rw [← raw_projection p]
  constructor
  · rintro ⟨a, fixed, holds⟩
    exact ⟨a ∘ Sum.inl, fixed, CNF.eval_comp_inl_of_eval_to3CNF holds⟩
  · rintro ⟨b, fixed, holds⟩
    exact ⟨CNF.to3CNFAssignment _ b, fixed, CNF.eval_to3CNF_to3CNFAssignment holds⟩

theorem mismatch_rejection_cover_lower {n : Nat} (pieces : List (Flat (Ambient n)))
    (exactCover : ∀ p, ¬ ExtendsMismatch p ↔ ∃ tile ∈ pieces, tile.Has p) :
    2 ^ n ≤ pieces.length := by
  apply graph_cover_lower pieces
  intro p
  simpa only [mismatch3CNF_projection, not_not] using exactCover p

theorem mismatch_rejection_cover_attains (n : Nat) :
    ∃ pieces : List (Flat (Ambient n)), pieces.length = 2 ^ n ∧
      ∀ p, ¬ ExtendsMismatch p ↔ ∃ tile ∈ pieces, tile.Has p := by
  obtain ⟨pieces, size, exactCover⟩ := graph_cover_attains n
  refine ⟨pieces, size, fun p => ?_⟩
  simpa only [mismatch3CNF_projection, not_not] using exactCover p

end AffineRejectionGraph

#print axioms AffineRejectionGraph.mismatch3CNF_count
#print axioms AffineRejectionGraph.mismatch3CNF_linear
#print axioms AffineRejectionGraph.mismatch3CNF_width
#print axioms AffineRejectionGraph.mismatch3CNF_projection
#print axioms AffineRejectionGraph.mismatch_rejection_cover_lower
#print axioms AffineRejectionGraph.mismatch_rejection_cover_attains
