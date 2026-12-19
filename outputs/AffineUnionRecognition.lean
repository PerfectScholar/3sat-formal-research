import AffinePeriodHardness

/-! A native complexity reduction for deciding whether a nonempty union of
    coordinate flats is itself one affine flat. Each list entry records
    the coordinates that falsify one ordinary clause. -/

namespace AffineUnionRecognition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def InCover (pieces : CNF Nat) (a : Nat → Bool) : Prop :=
  pieces.eval a = false

def xorThree (a b c : Nat → Bool) : Nat → Bool := fun i => (a i ^^ b i) ^^ c i

def Closed (pieces : CNF Nat) : Prop :=
  ∀ a b c, InCover pieces a → InCover pieces b → InCover pieces c →
    InCover pieces (xorThree a b c)

def shift (i : ℕ) := i + 2

def query (f : CNF Nat) : CNF Nat :=
  [[(0, true)], [(1, true)]] ++ (toThreeSAT f).relabel shift

private theorem splitSat (f : CNF Nat) : (toThreeSAT f).Satisfiable ↔ f.Satisfiable := by
  rw [toThreeSAT, CNF.satisfiable_relabel splitVarToNat_injective, CNF.satisfiable_to3CNF]

private theorem eval_query (f : CNF Nat) (a : Nat → Bool) :
    (query f).eval a = true ↔ a 0 = true ∧ a 1 = true ∧
      (toThreeSAT f).eval (a ∘ shift) = true := by
  simp [query, CNF.eval_relabel]

private def withFlags (x y : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => x
  | 1 => y
  | i + 2 => a i

private theorem cover_if_flag_false (f : CNF Nat) (a : Nat → Bool)
    (flag : a 0 = false ∨ a 1 = false) : InCover (query f) a := by
  unfold InCover
  cases h : (query f).eval a
  · rfl
  · obtain ⟨first, second, _⟩ := (eval_query f a).mp h
    rcases flag with flag | flag <;> simp_all

theorem query_nonempty (f : CNF Nat) : ∃ a, InCover (query f) a :=
  ⟨fun _ => false, cover_if_flag_false f _ (Or.inl rfl)⟩

theorem query_closed_iff_unsat (f : CNF Nat) : Closed (query f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro closed sat
    obtain ⟨a, model⟩ := (splitSat f).mpr sat
    have planted : (query f).eval (withFlags true true a) = true :=
      (eval_query f _).mpr ⟨rfl, rfl, model⟩
    have combined := closed (withFlags true false a) (withFlags false false a) (withFlags false true a)
      (cover_if_flag_false f _ (Or.inr rfl)) (cover_if_flag_false f _ (Or.inl rfl))
      (cover_if_flag_false f _ (Or.inl rfl))
    have same : xorThree (withFlags true false a) (withFlags false false a)
        (withFlags false true a) = withFlags true true a := by
      funext i
      rcases i with _ | _ | i
      · rfl
      · rfl
      · cases value : a i <;> simp [xorThree, withFlags, value]
    rw [same] at combined
    exact Bool.false_ne_true (combined.symm.trans planted)
  · intro unsat a b c _ _ _
    unfold InCover
    cases h : (query f).eval (xorThree a b c)
    · rfl
    · exact False.elim (unsat ((splitSat f).mp
        ⟨_, ((eval_query f _).mp h).2.2⟩))

theorem query_width (f : CNF Nat) : ResidualThresholdCNF.WidthThree (query f) := by
  intro c inside
  rcases List.mem_append.mp inside with flags | rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at flags
    rcases flags with rfl | rfl <;> decide
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp rest
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF he

theorem query_polynomial : ComputableInPolyTime query encCNF encCNF := by
  have shiftPoly : ComputableInPolyTime shift encNat encNat := by
    unfold shift
    fun_prop
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [[(0, true)], [(1, true)]])
    ((CNF.computableInPolyTime_relabel shiftPoly).comp computableInPolyTime_toThreeSAT)

def language : Set (CNF Nat) := {f | Closed f}

theorem closure_coNP_hard : coNPHard encCNF language := by
  have reduce : PolyTimeReducible encCNF encCNF UNSAT language :=
    ⟨query, query_polynomial, fun f => mem_UNSAT.trans (query_closed_iff_unsat f).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduce

end AffineUnionRecognition

#print axioms AffineUnionRecognition.query_nonempty
#print axioms AffineUnionRecognition.query_closed_iff_unsat
#print axioms AffineUnionRecognition.query_width
#print axioms AffineUnionRecognition.closure_coNP_hard
