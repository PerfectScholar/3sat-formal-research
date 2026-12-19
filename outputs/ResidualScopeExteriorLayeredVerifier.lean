import ResidualScopeExteriorLayeredNative
import ResidualScopeExteriorBranchNative

/-! For a binary fiber, its exterior assignment is a polynomially checkable certificate of failure. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Layered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Q := encQuery
private abbrev W := encPair Q encBits

def shapeCheck (q : Polarity.Query) : Bool :=
  (widthCheck q.1 && q.2.all q.1.distinctVars.contains) && Polarity.binaryInside q.1 q.2

theorem shapeCheck_exact (q : Polarity.Query) : shapeCheck q = true ↔ Shape q := by
  rw [shapeCheck,Bool.and_eq_true,Bool.and_eq_true,widthCheck_exact,List.all_eq_true]
  simp only [Shape,List.contains_iff_mem,and_assoc]
  rfl

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck Q B := by
  let ctx := fst Q N
  let vars := (CNF.computableInPolyTime_distinctVars N).comp ctx.fst'
  have occurs := contains vars (snd Q N)
  have live : ComputableInPolyTime (fun q : Polarity.Query => q.2.all q.1.distinctVars.contains) Q B :=
    allWithInput (test := fun (q : Polarity.Query) v => q.1.distinctVars.contains v) (snd C K) occurs
  exact bool_and' (bool_and' (widthCheck_poly.comp (fst C K)) live) Polarity.binaryInside_poly

def witness (p : Polarity.Query × List Bool) : List Nat := paint p.1.1.distinctVars p.2

def verify (p : Polarity.Query × List Bool) : Bool :=
  shapeCheck p.1 && !TwoSAT.solve (Polarity.fiber p.1.1 p.1.2 (witness p).contains)

private theorem binary_reject {q : Polarity.Query} (narrow : Polarity.binaryInside q.1 q.2 = true)
    (a : Nat → Bool) : (!TwoSAT.solve (Polarity.fiber q.1 q.2 a)) = true ↔ Fails q.1 q.2 a := by
  constructor
  · intro rejected x
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have sat := (Polarity.fiber_check narrow a).mpr ⟨x,yes⟩
    simp [sat] at rejected
  · intro fail
    cases h : TwoSAT.solve (Polarity.fiber q.1 q.2 a)
    · rfl
    · obtain ⟨x,yes⟩ := (Polarity.fiber_check narrow a).mp h
      rw [fail x] at yes
      contradiction

theorem verify_exact (p : Polarity.Query × List Bool) : verify p = true ↔
    Shape p.1 ∧ Fails p.1.1 p.1.2 (witness p).contains := by
  rw [verify,Bool.and_eq_true,shapeCheck_exact]
  exact and_congr_right (fun sh => binary_reject sh.2.2 _)

theorem verify_poly : ComputableInPolyTime verify W B := by
  let vars := (CNF.computableInPolyTime_distinctVars N).comp (fst Q encBits).fst'
  have names : ComputableInPolyTime witness W K := paint_poly.comp (vars.prod (snd Q encBits))
  let queryWithWitness := (fst Q encBits).prod names
  let fiber := Polarity.fiber_poly.comp queryWithWitness
  exact bool_and' (shapeCheck_poly.comp (fst Q encBits))
    (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp fiber))

private theorem paint_padding (vs : List Nat) (a : Nat → Bool) (pad : List Bool) :
    paint vs (vs.map a ++ pad) = vs.filter a := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases h : a v <;> simp [paint,h] at ih ⊢
    · exact ih
    · rw [ih]

theorem verifies_failure : IsVerifier encQuery Polynomial.X verify Failure := by
  apply IsVerifier.of_padding
  · intro q w _ accepted
    obtain ⟨shape,fail⟩ := (verify_exact (q,w)).mp accepted
    exact ⟨shape,(witness (q,w)).contains,fail⟩
  · intro q h
    obtain ⟨shape,a,fail⟩ := h
    let bits := q.1.distinctVars.map a
    refine ⟨bits,?_,fun pad => ?_⟩
    · rw [Polynomial.eval_X,show bits.length = q.1.distinctVars.length by simp [bits],CNF.length_distinctVars]
      apply ((q.1.numVars_le_length_vars).trans (SAT.length_vars_le q.1)).trans
      change (encCNF q.1).length ≤ (encPair encCNF (encList encNat) q).length
      rw [length_encPair]
      omega
    · apply (verify_exact _).mpr
      refine ⟨shape,?_⟩
      intro x
      have asList : witness (q,bits ++ List.replicate pad false) = q.1.distinctVars.filter a :=
        paint_padding q.1.distinctVars a _
      rw [asList]
      calc
        _ = q.1.eval (blend q.2 x a) := by
          apply CNF.eval_congr
          intro v live
          have using_ : v ∈ q.1.distinctVars := CNF.mem_distinctVars.mpr live
          simp [blend,using_]
        _ = false := fail x

theorem failure_npComplete : NPComplete encQuery Failure :=
  ⟨mem_NP.mpr ⟨_,_,verify_poly,verifies_failure⟩,failure_npHard⟩

theorem failure_compl_coNPComplete : coNPComplete encQuery Failureᶜ := failure_npComplete.compl

theorem complement_on_shape {q : Polarity.Query} (shape : Shape q) :
    q ∈ Failureᶜ ↔ Universal q.1 q.2 := by
  classical
  change (¬ (Shape q ∧ ∃ a, Fails q.1 q.2 a)) ↔ Universal q.1 q.2
  constructor
  · intro no a
    by_contra! none
    exact no ⟨shape,a,fun x => Bool.eq_false_of_not_eq_true (none x)⟩
  · rintro all ⟨_,a,bad⟩
    obtain ⟨x,yes⟩ := all a
    rw [bad x] at yes
    contradiction

end CanonicalResidual.PinSummary.ExteriorScope.Layered
