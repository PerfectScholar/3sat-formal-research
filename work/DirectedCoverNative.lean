import ResidualBijectionBarrier
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! A machine-checked polynomial preprocessing reduction from arbitrary
    CNF-UNSAT to exact directed representative recognition on two
    satisfiable 3-CNF residuals of one selector. -/

namespace DirectedCoverNative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def shift (v : Nat) : Nat := v + 2

def shiftClause (c : Clause Nat) : Clause Nat :=
  (0, false) :: (1, true) :: Clause.relabel shift c

def guarded (f : CNF Nat) : CNF Nat := f.map shiftClause

def base (f : CNF Nat) : CNF Nat := toThreeSAT (guarded f)

def branch (f : CNF Nat) (right : Bool) : CNF Nat :=
  base f ++ [[(if right then 2 else 0, true)]]

def query (f : CNF Nat) : CNF Nat × CNF Nat := (branch f false, branch f true)

def root (f : CNF Nat) : CNF (Fin 1 ⊕ Nat) :=
  (base f).relabel Sum.inr ++
    [[(.inl 0, true), (.inr 0, true)], [(.inl 0, false), (.inr 2, true)]]

theorem restriction_eq (f : CNF Nat) (choice : Bool) :
    (root f).filterMap (ResidualBijectionBarrier.restrictClause (fun _ => choice)) =
      branch f choice := by
  rw [root, List.filterMap_append, ResidualBijectionBarrier.restrict_relabel]
  cases choice <;> simp [ResidualBijectionBarrier.restrictClause, branch]

private theorem guard_eval (f : CNF Nat) (a : Nat → Bool) :
    (guarded f).eval a = true ↔ ((!a 0) || a 1) = true ∨ f.eval (a ∘ shift) = true := by
  rw [guarded, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff (a ∘ shift) f]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;>
    simp [shiftClause, Clause.eval_relabel, h₀, h₁]

private def plant (left right : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => left
  | 1 => right
  | i + 2 => a i

private theorem guarded_project (f : CNF Nat) (a : Nat → Bool)
    (sat : (base f).eval a = true) : (guarded f).eval (fun k => a (2 * k)) = true := by
  rw [base, toThreeSAT, CNF.eval_relabel] at sat
  exact CNF.eval_comp_inl_of_eval_to3CNF sat

private theorem guarded_lift (f : CNF Nat) (a : Nat → Bool)
    (sat : (guarded f).eval a = true) :
    ∃ b : Nat → Bool, (base f).eval b = true ∧ b 0 = a 0 ∧ b 2 = a 1 := by
  let extended := (guarded f).to3CNFAssignment a
  let b := Function.extend splitVarToNat extended (fun _ => false)
  have values : b ∘ splitVarToNat = extended := Function.extend_comp splitVarToNat_injective _ _
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [base, toThreeSAT, CNF.eval_relabel, values]
    exact CNF.eval_to3CNF_to3CNFAssignment sat
  · exact congrFun values (.inl 0)
  · exact congrFun values (.inl 1)

private theorem branch_eval (f : CNF Nat) (choice : Bool) (a : Nat → Bool) :
    (branch f choice).eval a = true ↔ (base f).eval a = true ∧ a (if choice then 2 else 0) = true := by
  simp [branch]

private theorem lift_choices (f : CNF Nat) (left right : Bool) (a : Nat → Bool)
    (available : ((!left) || right) = true ∨ f.eval a = true) :
    ∃ b : Nat → Bool, (base f).eval b = true ∧ b 0 = left ∧ b 2 = right :=
  guarded_lift f (plant left right a) ((guard_eval _ _).mpr available)

def Covers (query : CNF Nat × CNF Nat) : Prop :=
  ∃ choice : Bool, ∀ a : Nat → Bool, (query.1.eval a = true ∨ query.2.eval a = true) →
    (if choice then query.2 else query.1).eval a = true

theorem query_covers_iff_unsat (f : CNF Nat) : Covers (query f) ↔ ¬f.Satisfiable := by
  constructor
  · rintro ⟨choice, covers⟩
    cases choice with
    | false =>
      obtain ⟨a, common, left, right⟩ := lift_choices f false true (fun _ => false) (Or.inl rfl)
      have rightSat := (branch_eval f true a).mpr ⟨common, right⟩
      have reduced : (branch f false).eval a = true := covers a (Or.inr rightSat)
      exact False.elim (Bool.false_ne_true (left.symm.trans ((branch_eval f false a).mp reduced).2))
    | true =>
      rintro ⟨witness, sat⟩
      obtain ⟨a, common, left, right⟩ := lift_choices f true false witness (Or.inr sat)
      have leftSat := (branch_eval f false a).mpr ⟨common, left⟩
      have reduced : (branch f true).eval a = true := covers a (Or.inl leftSat)
      exact Bool.false_ne_true (right.symm.trans ((branch_eval f true a).mp reduced).2)
  · intro unsat
    refine ⟨true, fun a h => ?_⟩
    change (branch f false).eval a = true ∨ (branch f true).eval a = true at h
    change (branch f true).eval a = true
    rcases h with leftSat | rightSat
    · obtain ⟨common, left⟩ := (branch_eval f false a).mp leftSat
      apply (branch_eval f true a).mpr
      refine ⟨common, ?_⟩
      change a 2 = true
      cases h₂ : a 2
      · have got := (guard_eval f _).mp (guarded_project f a common)
        change a 0 = true at left
        simp [left, h₂] at got
        exact False.elim (unsat ⟨_, got⟩)
      · rfl
    · exact rightSat

theorem branch_is_satisfiable (f : CNF Nat) (choice : Bool) : (branch f choice).Satisfiable := by
  obtain ⟨a, common, left, right⟩ := lift_choices f true true (fun _ => false) (Or.inl rfl)
  exact ⟨a, (branch_eval f choice a).mpr ⟨common, by cases choice <;> assumption⟩⟩

theorem branch_width (f : CNF Nat) (choice : Bool) :
    ResidualThresholdCNF.WidthThree (branch f choice) := by
  intro c member
  rcases List.mem_append.mp member with core | unit
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp core
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF hd
  · obtain rfl := List.mem_singleton.mp unit
    simp

private theorem shiftPolynomial : ComputableInPolyTime shift encNat encNat := by
  unfold shift
  fun_prop

private theorem guardedPolynomial : ComputableInPolyTime guarded encCNF encCNF := by
  let encLit := encPair encNat encBool
  let encCl := encClause encNat
  have relabel : ComputableInPolyTime (Clause.relabel shift) encCl encCl :=
    Clause.computableInPolyTime_relabel shiftPolynomial
  have addRight : ComputableInPolyTime (fun c : Clause Nat => (1, true) :: c) encCl encCl :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, true) (encOut := encLit))
      (ComputableInPolyTime.id' (encIn := encCl))
  have addLeft : ComputableInPolyTime (fun c : Clause Nat => (0, false) :: c) encCl encCl :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const (0, false) (encOut := encLit))
      (ComputableInPolyTime.id' (encIn := encCl))
  exact ComputableInPolyTime.map (addLeft.comp (addRight.comp relabel))

theorem queryPolynomial : ComputableInPolyTime query encCNF (encPair encCNF encCNF) := by
  have basePoly : ComputableInPolyTime base encCNF encCNF :=
    computableInPolyTime_toThreeSAT.comp guardedPolynomial
  have side (choice : Bool) : ComputableInPolyTime (fun f => branch f choice) encCNF encCNF :=
    ComputableInPolyTime.listAppend' basePoly (ComputableInPolyTime.const [[(if choice then 2 else 0, true)]])
  exact (side false).pair (side true)

abbrev FormulaPair := CNF Nat × CNF Nat
abbrev encFormulaPair := encPair encCNF encCNF

def coverLanguage : Set FormulaPair := {q | Covers q}

theorem unsat_reduces_to_cover : PolyTimeReducible encCNF encFormulaPair UNSAT coverLanguage :=
  ⟨query, queryPolynomial, fun f => mem_UNSAT.trans (query_covers_iff_unsat f).symm⟩

theorem cover_coNPHard : coNPHard encFormulaPair coverLanguage :=
  CookLevin.UNSAT_coNPComplete.2.trans unsat_reduces_to_cover

theorem not_covers_iff (q : FormulaPair) :
    ¬Covers q ↔
      (∃ a, q.1.eval a = true ∧ q.2.eval a = false) ∧
      (∃ b, q.2.eval b = true ∧ q.1.eval b = false) := by
  classical
  constructor
  · intro fails
    constructor
    · by_contra no
      apply fails
      refine ⟨true, fun a accepts => ?_⟩
      cases h : q.2.eval a with
      | false => exact False.elim (no ⟨a, accepts.resolve_right (by simp [h]), h⟩)
      | true => exact h
    · by_contra no
      apply fails
      refine ⟨false, fun a accepts => ?_⟩
      cases h : q.1.eval a with
      | false => exact False.elim (no ⟨a, accepts.resolve_left (by simp [h]), h⟩)
      | true => exact h
  · rintro ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩ ⟨selection, covers⟩
    cases selection with
    | false => exact Bool.false_ne_true (hnb.symm.trans (covers b (Or.inr hb)))
    | true => exact Bool.false_ne_true (hna.symm.trans (covers a (Or.inl ha)))

private abbrev CertificateInput := FormulaPair × List Bool
private abbrev encCertificate := encPair encFormulaPair encBits

private def joined (q : FormulaPair) : CNF Nat := q.1 ++ q.2

private def witnessWord (first : Bool) (input : CertificateInput) : List Bool :=
  let size := (joined input.1).vars.length
  if first then input.2.take size else input.2.drop size

private def witnessAssignment (first : Bool) (input : CertificateInput) (v : Nat) : Bool :=
  SAT.assignment (joined input.1) (witnessWord first input) v

def refutationVerifier (input : CertificateInput) : Bool :=
  (input.1.1.eval (witnessAssignment true input) && !input.1.2.eval (witnessAssignment true input)) &&
    (input.1.2.eval (witnessAssignment false input) && !input.1.1.eval (witnessAssignment false input))

private theorem witnessWordPolynomial (first : Bool) :
    ComputableInPolyTime (witnessWord first) encCertificate encBits := by
  have length : ComputableInPolyTime (fun (a : CertificateInput) => (joined a.1).vars.length)
      encCertificate encUnary := by
    unfold joined
    fun_prop
  cases first with
  | false => exact ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) length
  | true => exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) length

private theorem witnessAssignmentPolynomial (first : Bool) :
    ComputableInPolyTime (fun p : CertificateInput × Nat => witnessAssignment first p.1 p.2)
      (encPair encCertificate encNat) encBool := by
  have common : ComputableInPolyTime (fun a : CertificateInput => joined a.1)
      encCertificate encCNF := by unfold joined; fun_prop
  have withWord : ComputableInPolyTime (fun a : CertificateInput => (joined a.1, witnessWord first a))
      encCertificate (encPair encCNF encBits) := common.pair (witnessWordPolynomial first)
  exact SAT.computableInPolyTime_assignment.comp
    ((withWord.comp (ComputableInPolyTime.fst encCertificate encNat)).pair
      (ComputableInPolyTime.snd encCertificate encNat))

theorem verifierPolynomial : ComputableInPolyTime refutationVerifier encCertificate encBool := by
  have left : ComputableInPolyTime (fun p : CertificateInput => p.1.1) encCertificate encCNF := by
    fun_prop
  have right : ComputableInPolyTime (fun p : CertificateInput => p.1.2) encCertificate encCNF := by
    fun_prop
  have leftTrue := CNF.computableInPolyTime_eval left (witnessAssignmentPolynomial true)
  have rightTrue := CNF.computableInPolyTime_eval right (witnessAssignmentPolynomial true)
  have leftFalse := CNF.computableInPolyTime_eval left (witnessAssignmentPolynomial false)
  have rightFalse := CNF.computableInPolyTime_eval right (witnessAssignmentPolynomial false)
  unfold refutationVerifier
  fun_prop

private theorem recordAgrees (q : FormulaPair) (a : Nat → Bool) (pad : List Bool) (s : Bool) :
    (if s then q.2 else q.1).eval (SAT.assignment (joined q) ((joined q).vars.map a ++ pad)) =
      (if s then q.2 else q.1).eval a := by
  apply CNF.eval_congr
  intro v h
  apply SAT.assignment_vars_map_append
  obtain ⟨clause, member, bit, appears⟩ := CNF.mem_vars.mp h
  refine CNF.mem_vars.mpr ⟨clause, ?_, bit, appears⟩
  cases s with
  | false => exact List.mem_append_left _ member
  | true => exact List.mem_append_right _ member

private theorem commonSize (q : FormulaPair) : (joined q).vars.length ≤ (encFormulaPair q).length := by
  have codes : (encCNF (joined q)).length ≤ (encFormulaPair q).length := by
    rw [length_encPair]
    change (encList (encClause encNat) (q.1 ++ q.2)).length ≤ _
    rw [encList_append, List.length_append]
    change (encCNF q.1).length + (encCNF q.2).length ≤ _
    omega
  exact (SAT.length_vars_le _).trans codes

private theorem verifiesComplement :
    IsVerifier encFormulaPair (Polynomial.C 2 * Polynomial.X) refutationVerifier coverLanguageᶜ := by
  apply IsVerifier.of_padding
  · intro q w _ accept
    change ¬Covers q
    apply (not_covers_iff q).mpr
    rcases (by simpa [refutationVerifier] using accept :
      (q.1.eval (witnessAssignment true (q, w)) = true ∧
        q.2.eval (witnessAssignment true (q, w)) = false) ∧
      (q.2.eval (witnessAssignment false (q, w)) = true ∧
        q.1.eval (witnessAssignment false (q, w)) = false)) with ⟨hx, hy⟩
    exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  · intro q fail
    change ¬Covers q at fail
    obtain ⟨⟨x, hx, hnx⟩, ⟨y, hy, hny⟩⟩ := (not_covers_iff q).mp fail
    let wx := (joined q).vars.map x
    let wy := (joined q).vars.map y
    have len : wx.length = (joined q).vars.length := List.length_map x
    refine ⟨wx ++ wy, ?_, fun pad => ?_⟩
    · rw [List.length_append, len, show wy.length = (joined q).vars.length from List.length_map y,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have size := commonSize q
      omega
    · unfold refutationVerifier witnessAssignment witnessWord
      simp only [ite_true, Bool.false_eq_true, ite_false]
      have takeFirst : ((wx ++ wy) ++ List.replicate pad false).take (joined q).vars.length = wx := by
        rw [← len, List.append_assoc, List.take_append_length]
      have dropFirst : ((wx ++ wy) ++ List.replicate pad false).drop (joined q).vars.length =
          wy ++ List.replicate pad false := by
        rw [← len, List.append_assoc, List.drop_append_length]
      simp only [takeFirst, dropFirst]
      have rx₀ := recordAgrees q x [] false
      have rx₁ := recordAgrees q x [] true
      have ry₀ := recordAgrees q y (List.replicate pad false) false
      have ry₁ := recordAgrees q y (List.replicate pad false) true
      simp only [List.append_nil, ite_true, Bool.false_eq_true, ite_false] at rx₀ rx₁ ry₀ ry₁
      rw [rx₀, rx₁, ry₀, ry₁, hx, hnx, hy, hny]
      rfl

theorem cover_coNPComplete : coNPComplete encFormulaPair coverLanguage :=
  ⟨mem_coNP.mpr (mem_NP.mpr ⟨_, _, verifierPolynomial, verifiesComplement⟩), cover_coNPHard⟩

/-- An exact polynomial-time recognizer, even with correctness promised only
    on the output pairs of this particular reduction, would put SAT in P. -/
theorem P_eq_NP_if_exact_recognizer (oracle : CNF Nat × CNF Nat → Bool)
    (native : ComputableInPolyTime oracle (encPair encCNF encCNF) encBool)
    (correct : ∀ f, oracle (query f) = true ↔ Covers (query f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let decideSAT (f : CNF Nat) := !(oracle (query f))
  have machine : ComputableInPolyTime decideSAT encCNF encBool :=
    ComputableInPolyTime.bool_not.comp (native.comp queryPolynomial)
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decideSAT, machine, fun f => ?_⟩
  rw [mem_SAT]
  have equivalent := (correct f).trans (query_covers_iff_unsat f)
  change f.Satisfiable ↔ !(oracle (query f)) = true
  cases h : oracle (query f) <;> simp [h] at equivalent ⊢ <;> tauto

end DirectedCoverNative

#print axioms DirectedCoverNative.restriction_eq
#print axioms DirectedCoverNative.query_covers_iff_unsat
#print axioms DirectedCoverNative.branch_is_satisfiable
#print axioms DirectedCoverNative.branch_width
#print axioms DirectedCoverNative.queryPolynomial
#print axioms DirectedCoverNative.cover_coNPComplete
#print axioms DirectedCoverNative.P_eq_NP_if_exact_recognizer
