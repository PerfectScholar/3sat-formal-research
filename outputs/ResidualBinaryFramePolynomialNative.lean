import ResidualBinaryFrameParity
import ResidualUniqueAutarky

namespace CanonicalResidual.BinaryFrameMonomials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope

abbrev encNames := encList encNat
abbrev encPolynomial := encList encNames
abbrev encModel := encPair (encPair encCNF encNames) encNames
abbrev encContext := encPair (encPair (encPair encCNF GuardImplicationTable.encOracle) encNames) encNames
abbrev encTermsInput := encPair (encPair encCNF encNames) encPolynomial

private abbrev N := encNames
private abbrev P := encPolynomial
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encContext

theorem center_poly : ComputableInPolyTime center encCNF N :=
  (map (fst encNat encBool)).comp
    ((filter (snd encNat encBool)).comp TwoSAT.computableInPolyTime_chosenLiterals)

theorem frameEval_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × List Nat => p.1.1.eval (flip p.1.2 p.2.contains)) encModel encBool := by
  let J := encPair encModel R
  let clause := snd encModel R
  let context := fst J L
  let lit := snd J L
  let name := lit.fst'
  have low := contains (encA := encNat) context.fst'.fst'.snd' name
  have high := contains (encA := encNat) context.fst'.snd' name
  have a := bool_xor.comp (low.prod high)
  have check : ComputableInPolyTime (fun p : (((CNF Nat × List Nat) × List Nat) × Clause Nat) ×
      Literal Nat => p.2.eval (flip p.1.1.1.2 p.1.1.2.contains)) (encPair J L) encBool :=
    (beq a lit.snd').of_enc_eq fun p => by simp [flip,Literal.eval,Bool.add_eq_xor]
  have row := anyWithInput
    (test := fun (p : ((CNF Nat × List Nat) × List Nat) × Clause Nat) (l : Literal Nat) =>
      l.eval (flip p.1.1.2 p.1.2.contains))
    clause check
  exact allWithInput (test := fun (p : (CNF Nat × List Nat) × List Nat) (r : Clause Nat) =>
      r.eval (flip p.1.2 p.2.contains))
    (fst (encPair encCNF N) N).fst' row

set_option maxHeartbeats 1500000 in
theorem closure_poly : ComputableInPolyTime (fun p : Context × Monomial => closure p.1 p.2)
    (encPair C N) N := by
  let A := encPair C N
  let J := encPair A encNat
  let args := fst J encNat
  let base := args.fst'.fst'.fst'.snd'
  let oracle := args.fst'.fst'.fst'.fst'.snd'
  let seed := snd J encNat
  let dest := args.snd'
  let l := seed.prod (bool_not.comp (contains (encA := encNat) base seed))
  let r := dest.prod (bool_not.comp (contains (encA := encNat) base dest))
  have reach := GuardImplicationTable.precedes_poly.comp (oracle.prod (l.prod r))
  have hit := anyWithInput
    (test := fun (p : (Context × Monomial) × Nat) u =>
      GuardImplicationTable.precedes p.1.1.1.1.2 (bit p.1.1.1.2 u) (bit p.1.1.1.2 p.2))
    (fst A encNat).snd' reach
  exact filterWithInput (test := fun (p : Context × Monomial) v =>
    p.2.any fun u => GuardImplicationTable.precedes p.1.1.1.2 (bit p.1.1.2 u) (bit p.1.1.2 v))
    (fst C N).snd' hit

private theorem key_poly : ComputableInPolyTime (fun p : Context × Monomial => key p.1 p.2)
    (encPair C N) (encOption N) := by
  let source := fst C N
  let prepared := (source.fst'.fst'.fst'.prod source.fst'.snd').prod closure_poly
  exact ((frameEval_poly.ite ((optionSome N).comp (snd (encPair encCNF N) N)) (const none)).comp prepared)

theorem keys_poly : ComputableInPolyTime (fun p : Context × Polynomial => keys p.1 p.2)
    (encPair C P) P := by
  let O := encOption N
  have singleton : ComputableInPolyTime (Option.toList (α := List Nat)) O P :=
    (optionElimWithInput (body := fun (_ : Option (List Nat)) a => [a])
      (id' (encIn := O)) (const []) (cons' (snd O N) (const []))).of_enc_eq
      (fun q => by cases q <;> rfl)
  have mapped := flatMapWithInput (f := fun (p : Context × Polynomial) m => (key p.1 m).toList)
    (snd C P) (singleton.comp (key_poly.comp ((fst (encPair C P) N).fst'.prod (snd (encPair C P) N))))
  exact mapped.of_enc_eq (fun p => by
    rcases p with ⟨c,ps⟩
    change P (keys c ps) = P (ps.flatMap (fun m => (key c m).toList))
    apply congrArg P
    induction ps with
    | nil => rfl
    | cons m rest ih =>
      unfold keys at ih ⊢
      rw [List.flatMap_cons,List.filterMap_cons,ih]
      cases key c m <;> rfl)

private theorem odd_poly : ComputableInPolyTime (fun p : Polynomial × Monomial => odd p.1 p.2)
    (encPair P N) encBool := by
  let input := encPair P N
  have hits := mapToBitsWithInput (f := fun (p : Polynomial × Monomial) m => decide (m = p.2))
    (fst P N) (decide_eq' (snd input N) (fst input N).snd')
  exact XORSAT.computableInPolyTime_sum.comp hits

theorem normalize_poly : ComputableInPolyTime normalize P P :=
  filterWithInput (test := fun (p : Polynomial) m => odd p m) (AutarkyProfile.dedup_poly N) odd_poly

set_option maxHeartbeats 1500000 in
theorem hasTerm_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × Polynomial => hasTerm p.1.1 p.1.2 p.2)
    encTermsInput encBool := by
  let f := (fst (encPair encCNF N) P).fst'
  let base := (fst (encPair encCNF N) P).snd'
  let ps := snd (encPair encCNF N) P
  have flatten : ComputableInPolyTime List.flatten P N :=
    (flatMapWithInput (f := fun (_ : Polynomial) m => m) id' (snd P N)).of_enc_eq
      (fun p => by rw [List.flatten_eq_flatMap]; rfl)
  have allNames := listAppend' ((CNF.computableInPolyTime_vars encNat).comp f) (flatten.comp ps)
  have state := (((f.prod (GuardImplicationTable.build_poly.comp f)).prod base).prod allNames).prod ps
  have result := normalize_poly.comp (keys_poly.comp state)
  exact bool_not.comp ((listIsEmpty (encA := N) (encL := P)).comp result)

end CanonicalResidual.BinaryFrameMonomials
