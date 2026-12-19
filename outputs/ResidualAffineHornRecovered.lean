import ResidualAffineWidthTwoNative
import ResidualAffineWidthTwoStructure
import ResidualAffineHornNative

/-! Recover hidden binary consequences before combining the affine and ordinary residuals. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encNames encEqn encSystem)
open TernaryTable (Sample assignment)
open HornBlock (assemble)

def conditioned (q : Query) (a : Assignment) : Equations := q.1.1.map (conditionEquation q.2 a)

theorem conditioned_exact (q : Query) (a b : Assignment) :
    (conditioned q a).Holds b ↔ q.1.1.Holds (assemble q.2 a b) := by
  simp only [conditioned,AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun _ => conditionEquation_exact q.2 a b e

abbrev Residual := Equations × CNF Nat

def residualSAT (r : Residual) : Prop := ∃ a : Assignment, r.1.Holds a ∧ r.2.eval a = true

def conditionInput (p : Query × Sample) : Residual :=
  (conditioned p.1 (assignment p.2),HornBlock.residual (p.1.1.2,p.1.2) (assignment p.2))

private theorem assemble_of_agreement {hs : List Nat} {a b : Assignment} (same : AgreesOutside hs b a) :
    assemble hs a b = b := by
  funext v
  by_cases hv : v ∈ hs
  · simp [assemble,hv]
  · simpa [assemble,hv] using (same v hv).symm

theorem conditionInput_exact (q : Query) (xs : Sample) :
    residualSAT (conditionInput (q,xs)) ↔ project (original q) q.2 (assignment xs) = true := by
  rw [project_exact]
  have agree (b : Assignment) : (conditionInput (q,xs)).1.Holds b ∧ (conditionInput (q,xs)).2.eval b = true ↔
      original q (assemble q.2 (assignment xs) b) = true := by
    simp only [conditionInput,conditioned_exact,HornBlock.residual_exact,original,Bool.and_eq_true,AffineRows.test_exact]
  constructor
  · rintro ⟨b,model⟩
    exact ⟨assemble q.2 (assignment xs) b,HornBlock.agreement q.2 (assignment xs) b,(agree b).mp model⟩
  · rintro ⟨b,agrees,model⟩

    exact ⟨b,(agree b).mpr (assemble_of_agreement agrees |>.symm ▸ model)⟩

def solveResidual (q : Residual) : Option Bool :=
  if XORSAT.solve q.1 then (AffineWidthTwo.replace q.1).bind fun G =>
    HornBlock.Orientation.decideHorn (q.2 ++ AffineWidthTwo.asCNF G)
  else some false

theorem solveResidual_exact {q : Residual} {b : Bool} (found : solveResidual q = some b) :
    b = true ↔ residualSAT q := by
  unfold solveResidual at found
  split at found
  · cases hit : AffineWidthTwo.replace q.1 with
    | none => simp [hit] at found
    | some G =>
      have checked : HornBlock.Orientation.decideHorn (q.2 ++ AffineWidthTwo.asCNF G) = some b := by
        simpa [hit] using found
      obtain ⟨eq,equiv⟩ := (AffineWidthTwo.replace_spec _ G).mp hit
      have width : AffineWidthTwo.Narrow G := eq ▸ AffineWidthTwo.consequences_narrow _
      refine (((HornBlock.Orientation.decideHorn_spec _ b).mp checked).2).trans ?_
      simp only [CNF.Satisfiable,residualSAT,CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact width]
      exact exists_congr fun a => and_comm.trans ((equiv a).symm.and Iff.rfl)
  · rename_i impossible
    have bv := (Option.some.inj found).symm
    subst b
    constructor
    · intro no
      cases no
    · rintro ⟨a,ma,_⟩
      exact (impossible ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ma⟩)).elim

def evaluateRecovered (p : Query × Sample) : Option Bool := solveResidual (conditionInput p)

theorem evaluateRecovered_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateRecovered (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveResidual_exact found).trans (conditionInput_exact q xs))

private theorem conditioned_poly : ComputableInPolyTime (fun p : Query × Sample => conditioned p.1 (assignment p.2))
    encPoint encSystem := by
  let q := (fst encQuery encNames).fst'.fst'
  let ctx := fst encPoint encEqn
  exact mapWithInput q (conditionEquation_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod (snd encPoint encEqn)))

theorem asCNF_poly : ComputableInPolyTime AffineWidthTwo.asCNF encSystem encCNF := by
  let e := snd encSystem encEqn
  have row : ComputableInPolyTime (fun p : Equations × Eqn => linkRows p.2.vars p.2.rhs)
      (encPair encSystem encEqn) encCNF :=
    linkRows_poly.comp ((encAffineEquation_vars_polyTime encNat e).prod (encAffineEquation_rhs_polyTime encNat e))
  exact flatMapWithInput (encB := BatchBinary.encRow) id' row

abbrev encResidual := encPair encSystem encCNF

theorem conditionInput_poly : ComputableInPolyTime conditionInput encPoint encResidual := by
  let q := fst encQuery encNames
  let x := snd encQuery encNames
  exact conditioned_poly.prod (HornBlock.residual_poly.comp ((q.fst'.snd'.prod q.snd').prod x))

attribute [local irreducible] AffineWidthTwo.replace XORSAT.solve HornBlock.Orientation.decideHorn

theorem solveResidual_poly : ComputableInPolyTime solveResidual encResidual (encOption encBool) := by
  let rows := fst encSystem encCNF
  have check := XORSAT.computableInPolyTime_solve.comp rows
  have translated := AffineWidthTwo.replace_poly.comp rows
  have combined := listAppend' (fst encResidual encSystem).snd' (asCNF_poly.comp (snd encResidual encSystem))
  have solve := HornBlock.Orientation.decideHorn_poly.comp combined
  have branch := optionElimWithInput
    (body := fun (p : Residual) G => HornBlock.Orientation.decideHorn (p.2 ++ AffineWidthTwo.asCNF G))
    translated (const none) solve
  have machine := check.ite branch (const (some false))
  exact machine.of_enc_eq (fun q => by
    simp only [solveResidual,Function.comp_apply]
    cases XORSAT.solve q.1 <;> cases AffineWidthTwo.replace q.1 <;> rfl)

theorem evaluateRecovered_poly : ComputableInPolyTime evaluateRecovered encPoint (encOption encBool) :=
  solveResidual_poly.comp conditionInput_poly

def evaluateCNFRecovered (p : HornBlock.Query × Sample) : Option Bool := evaluateRecovered (extract p.1,p.2)

theorem evaluateCNFRecovered_poly : ComputableInPolyTime evaluateCNFRecovered HornBlock.encPoint (encOption encBool) :=
  evaluateRecovered_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

theorem evaluateCNFRecovered_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFRecovered (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateRecovered_exact found

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateRecovered_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFRecovered_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFRecovered_poly
