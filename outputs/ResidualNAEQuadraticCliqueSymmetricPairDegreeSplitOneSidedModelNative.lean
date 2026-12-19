import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitOneSidedModelExact
import ResidualUniqueAutarky

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev Request := ((Model × Nat) × Nat) × Int

def outsideCoefficients (m : Model) (u v : Nat) : List Int := (outsideNames m u v).map (coeff m u)

def allCoefficients (m : Model) (u : Nat) : List Int := (incidentNames m u).map (coeff m u)

def extract (m : Model) (u v : Nat) (sign : Int) : LocalInput :=
  (localDiag m u,sign*coeff m u v,outsideCoefficients m u v)

def modelCheck (p : Request) : Bool :=
  if p.2 = 0 then decide (chargeRadius (allCoefficients p.1.1.1 p.1.1.2) ≤ localDiag p.1.1.1 p.1.1.2)
  else (p.1.1.2 != p.1.2) && ((p.2 == -1) || (p.2 == 1)) &&
    check (extract p.1.1.1 p.1.1.2 p.1.2 p.2)

def attempt (p : Request) : Option Model :=
  if modelCheck p then some (contractModel p.1.1.1 p.1.1.2 p.1.2 p.2) else none

private theorem radius_list (keys : List Nat) (unique : keys.Nodup) (c : Nat → Int) :
    radius keys.toFinset c = chargeRadius (keys.map c) := by
  unfold radius chargeRadius
  have h := List.sum_toFinset (fun v => |c v|) unique
  rw [Nat.cast_list_sum,List.map_map,List.map_map]
  simpa only [Function.comp_def,Int.natCast_natAbs] using h

theorem outside_radius_list (m : Model) (u v : Nat) :
    chargeRadius (outsideCoefficients m u v) = outsideRadius m u v :=
  (radius_list _ ((List.nodup_dedup _).filter _) _).symm

theorem all_radius_list (m : Model) (u : Nat) :
    chargeRadius (allCoefficients m u) = wholeRadius m u :=
  (radius_list _ (List.nodup_dedup _) _).symm

theorem model_check_zero (m : Model) (u v : Nat) :
    modelCheck (((m,u),v),0) = true ↔ ZeroSafe m u := by
  rw [zero_safe_iff]
  simp [modelCheck,all_radius_list]

theorem model_check_signed (m : Model) (u v : Nat) (sign : Int) (distinct : u ≠ v) (sgn : ValidSign sign) :
    modelCheck (((m,u),v),sign) = true ↔ SignedSafe m u v sign := by
  have nz : sign ≠ 0 := by rcases sgn with rfl | rfl <;> decide
  have signOK : sign = -1 ∨ sign = 1 := sgn
  rw [signed_safe_iff distinct sgn]
  simp [modelCheck,nz,distinct,extract,check,outside_radius_list,signOK]

theorem model_check_safe (p : Request) (passed : modelCheck p = true) :
    SpinValue p.2 ∧ SignedSafe p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  rcases p with ⟨⟨⟨m,u⟩,v⟩,sg⟩
  by_cases zero : sg = 0
  · subst sg
    have safe := (model_check_zero m u v).mp passed
    exact ⟨by simp [SpinValue],fun s hs => by simpa [signedMove] using safe s hs⟩
  · have h := passed
    simp only [modelCheck,zero,ite_false,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨⟨distinct,sgn⟩,_⟩ := h
    refine ⟨?_,(model_check_signed m u v sg distinct sgn).mp passed⟩
    rcases sgn with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem attempt_exact {p : Request} {out : Model} (hit : attempt p = some out) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1.1 s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out s < threshold := by
  have yes : modelCheck p = true := by
    cases h : modelCheck p
    · simp [attempt,h] at hit
    · rfl
  have eq : contractModel p.1.1.1 p.1.1.2 p.1.2 p.2 = out := by simpa [attempt,yes] using hit
  have valid := model_check_safe p yes
  rw [← eq]
  exact contract_feasible valid.1 valid.2 threshold

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev Ns := encList N
private abbrev Is := encList I
private abbrev Q := encPair M N
private abbrev R := encPair Q N
abbrev encRequest := encPair R I

theorem local_diag_poly :
    ComputableInPolyTime (fun p : Model × Nat => localDiag p.1 p.2) Q I := by
  let m := fst M N
  let target := (fst Q D).snd'
  let d := snd Q D
  have unaryVal : ComputableInPolyTime (fun p : (Model × Nat) × (Nat × Int) =>
    if p.2.1 = p.1.2 then p.2.2 else 0) (encPair Q D) I :=
    ((beq d.fst' target).ite d.snd' (const 0)).of_enc_eq (fun p => by simp)
  let unaryRows := mapWithInput (f := fun (p : Model × Nat) d => if d.1 = p.2 then d.2 else 0)
    m.fst' unaryVal
  let anchor := (fst Q W).snd'
  let w := snd Q W
  let matchBoth := bool_and' (beq w.fst'.fst' anchor) (beq w.fst'.snd' anchor)
  have bondVal : ComputableInPolyTime (fun p : (Model × Nat) × Coupling =>
    if p.2.1.1 = p.1.2 ∧ p.2.1.2 = p.1.2 then p.2.2 else 0) (encPair Q W) I :=
    (matchBoth.ite w.snd' (const 0)).of_enc_eq (fun p => by simp [Bool.and_eq_true])
  let bondRows := mapWithInput (f := fun (p : Model × Nat) w => if w.1.1 = p.2 ∧ w.1.2 = p.2 then w.2 else 0)
    m.snd' bondVal
  exact intBin_add' (intBin_sum.comp unaryRows) (intBin_sum.comp bondRows)

theorem incident_rows_poly :
    ComputableInPolyTime (fun p : Model × Nat => incidentRows p.1 p.2) Q Ds := by
  let w := snd Q W
  let u := (fst Q W).snd'
  let a := w.fst'.fst'
  let b := w.fst'.snd'
  let first := beq a u
  let second := beq b u
  let rowA := cons' (a.prod w.snd') (const [])
  let rowB := cons' (b.prod w.snd') (const [])
  let route := first.ite (second.ite (const []) rowB) (second.ite rowA (const []))
  exact flatMapWithInput (f := fun (p : Model × Nat) w => neighborRow p.2 w)
    (fst M N).snd' (route.of_enc_eq (fun p => by simp [neighborRow]))

theorem incident_names_poly :
    ComputableInPolyTime (fun p : Model × Nat => incidentNames p.1 p.2) Q Ns :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((map (fst N I)).comp incident_rows_poly)

theorem coeff_poly :
    ComputableInPolyTime (fun p : (Model × Nat) × Nat => coeff p.1.1 p.1.2 p.2) R I := by
  let rows := incident_rows_poly.comp (fst Q N)
  let x := (fst R D).snd'
  let row := snd R D
  let matched := filterWithInput (test := fun (p : (Model × Nat) × Nat) d => d.1 == p.2) rows (beq row.fst' x)
  exact intBin_sum.comp ((map (snd N I)).comp matched)

theorem outside_names_poly :
    ComputableInPolyTime (fun p : (Model × Nat) × Nat => outsideNames p.1.1 p.1.2 p.2) R Ns := by
  let names := incident_names_poly.comp (fst Q N)
  exact filterWithInput (test := fun (p : (Model × Nat) × Nat) w => w != p.2) names
    (bne (snd R N) (fst R N).snd')

theorem outside_coeff_poly :
    ComputableInPolyTime (fun p : (Model × Nat) × Nat => outsideCoefficients p.1.1 p.1.2 p.2) R Is := by
  let env := fst R N
  let args := env.fst'.prod (snd R N)
  exact mapWithInput (f := fun (p : (Model × Nat) × Nat) w => coeff p.1.1 p.1.2 w) outside_names_poly
    (coeff_poly.comp args)

theorem all_coeff_poly :
    ComputableInPolyTime (fun p : Model × Nat => allCoefficients p.1 p.2) Q Is :=
  mapWithInput (f := fun (p : Model × Nat) w => coeff p.1 p.2 w) incident_names_poly coeff_poly

private theorem charge_radius_poly : ComputableInPolyTime chargeRadius Is I :=
  intBin_natCast.comp (binary_sum.comp (map intBin_natAbs))

theorem model_check_poly : ComputableInPolyTime modelCheck encRequest encBool := by
  let env := fst R I
  let sg := snd R I
  let q := env.fst'
  let diag := local_diag_poly.comp q
  let a := env.snd'
  let u := q.snd'
  let pair := intBin_mul' sg (coeff_poly.comp env)
  let out := outside_coeff_poly.comp env
  let localCheck := check_poly.comp (diag.prod (pair.prod out))
  let valid := bool_or' (beq sg (const (-1 : Int))) (beq sg (const (1 : Int)))
  let zeroCheck := intBin_le' (charge_radius_poly.comp (all_coeff_poly.comp q)) diag
  let signed := bool_and' (bool_and' (bne u a) valid) localCheck
  exact ((beq sg (const 0)).ite zeroCheck signed).of_enc_eq (fun p => by simp [modelCheck,extract])

private theorem target_poly {α : Type} {A : α ↪ List Bool} {u v w : α → Nat}
    (hu : ComputableInPolyTime u A N) (hv : ComputableInPolyTime v A N) (hw : ComputableInPolyTime w A N) :
    ComputableInPolyTime (fun p => targetName (u p) (v p) (w p)) A N :=
  ((beq hw hu).ite hv hw).of_enc_eq (fun p => by simp [targetName])

private theorem factor_poly {α : Type} {A : α ↪ List Bool} {u w : α → Nat} {sg : α → Int}
    (hu : ComputableInPolyTime u A N) (hs : ComputableInPolyTime sg A I) (hw : ComputableInPolyTime w A N) :
    ComputableInPolyTime (fun p => factor (u p) (sg p) (w p)) A I :=
  ((beq hw hu).ite hs (const 1)).of_enc_eq (fun p => by simp [factor])

theorem contract_model_poly : ComputableInPolyTime (fun p : Request => contractModel p.1.1.1 p.1.1.2 p.1.2 p.2)
    encRequest M := by
  let E := encRequest
  let raw := (fst R I).fst'.fst'
  let dEnv := fst E D
  let d := snd E D
  let du := dEnv.fst'.fst'.snd'
  let dv := dEnv.fst'.snd'
  let dg := dEnv.snd'
  let df := factor_poly du dg d.fst'
  let dw := intBin_mul' d.snd' (intBin_mul' df df)
  have chargeVal : ComputableInPolyTime (fun p : Request × (Nat × Int) =>
    movedCharge p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encPair E D) D :=
    ((target_poly du dv d.fst').prod dw).of_enc_eq (fun p => by simp [movedCharge,pow_two])
  let ds := mapWithInput (f := fun (p : Request) d => movedCharge p.1.1.2 p.1.2 p.2 d)
    raw.fst' chargeVal
  let wEnv := fst E W
  let row := snd E W
  let wu := wEnv.fst'.fst'.snd'
  let wv := wEnv.fst'.snd'
  let wg := wEnv.snd'
  let a := row.fst'.fst'
  let b := row.fst'.snd'
  let wa := target_poly wu wv a
  let wb := target_poly wu wv b
  let weight := intBin_mul' (intBin_mul' row.snd' (factor_poly wu wg a)) (factor_poly wu wg b)
  let ws := mapWithInput (f := fun (p : Request) w => movedCoupling p.1.1.2 p.1.2 p.2 w) raw.snd'
    ((wa.prod wb).prod weight)
  exact ((filter (bne (snd N I) (const 0))).comp ds).prod ((filter (bne (snd K I) (const 0))).comp ws)

theorem attempt_poly : ComputableInPolyTime attempt encRequest (encOption M) :=
  model_check_poly.ite ((optionSome M).comp contract_model_poly) (const none)

private def cancelling : Model := ([(0,1)], [((0,1),-1),((0,2),5),((2,0),-5)])
private def separate : Model := ([(0,1)], [((0,1),-1),((0,2),5),((3,0),-5)])
private def anti : Model := ([(0,1)], [((0,1),1),((0,2),5),((2,0),-5)])

theorem model_controls :
    modelCheck (((cancelling,0),1),1) = true ∧
    modelCheck (((separate,0),1),1) = false ∧
    modelCheck (((anti,0),1),-1) = true ∧
    modelCheck (((anti,0),1),1) = false ∧
    modelCheck (((([(0,0)],[((0,2),5),((2,0),-5)]),0),0),0) = true := by decide

#print axioms model_check_safe
#print axioms attempt_exact
#print axioms model_check_poly
#print axioms contract_model_poly
#print axioms attempt_poly
#print axioms model_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective
