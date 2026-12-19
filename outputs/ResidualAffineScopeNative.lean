import ResidualAffineScopes

/-! Charge support discovery, every failed probe, and the sparse affine solve. -/
namespace CanonicalResidual.AffineScopes

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encEq := encAffineEquation encNat
private abbrev encArgs := encPair encNames encBool
private abbrev encHead := encPair encNat encBool

private theorem prepend_poly :
    ComputableInPolyTime (fun p : Literal Nat × CNF Nat => prepend p.1.1 p.1.2 p.2)
      (encPair encHead encCNF) encCNF := by
  unfold prepend
  let encIn := encPair encHead encCNF
  exact mapWithInput (f := fun p r => p.1 :: r) (snd encHead encCNF)
    (cons' (fst encIn encRow).fst' (snd encIn encRow))

private theorem constantRows_poly : ComputableInPolyTime constantRows encBool encCNF :=
  id'.ite (const [[]]) (const [])

private theorem boundedClauses_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Nat × Bool => boundedClauses k p.1 p.2) encArgs encCNF := by
  have bit := snd encNames encBool
  have base := constantRows_poly.comp bit
  induction k with
  | zero => exact base
  | succ k ih =>
    have head : ComputableInPolyTime (fun p : List Nat × Bool => p.1.headD 0) encArgs encNat := by
      fun_prop
    have tail : ComputableInPolyTime (fun p : List Nat × Bool => p.1.tail) encArgs encNames := by
      fun_prop
    have empty : ComputableInPolyTime (fun p : List Nat × Bool => p.1.isEmpty) encArgs encBool := by
      fun_prop
    have positive := prepend_poly.comp ((head.prod (const true)).prod (ih.comp (tail.prod bit)))
    have negative := prepend_poly.comp
      ((head.prod (const false)).prod (ih.comp (tail.prod (bool_not.comp bit))))
    exact empty.ite base (listAppend' positive negative)

private theorem width_poly :
    ComputableInPolyTime (fun e : AffineEquation Nat => decide (e.vars.length ≤ 3)) encEq encBool :=
  unary_le' ((length_list encNat).comp (encAffineEquation_vars_polyTime encNat id')) (const 3)

theorem encodedClauses_poly :
    ComputableInPolyTime (fun e : AffineEquation Nat => boundedClauses 3 e.vars e.rhs) encEq encCNF :=
  (boundedClauses_poly 3).comp
    ((encAffineEquation_vars_polyTime encNat id').prod (encAffineEquation_rhs_polyTime encNat id'))

private theorem allRows_poly {test : CNF Nat → Clause Nat → Bool}
    (testPoly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => test p.1 p.2)
      (encPair encCNF encRow) encBool) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.all (test p.1))
      (encPair encCNF encCNF) encBool := by
  let encIn := encPair encCNF encCNF
  have pair : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat =>
      (p.1.1,p.2)) (encPair encIn encRow) (encPair encCNF encRow) :=
    (fst encIn encRow).fst'.prod (snd encIn encRow)
  exact allWithInput (test := fun p r => test p.1 r) (snd encCNF encCNF) (testPoly.comp' pair)

private theorem allCertified_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.all (AffineCertificate.certifies p.1))
      (encPair encCNF encCNF) encBool :=
  allRows_poly (test := AffineCertificate.certifies) AffineCertificate.certifies_poly

theorem checked_poly :
    ComputableInPolyTime (fun p : CNF Nat × AffineEquation Nat => checked p.1 p.2)
      (encPair encCNF encEq) encBool :=
  bool_and' (width_poly.comp (snd encCNF encEq)) (allCertified_poly.comp
    ((fst encCNF encEq).prod (encodedClauses_poly.comp (snd encCNF encEq))))

private theorem alternatives_poly : ComputableInPolyTime alternatives encNames XORSAT.encoding := by
  have equation (b : Bool) :
      ComputableInPolyTime (fun vs : List Nat => AffineEquation.mk vs b) encNames encEq := by fun_prop
  exact cons' (equation false) (cons' (equation true) (const []))

private theorem supports_poly : ComputableInPolyTime supports encCNF (encList encNames) := by
  have names : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) encRow encNames :=
    map (fst encNat encBool)
  have direct := (map names).comp (id' (encIn := encCNF))
  exact cons' (const ([] : List Nat)) (listAppend' direct SupportBlindRecovery.Scope.scopes_poly)

theorem extract_poly : ComputableInPolyTime extract encCNF XORSAT.encoding := by
  change ComputableInPolyTime extract encCNF (encList encEq)
  let vs := snd encCNF encNames
  have possible := flatMapWithInput (f := fun _ xs => alternatives xs) supports_poly (alternatives_poly.comp vs)
  exact filterWithInput (test := fun f e => checked f e) possible checked_poly

theorem reject_poly : ComputableInPolyTime reject encCNF encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp extract_poly)

def retry (f : CNF Nat) : Option Bool :=
  if reject f then some false
  else if reject (TwoLayerRecovery.step f) then some false else none

theorem retry_poly : ComputableInPolyTime retry encCNF (encOption encBool) :=
  reject_poly.ite (const (some false))
    ((reject_poly.comp TwoLayerRecovery.step_poly).ite (const (some false)) (const none))

def tryScopes (f : CNF Nat) : Option Bool :=
  match AffineCertificate.tryAffine f with
  | some b => some b
  | none => retry f

theorem tryScopes_poly : ComputableInPolyTime tryScopes encCNF (encOption encBool) := by
  have machine := optionElimWithInput (body := fun _ b => some b) AffineCertificate.tryAffine_poly retry_poly
    ((optionSome encBool).comp (snd encCNF encBool))
  exact machine.of_enc_eq fun f => by unfold tryScopes; cases AffineCertificate.tryAffine f <;> rfl

theorem tryScopes_sound {f : CNF Nat} {b : Bool} (found : tryScopes f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryScopes at found
  cases fast : AffineCertificate.tryAffine f with
  | some c =>
    have same : some c = some b := by simpa only [fast] using found
    exact AffineCertificate.tryAffine_sound (fast.trans same)
  | none =>
    have next : retry f = some b := by simpa only [fast] using found
    have stop (no : ¬ f.Satisfiable) (eq : some false = some b) : b = true ↔ f ∈ ThreeSAT := by
      cases Option.some.inj eq
      simp [ThreeSAT,no]
    unfold retry at next
    split at next
    · exact stop (reject_sound (by assumption)) next
    · split at next
      · exact stop (fun model => reject_sound (by assumption : reject (TwoLayerRecovery.step f) = true)
          ((TwoLayerRecovery.step_sat f).mpr model)) next
      · contradiction

theorem tryScopes_rejects {f : CNF Nat} (yes : reject f = true) : tryScopes f = some false := by
  unfold tryScopes
  cases fast : AffineCertificate.tryAffine f with
  | none => simp [retry,yes]
  | some b =>
    cases b with
    | false => rfl
    | true =>
      have member := (AffineCertificate.tryAffine_sound fast).mp rfl
      simp [ThreeSAT, reject_sound yes] at member

def decideWithScopes (k cap : Nat) (f : CNF Nat) : Bool :=
  match tryScopes f with
  | some b => b
  | none => TwoLayerRecovery.decideWithBoth k cap f

theorem decideWithScopes_correct (k cap : Nat) (f : CNF Nat) :
    decideWithScopes k cap f = true ↔ f ∈ ThreeSAT := by
  unfold decideWithScopes
  cases found : tryScopes f with
  | none => exact TwoLayerRecovery.decideWithBoth_correct k cap f
  | some b => exact tryScopes_sound found

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.reject_poly
#print axioms CanonicalResidual.AffineScopes.tryScopes_poly
#print axioms CanonicalResidual.AffineScopes.decideWithScopes_correct
