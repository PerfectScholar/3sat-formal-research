import ResidualConsequenceClosure
import ResidualAffineScopeNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Native cost of repeated consequence discovery on a fixed polynomial-size universe. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encEq := encAffineEquation encNat
private abbrev encInput := encPair encCNF (encPair encCNF XORSAT.encoding)

theorem shortWords_poly {A : Type} (enc : A ↪ List Bool) (d : Nat) :
    ComputableInPolyTime (fun xs : List A => shortWords xs d) (encList enc) (encList (encList enc)) := by
  induction d with
  | zero => exact const [[]]
  | succ d ih =>
    let alphabet := encList enc
    let words := encList alphabet
    let arg := encPair alphabet enc
    have prefixed : ComputableInPolyTime
        (fun p : List A × A => (shortWords p.1 d).map (p.2 :: ·)) arg words := by
      have pairs := fst arg alphabet
      exact mapWithInput (f := fun (p : List A × A) r => p.2 :: r)
        (ih.comp (fst alphabet enc)) (cons' pairs.snd' (snd arg alphabet))
    exact cons' (const []) (flatMapWithInput (f := fun xs v => (shortWords xs d).map (v :: ·)) id' prefixed)

private theorem signedNames_poly : ComputableInPolyTime signedNames encNames (encList encLit) := by
  have one (b : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,b))
      (encPair encNames encNat) encLit := (snd encNames encNat).prod (const b)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' (one false) (cons' (one true) (const [])))

private theorem alternatives_poly : ComputableInPolyTime AffineScopes.alternatives encNames XORSAT.encoding := by
  have e (b : Bool) : ComputableInPolyTime (fun vs : List Nat => AffineEquation.mk vs b) encNames encEq :=
    encAffineEquation_mk_polyTime encNat id' (const b)
  exact cons' (e false) (cons' (e true) (const []))

private theorem prepare_poly : ComputableInPolyTime prepare encCNF encInput := by
  have names := CNF.computableInPolyTime_distinctVars encNat
  have rows := (shortWords_poly encLit 3).comp (signedNames_poly.comp names)
  have scopes := (shortWords_poly encNat 3).comp names
  have equations := flatMapWithInput (f := fun (_ : CNF Nat) vs => AffineScopes.alternatives vs)
    scopes (alternatives_poly.comp (snd encCNF encNames))
  exact id'.prod (rows.prod equations)

private theorem filterFromPair {A B : Type} (encA : A ↪ List Bool) (encB : B ↪ List Bool)
    {test : B → A → Bool} (body : ComputableInPolyTime (fun p : B × A => test p.1 p.2)
      (encPair encB encA) encBool) :
    ComputableInPolyTime (fun p : B × List A => p.2.filter (test p.1))
      (encPair encB (encList encA)) (encList encA) := by
  let encIn := encPair encB (encList encA)
  have pair : ComputableInPolyTime (fun p : (B × List A) × A => (p.1.1,p.2))
      (encPair encIn encA) (encPair encB encA) := (fst encIn encA).fst'.prod (snd encIn encA)
  exact filterWithInput (test := fun p e => test p.1 e) (snd encB (encList encA)) (body.comp' pair)

private theorem inferred_poly : ComputableInPolyTime
    (fun p : CNF Nat × XORSAT.System => inferred p.2 p.1) (encPair encCNF XORSAT.encoding) XORSAT.encoding :=
  filterFromPair encEq encCNF (test := AffineScopes.checked) AffineScopes.checked_poly

private theorem falsifyingEquations_poly : ComputableInPolyTime falsifyingEquations encRow XORSAT.encoding := by
  have name := cons' (fst encNat encBool) (const [])
  have bit := bool_not.comp (snd encNat encBool)
  exact map (encAffineEquation_mk_polyTime encNat name bit)

theorem affineImplies_poly : ComputableInPolyTime
    (fun p : XORSAT.System × Clause Nat => affineImplies p.1 p.2)
    (encPair XORSAT.encoding encRow) encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (fst XORSAT.encoding encRow) (falsifyingEquations_poly.comp (snd XORSAT.encoding encRow))))

private abbrev encContext := encInput

set_option maxHeartbeats 1000000 in
private theorem keepRow_poly :
    ComputableInPolyTime (fun p : Input × Clause Nat => keepRow p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encContext encRow) encBool := by
  let context := fst encContext encRow
  let row := snd encContext encRow
  have present := contains context.snd'.fst' row
  have certificate := AffineCertificate.certifies_poly.comp' (context.fst'.prod row)
  have affine := affineImplies_poly.comp' (context.snd'.snd'.prod row)
  exact bool_or.comp ((bool_or.comp (present.prod certificate)).prod affine)

set_option maxHeartbeats 1000000 in
theorem step_poly : ComputableInPolyTime (fun p : Input × CNF Nat => step p.1 p.2)
    (encPair encInput encCNF) encCNF := by
  let input := fst encInput encCNF
  let old := snd encInput encCNF
  have current := listAppend' input.fst' old
  have equations := inferred_poly.comp (current.prod input.snd'.snd')
  have data := (current.prod (old.prod equations)).prod input.snd'.fst'
  have collect := filterFromPair encRow encContext
    (test := fun (p : Input) r => keepRow p.1 p.2.1 p.2.2 r) keepRow_poly
  have program := collect.comp' data
  exact program.of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close encInput encCNF := by
  have fuel : ComputableInPolyTime (fun p : Input => p.2.1.length) encInput encUnary :=
    (length_list encRow).comp (snd encCNF (encPair encCNF XORSAT.encoding)).fst'
  have code := (iterateWith_spec (step := step) id' fuel (const ([] : CNF Nat)) step_poly
    (fun (p : Input) _ learned => learned.Sublist p.2.1)
    (fun _ => List.nil_sublist _) (fun p _ s _ _ => step_sublist p s)
    (size := fun p => (encInput p).length) PolyBounded.self
    (fun p _ s _ hs => by
      have small := length_encList_sublist encRow hs
      change (encCNF s).length ≤ (encCNF p.2.1).length at small
      refine small.trans ?_
      change (encCNF p.2.1).length ≤ (encPair encCNF (encPair encCNF XORSAT.encoding) p).length
      rw [length_encPair, length_encPair]
      omega)).1
  exact code

theorem closedFormula_poly : ComputableInPolyTime closedFormula encCNF encCNF :=
  listAppend' id' (close_poly.comp prepare_poly)

private theorem emptyRow_poly : ComputableInPolyTime Probe.emptyRow encCNF encBool := by
  have empty : ComputableInPolyTime (fun r : Clause Nat => r.isEmpty) encRow encBool := by fun_prop
  exact anyWithInput (test := fun (_ : CNF Nat) r => r.isEmpty) id' (empty.comp (snd encCNF encRow))

theorem reject_poly : ComputableInPolyTime reject encCNF encBool :=
  emptyRow_poly.comp (close_poly.comp prepare_poly)

def compiledClosure (f : CNF Nat) : Bool × CNF Nat :=
  let facts := close (prepare f)
  (Probe.emptyRow facts, f ++ facts)

theorem compiledClosure_poly : ComputableInPolyTime compiledClosure encCNF (encPair encBool encCNF) := by
  let original := fst encCNF encCNF
  let facts := snd encCNF encCNF
  have finish := (emptyRow_poly.comp' facts).prod (listAppend' original facts)
  have prepareFacts := (id' (encIn := encCNF)).prod (close_poly.comp' prepare_poly)
  have program := finish.comp' prepareFacts
  exact program.of_enc_eq (fun _ => rfl)

/-- The general fallback receives the facts proved by the bounded closure. -/
def decideWithClosure (k cap : Nat) (f : CNF Nat) : Bool :=
  match AffineScopes.tryScopes f with
  | some b => b
  | none =>
    let learned := compiledClosure f
    if learned.1 then false else TwoLayerRecovery.decideWithBoth k cap learned.2

theorem decideWithClosure_correct (k cap : Nat) (f : CNF Nat) :
    decideWithClosure k cap f = true ↔ f ∈ ThreeSAT := by
  unfold decideWithClosure
  cases answer : AffineScopes.tryScopes f with
  | none =>
    change (if reject f then false else TwoLayerRecovery.decideWithBoth k cap (closedFormula f)) = true ↔
      f ∈ ThreeSAT
    split
    · have no := reject_sound (by assumption : reject f = true)
      simp [ThreeSAT,no]
    · exact (TwoLayerRecovery.decideWithBoth_correct k cap (closedFormula f)).trans (closedFormula_member f)
  | some b => exact AffineScopes.tryScopes_sound answer

def decideByClosure (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length ≤ 3)) && !reject f

theorem decideByClosure_poly : ComputableInPolyTime decideByClosure encCNF encBool := by
  have small : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) encRow encBool :=
    unary_le' (length_list encLit) (const 3)
  have every := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3)) id'
    (small.comp (snd encCNF encRow))
  exact bool_and' every (bool_not.comp reject_poly)

theorem P_eq_NP_if_closure_complete
    (complete : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ¬ f.Satisfiable → reject f = true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideByClosure decideByClosure_poly _ enc
  intro f
  constructor
  · intro yes
    obtain ⟨shape,notRejected⟩ := Bool.and_eq_true_iff.mp yes
    have small : ∀ r ∈ f, r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr)
    refine ⟨small,?_⟩
    by_contra no
    simp [complete f small no] at notRejected
  · rintro ⟨small,model⟩
    have failed : reject f = false := Bool.eq_false_iff.mpr (fun h => reject_sound h model)
    exact Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr (fun _ hr => decide_eq_true (small _ hr)), by simp [failed]⟩

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.closedFormula_poly
#print axioms CanonicalResidual.ConsequenceClosure.reject_poly
#print axioms CanonicalResidual.ConsequenceClosure.compiledClosure_poly
#print axioms CanonicalResidual.ConsequenceClosure.decideWithClosure_correct
#print axioms CanonicalResidual.ConsequenceClosure.P_eq_NP_if_closure_complete
