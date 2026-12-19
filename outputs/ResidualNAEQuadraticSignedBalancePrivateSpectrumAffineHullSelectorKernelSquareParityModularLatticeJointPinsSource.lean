import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsObstructionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

def patternBit (p : Option Nat) (i : Nat) : Bool :=
  match p with
  | none => false
  | some j => i==j

theorem target_bit (p : Option Nat) (i : Nat) :
    targetOf p i=PrimitiveModFour.truth (patternBit p i) := by
  cases p <;> simp [targetOf,patternBit,PrimitiveModFour.truth,oneAt]

def denialClause (ns js : List Nat) (p : Option Nat) : Clause Nat :=
  js.map fun i=>(ns.getD i 0,!(patternBit p i))

def complementClause (c : Clause Nat) : Clause Nat := c.map fun l=>(l.1,!l.2)

def denials (ns js : List Nat) (p : Option Nat) : CNF Nat :=
  let c := denialClause ns js p
  [c,complementClause c]

theorem denial_false (ns js : List Nat) (p : Option Nat) (a : Nat→Bool) :
    (denialClause ns js p).eval a=false↔∀ i∈js,a (ns.getD i 0)=patternBit p i := by
  simp only [denialClause,Clause.eval_eq_false_iff,List.forall_mem_map]
  simp

theorem complement_false (ns js : List Nat) (p : Option Nat) (a : Nat→Bool) :
    (complementClause (denialClause ns js p)).eval a=false↔∀ i∈js,a (ns.getD i 0)= !(patternBit p i) := by
  simp only [complementClause,denialClause,Clause.eval_eq_false_iff,List.forall_mem_map]
  simp

def sourceObstruction (vs : System) (is : List Nat) : Option (List Nat×Option Nat) :=
  obstruction (names vs).length (Precision.compile vs) is

theorem source_denials_sound (vs : System) (is js : List Nat) (p : Option Nat)
    (found : sourceObstruction vs is=some (js,p)) (a : Nat→Bool) (fit : Satisfies vs a) :
    (denials (names vs) js p).eval a=true := by
  have info := obstruction_sound (names vs).length (Precision.compile vs) is js p found
  have no := info.2.2.2.2.2
  let z := Precision.bits (names vs) a
  have zfit : Solution (names vs).length (Precision.compile vs) z := Precision.compile_sound vs a fit
  have first : (denialClause (names vs) js p).eval a=true := by
    cases h : (denialClause (names vs) js p).eval a
    · have pat := (denial_false _ _ _ _).mp h
      exfalso
      apply no
      refine ⟨z,zfit,fun i im=>?_⟩
      change PrimitiveModFour.truth (a ((names vs).getD i 0))=targetOf p i
      rw [pat i im,target_bit]
    · rfl
  have dual : (complementClause (denialClause (names vs) js p)).eval a=true := by
    cases h : (complementClause (denialClause (names vs) js p)).eval a
    · have pat := (complement_false _ _ _ _).mp h
      exfalso
      apply no
      refine ⟨fun i=>1-z i,compile_complement vs z zfit,fun i im=>?_⟩
      change 1-PrimitiveModFour.truth (a ((names vs).getD i 0))=targetOf p i
      rw [pat i im,target_bit]
      cases patternBit p i <;> rfl
    · rfl
  simp [denials,CNF.eval,first,dual]

def sourceDenials (vs : System) (is : List Nat) : CNF Nat :=
  (sourceObstruction vs is).elim [] (fun p=>denials (names vs) p.1 p.2)

theorem source_denials_preserve (vs : System) (is : List Nat) (a : Nat→Bool) :
    Satisfies vs a↔Satisfies vs a∧(sourceDenials vs is).eval a=true := by
  constructor
  · intro fit
    refine ⟨fit,?_⟩
    cases h : sourceObstruction vs is with
    | none => simp [sourceDenials,h,CNF.eval]
    | some p => simpa [sourceDenials,h] using source_denials_sound vs is p.1 p.2 h a fit
  · exact And.left

def learnDenials (vs : System) : CNF Nat := sourceDenials vs (List.range (names vs).length)

theorem learn_denials_preserve (vs : System) (a : Nat→Bool) :
    Satisfies vs a↔Satisfies vs a∧(learnDenials vs).eval a=true :=
  source_denials_preserve vs _ a

private abbrev Vs := encList Direction.encVector
private abbrev Ns := encList N
private abbrev EC := encList (encPair N encBool)
private abbrev SC := encPair Vs Us
private abbrev DC := encPair Ns (encPair Us PN)

theorem pattern_bit_poly : ComputableInPolyTime (fun p : Option Nat×Nat=>patternBit p.1 p.2) (encPair PN U) encBool := by
  let base := fst (encPair PN U) U
  let i := snd (encPair PN U) U
  apply (optionElimWithInput (body:=fun (p : Option Nat×Nat) j=>p.2==j)
    (fst PN U) (const false) (beq base.snd' i)).of_enc_eq
  intro p
  cases p.1 <;> rfl

attribute [local irreducible] patternBit in
theorem denial_clause_poly : ComputableInPolyTime (fun p : List Nat×List Nat×Option Nat=>denialClause p.1 p.2.1 p.2.2) DC EC := by
  let q := fst DC U
  let i := snd DC U
  let name := listGetDWithInput q.fst' i 0
  let sign := bool_not.comp (pattern_bit_poly.comp (q.snd'.snd'.prod i))
  exact mapWithInput (f:=fun (p : List Nat×List Nat×Option Nat) i=>(p.1.getD i 0,!(patternBit p.2.2 i)))
    (snd Ns (encPair Us PN)).fst' (name.prod sign)

attribute [local irreducible] denialClause in
theorem denials_poly : ComputableInPolyTime (fun p : List Nat×List Nat×Option Nat=>denials p.1 p.2.1 p.2.2) DC encCNF := by
  let l := fst N encBool
  let s := snd N encBool
  let other := map (l.prod (bool_not.comp s))
  let out := cons' (id' (encIn:=EC)) (cons' other (const (encOut:=encCNF) []))
  exact out.comp denial_clause_poly

attribute [local irreducible] Precision.compile names obstruction in
theorem source_obstruction_poly : ComputableInPolyTime (fun p : System×List Nat=>sourceObstruction p.1 p.2) SC Ob := by
  let vs := fst Vs Us
  let n := (length_list N).comp (names_poly.comp vs)
  let rs := Precision.compile_poly.comp vs
  exact obstruction_poly.comp (n.prod (rs.prod (snd Vs Us)))

attribute [local irreducible] sourceObstruction names denials in
theorem source_denials_poly : ComputableInPolyTime (fun p : System×List Nat=>sourceDenials p.1 p.2) SC encCNF := by
  let q := fst SC (encPair Us PN)
  let result := snd SC (encPair Us PN)
  let body := denials_poly.comp ((names_poly.comp q.fst').prod result)
  apply (optionElimWithInput (body:=fun (p : System×List Nat) (result : List Nat×Option Nat)=>denials (names p.1) result.1 result.2)
    source_obstruction_poly (const (encOut:=encCNF) []) body).of_enc_eq
  intro p
  cases h : sourceObstruction p.1 p.2 <;> simp [sourceDenials,h]

attribute [local irreducible] sourceDenials names in
theorem learn_denials_poly : ComputableInPolyTime learnDenials Vs encCNF :=
  source_denials_poly.comp ((id' (encIn:=Vs)).prod (unary_range' ((length_list N).comp names_poly)))

#print axioms target_bit
#print axioms denial_false
#print axioms complement_false
#print axioms source_denials_sound
#print axioms source_denials_preserve
#print axioms source_obstruction_poly
#print axioms source_denials_poly
#print axioms learn_denials_preserve
#print axioms learn_denials_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

