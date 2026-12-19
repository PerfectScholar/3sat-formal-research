import ResidualColourNeighbourhoodBoundaryNAESemanticFlip

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 14500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev Q := encPair R encUnary
private abbrev Cert := encPair C encBits

private theorem lift_poly : ComputableInPolyTime lift L L := by
  let x := fst N B
  let shift := binary_add' (binary_mul' (const 3) x) (const 3)
  exact shift.prod (snd N B)

private theorem gate_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => gate p.1 p.2) Q C := by
  let row := fst R encUnary
  let idx := unary_to_binary.comp (snd R encUnary)
  let tag := binary_mul' (const 3) idx
  let first := binary_add' tag (const 4)
  let second := binary_add' tag (const 5)
  let lit (j : Nat) := lift_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt j).comp row)
  let neg := const (encIn := Q) (encOut := B) false
  let pos := const (encIn := Q) (encOut := B) true
  let r₀ := cons' (lit 0) (cons' (lit 1) (cons' (first.prod pos) (const (encOut := R) [])))
  let r₁ := cons' (first.prod neg) (cons' (lit 2) (cons' (second.prod pos) (const (encOut := R) [])))
  let r₂ := cons' (second.prod neg) (const (encIn := Q) (encOut := R) [(1,true),(0,true)])
  exact cons' r₀ (cons' r₁ (cons' r₂ (const (encOut := C) [])))

theorem image_poly : ComputableInPolyTime image C C :=
  cons' (const (encIn := C) (encOut := R) probe) ((flatten R).comp ((map gate_poly).comp (zipIdx R)))

theorem guarded_poly : ComputableInPolyTime guarded C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite image_poly (const (encOut := C) (image rejectingSource))

def Unstable : Set (CNF Nat) := {f | ¬ Stable f}
def StableProblem : Set (CNF Nat) := {f | Stable f}

private theorem instability_has_witness {f : CNF Nat} :
    f ∈ Unstable ↔ ∃ a, f.evalNAE a = true ∧ f.evalNAE (flipProbe a) = false := by
  classical
  change (¬ ∀ a, f.evalNAE a = true → f.evalNAE (flipProbe a) = true) ↔ _
  simp only [not_forall,Bool.not_eq_true,exists_prop]

def flipLiteral (l : Literal Nat) : Literal Nat := (l.1,l.2 ^^ (l.1 == 2))

def flipFormula (f : CNF Nat) : CNF Nat := f.map (List.map flipLiteral)

private theorem read_flip_literal (a : Nat → Bool) (l : Literal Nat) :
    (flipLiteral l).eval a = l.eval (flipProbe a) := by
  obtain ⟨x,b⟩ := l
  by_cases hit : x = 2
  · subst x
    cases b <;> cases atX : a 2 <;> simp [flipLiteral,flipProbe,Literal.eval,atX]
  · have off : (x == 2) = false := Bool.eq_false_iff.mpr (fun eq => hit (beq_iff_eq.mp eq))
    simp [flipLiteral,flipProbe,Literal.eval,hit,off]

private theorem read_flip_row (a : Nat → Bool) (row : Clause Nat) :
    Clause.eval a (row.map flipLiteral) = row.eval (flipProbe a) := by
  induction row with
  | nil => rfl
  | cons l r ih => simp only [List.map_cons,Clause.eval_cons,read_flip_literal,ih]

private theorem read_flip_formula (a : Nat → Bool) (f : CNF Nat) :
    (flipFormula f).eval a = f.eval (flipProbe a) := by
  induction f with
  | nil => rfl
  | cons r f ih => simp only [flipFormula,List.map_cons,CNF.eval_cons,read_flip_row,
      show CNF.eval a (f.map (List.map flipLiteral)) = CNF.eval (flipProbe a) f from ih]

theorem read_flip_formula_nae (a : Nat → Bool) (f : CNF Nat) :
    (flipFormula f).evalNAE a = f.evalNAE (flipProbe a) := by
  have commutes : flipProbe (fun x => !(a x)) = fun x => !(flipProbe a x) := by
    funext x
    by_cases hit : x = 2 <;> simp [flipProbe,hit]
  simp only [CNF.evalNAE,read_flip_formula,commutes]

private theorem formula_flip_vars (f : CNF Nat) : (flipFormula f).vars = f.vars := by
  simp [flipFormula,CNF.vars,Function.comp_def,List.map_map,flipLiteral]

def checkWitness (p : CNF Nat × List Bool) : Bool :=
  NAESAT.verifier p && !(NAESAT.verifier (flipFormula p.1,p.2))

private theorem check_witness_exact (f : CNF Nat) (w : List Bool) :
    checkWitness (f,w) = true ↔
      f.evalNAE (SAT.assignment f w) = true ∧ f.evalNAE (flipProbe (SAT.assignment f w)) = false := by
  have same : SAT.assignment (flipFormula f) w = SAT.assignment f w := by
    funext x
    simp only [SAT.assignment,formula_flip_vars]
  simp only [checkWitness,NAESAT.verifier,same,read_flip_formula_nae,Bool.and_eq_true,Bool.not_eq_true']

private theorem flip_literal_poly : ComputableInPolyTime flipLiteral L L := by
  let detected := beq (fst N B) (const (encOut := N) 2)
  exact (fst N B).prod (bool_xor.comp ((snd N B).prod detected))

private theorem flip_formula_poly : ComputableInPolyTime flipFormula C C :=
  map (map flip_literal_poly)

theorem witness_poly : ComputableInPolyTime checkWitness Cert B := by
  let query := (flip_formula_poly.comp (fst C encBits)).prod (snd C encBits)
  exact bool_and' NAESAT.computableInPolyTime_verifier
    (bool_not.comp (NAESAT.computableInPolyTime_verifier.comp query))

theorem unstable_mem_NP : Unstable ∈ NP encCNF := by
  refine ⟨Polynomial.X,checkWitness,witness_poly,IsVerifier.of_padding ?_ ?_⟩
  · intro f w _ accepted
    exact instability_has_witness.mpr ⟨_,(check_witness_exact f w).mp accepted⟩
  · intro f defect
    obtain ⟨a,model,broken⟩ := instability_has_witness.mp defect
    refine ⟨f.vars.map a,by simpa using SAT.length_vars_le f,fun pad => ?_⟩
    let w := f.vars.map a ++ List.replicate pad false
    have agrees (x : Nat) (used : x ∈ f.vars) : SAT.assignment f w x = a x :=
      SAT.assignment_vars_map_append f a (List.replicate pad false) used
    have flipped (x : Nat) (used : x ∈ f.vars) : flipProbe (SAT.assignment f w) x = flipProbe a x :=
      by simp only [flipProbe,agrees x used]
    exact (check_witness_exact f w).mpr
      ⟨(CNF.evalNAE_congr agrees).trans model,(CNF.evalNAE_congr flipped).trans broken⟩

theorem unstable_npComplete : NPComplete encCNF Unstable :=
  ⟨unstable_mem_NP,EUThreeSAT_npHard.trans ⟨guarded,guarded_poly,fun f => (guarded_unstable_iff f).symm⟩⟩

theorem stable_coNPComplete : coNPComplete encCNF StableProblem := by
  classical
  have complement : StableProblem = Unstableᶜ := by ext f; simp [StableProblem,Unstable]
  rw [complement]
  exact unstable_npComplete.compl

theorem P_eq_NP_if_decides_promised_symmetry (test : CNF Nat → Bool)
    (time : ComputableInPolyTime test C B)
    (exact : ∀ f, f.IsExactThreeDistinct → f.NAESatisfiable → f.vars.count 2 = 1 → (test f = true ↔ Stable f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !test (guarded f),bool_not.comp (time.comp guarded_poly),fun f => ?_⟩
    obtain ⟨good,model,single⟩ := guarded_in_promise f
    have invert (b : Bool) : b ≠ true ↔ (!b) = true := by cases b <;> decide
    exact (guarded_unstable_iff f).symm.trans
      ((not_congr (exact _ good model single)).symm.trans (invert _))
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

#print axioms guarded_poly
#print axioms witness_poly
#print axioms unstable_mem_NP
#print axioms unstable_npComplete
#print axioms stable_coNPComplete
#print axioms P_eq_NP_if_decides_promised_symmetry

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
