import ModThreeResidueLocalFiber
import CslibFrontier.Logics.Propositional.CNF.ExactOne.Compile

/-! A constructive control for all three gates, using the existing exact-one
compiler and retaining the boundary through compact name numbering. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (sumAt columns)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 6700000
set_option maxRecDepth 20000

def forbiddenRow (b : Boundary) : Clause (Fin 3) := [(0,!b.1),(1,!b.2.1),(2,!b.2.2)]

def source (pole : F) : CNF (Fin 3) :=
  let cube : List Boundary :=
    [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
      (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
  (cube.filter (fun b => bit b.1 + bit b.2.1 + bit b.2.2 == pole)).map forbiddenRow

theorem source_width (pole : F) : ∀ r ∈ source pole,r.length ≤ 3 := by
  intro r used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl 3

theorem source_bound : ∀ pole : F,(source pole).length ≤ 3 := by decide +kernel

private theorem eval_cube : ∀ pole : F,∀ x y z : Bool,
    (source pole).eval ![x,y,z] = true ↔ Allowed pole x y z := by
  decide +kernel

theorem source_exact (pole : F) (a : Fin 3 → Bool) :
    (source pole).eval a = true ↔ Allowed pole (a 0) (a 1) (a 2) := by
  have tab : ![a 0,a 1,a 2] = a := by funext i; fin_cases i <;> rfl
  simpa only [tab] using eval_cube pole (a 0) (a 1) (a 2)

private theorem source_present : ∀ pole : F,∀ v : Fin 3,v ∈ (source pole).vars := by
  decide +kernel

def positivePacket (pole : F) : CNF Nat := PositiveExactOneCompile.formula (source pole)

private def inherited (v : Fin 3) : PositiveExactOneCompile.Variable (Fin 3) := .inl (.inl v)

private def compactIndex (f : CNF (PositiveExactOneCompile.Variable (Fin 3)))
    (v : PositiveExactOneCompile.Variable (Fin 3)) : Nat :=
  @List.idxOf _ instBEqOfDecidableEq v f.vars

def boundaryName (pole : F) (v : Fin 3) : Nat :=
  compactIndex (PositiveExactOneCompile.rawFormula (source pole)) (inherited v)

private theorem inherits (pole : F) (v : Fin 3) :
    inherited v ∈ (PositiveExactOneCompile.rawFormula (source pole)).vars :=
  PositiveExactOne.sourceVariable_mem_formula
    ((FromSAT.inl_mem_vars_formula (source pole) (source_width pole) v).mpr (source_present pole v))

theorem positive_packet_shape (pole : F) : (positivePacket pole).IsExactThreeDistinct ∧
    OneSAT.positiveCheck (positivePacket pole) = true := by
  exact ⟨fun c hc => ⟨PositiveExactOneCompile.width_formula _ c hc,
    PositiveExactOneCompile.nodup_formula _ c hc⟩,
    (OneSAT.positiveCheck_iff _).mpr (PositiveExactOneCompile.positive_formula _)⟩

theorem positive_packet_bound (pole : F) : (positivePacket pole).length ≤ 507 :=
  (PositiveExactOneCompile.length_formula_le _).trans (Nat.mul_le_mul_left 169 (source_bound pole))

theorem positive_packet_with_names_poly : ComputableInPolyTime
    (fun p : F => (positivePacket p,boundaryName p 0,boundaryName p 1,boundaryName p 2))
    encElem (encPair encCNF (encPair encNat (encPair encNat encNat))) :=
  .of_finite _

private theorem read_compact_model {pole : F} {a : Nat → Bool} (h : (positivePacket pole).evalOne a = true) :
    let raw := PositiveExactOneCompile.rawFormula (source pole)
    raw.evalOne (a ∘ compactIndex raw) = true := by
  dsimp only
  change (PositiveExactOneCompile.rawFormula (source pole)).compact.evalOne a = true at h
  rw [CNF.compact,CNF.evalOne_relabel] at h
  exact h

def packetWitness (pole : F) (b : Boundary) (i : Nat) : Bool :=
  let f := source pole
  let raw := PositiveExactOneCompile.rawFormula f
  let signed := FromSAT.assignment f ![b.1,b.2.1,b.2.2]
  let solved := PositiveExactOne.extend (FromSAT.formula f) signed
  raw.vars[i]?.elim false solved

theorem packet_witness_exact {pole : F} {b : Boundary} (allowed : Allowed pole b.1 b.2.1 b.2.2) :
    packetWitness pole b (boundaryName pole 0) = b.1 ∧
    packetWitness pole b (boundaryName pole 1) = b.2.1 ∧
    packetWitness pole b (boundaryName pole 2) = b.2.2 ∧
    (positivePacket pole).evalOne (packetWitness pole b) = true := by
  let f := source pole
  let raw := PositiveExactOneCompile.rawFormula f
  let sourceAssignment : Fin 3 → Bool := ![b.1,b.2.1,b.2.2]
  let signed := FromSAT.assignment f sourceAssignment
  let solved := PositiveExactOne.extend (FromSAT.formula f) signed
  have rawModel : raw.evalOne solved = true := by
    change (PositiveExactOne.formula (FromSAT.formula f)).evalOne solved = true
    rw [PositiveExactOne.evalOne_formula_extend,FromSAT.evalOne_formula_assignment _ _ (source_width pole)]
    exact (eval_cube pole b.1 b.2.1 b.2.2).mpr allowed
  have reads (v : Fin 3) : packetWitness pole b (boundaryName pole v) = sourceAssignment v := by
    change (raw.vars[compactIndex raw (inherited v)]?).elim false solved = _
    rw [show raw.vars[compactIndex raw (inherited v)]? = some (inherited v) from
      @List.getElem?_idxOf _ instBEqOfDecidableEq _ _ _ (inherits pole v)]
    rfl
  exact ⟨reads 0,reads 1,reads 2,(CNF.evalOne_compact raw solved).trans rawModel⟩

theorem positive_packet_exact (pole : F) :
    ExactBoundary (positivePacket pole) pole (boundaryName pole 0) (boundaryName pole 1)
      (boundaryName pole 2) := by
  intro x y z
  let f := source pole
  let raw := PositiveExactOneCompile.rawFormula f
  constructor
  · intro allowed
    exact ⟨packetWitness pole (x,y,z),packet_witness_exact (b := (x,y,z)) allowed⟩
  · rintro ⟨a,hx,hy,hz,solved⟩
    have rawModel : raw.evalOne (a ∘ compactIndex raw) = true := read_compact_model solved
    let read (v : Fin 3) := a (boundaryName pole v)
    let signed (v : FromSAT.Variable (Fin 3)) := a (compactIndex raw (.inl v))
    have signedModel : (FromSAT.formula f).evalOne signed = true :=
      PositiveExactOne.evalOne_of_formula (FromSAT.formula f) (a ∘ compactIndex raw) rawModel
    have base : f.eval read = true := FromSAT.formula_sound f (source_width pole) signed signedModel
    have allowed := (source_exact pole read).mp base
    change Allowed pole (a (boundaryName pole 0)) (a (boundaryName pole 1))
      (a (boundaryName pole 2)) at allowed
    rwa [hx,hy,hz] at allowed

theorem positive_packet_boolean_unique (pole : F) (a b : Nat → Bool)
    (ha : (positivePacket pole).evalOne a = true) (hb : (positivePacket pole).evalOne b = true)
    (same : ∀ i : Fin 3,a (boundaryName pole i) = b (boundaryName pole i)) :
    ∀ i ∈ (positivePacket pole).vars,a i = b i := by
  let f := source pole
  let raw := PositiveExactOneCompile.rawFormula f
  let readA := a ∘ compactIndex raw
  let readB := b ∘ compactIndex raw
  let signed := FromSAT.formula f
  have ma : raw.evalOne readA = true := read_compact_model ha
  have mb : raw.evalOne readB = true := read_compact_model hb
  let sa (v : FromSAT.Variable (Fin 3)) := readA (.inl v)
  let sb (v : FromSAT.Variable (Fin 3)) := readB (.inl v)
  have msa : signed.evalOne sa = true := PositiveExactOne.evalOne_of_formula signed readA ma
  have msb : signed.evalOne sb = true := PositiveExactOne.evalOne_of_formula signed readB mb
  have signedAgrees : ∀ v ∈ signed.vars,sa v = sb v :=
    (FromSAT.assignments_agree_iff f (source_width pole) sa sb msa msb).mp (fun v _ => same v)
  have rawAgrees : ∀ v ∈ raw.vars,readA v = readB v :=
    (PositiveExactOne.assignments_agree_iff (φ := signed) ma mb).mpr signedAgrees
  intro i hi
  change i ∈ raw.compact.vars at hi
  rw [CNF.compact,CNF.vars_relabel] at hi
  change i ∈ raw.vars.map (compactIndex raw) at hi
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp hi
  exact rawAgrees v used

theorem positive_packet_has_direction (pole : F) :
    ∃ d : Nat → F,d (boundaryName pole 0) = 0 ∧ d (boundaryName pole 1) = 0 ∧
      d (boundaryName pole 2) = 0 ∧
      (∀ t ∈ triples (positivePacket pole),
        sumAt t d = 0) ∧
      ∃ i ∈ columns (triples (positivePacket pole)),d i ≠ 0 :=
  nonzero_direction (positive_packet_shape pole).1 (positive_packet_shape pole).2 (positive_packet_exact pole)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift
