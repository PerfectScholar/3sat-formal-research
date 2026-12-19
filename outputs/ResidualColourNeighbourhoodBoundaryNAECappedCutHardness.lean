import ResidualColourNeighbourhoodBoundaryNAECappedCutFixed
import ResidualColourNeighbourhoodBoundaryNAECappedCutProjection

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness (source_shape source_exact)
open FiveBoundary (Names)

set_option maxRecDepth 22500
set_option maxHeartbeats 8200000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev K := encList N

private theorem shifted_poly (pins cap : Nat) : ComputableInPolyTime (shifted pins cap) C C :=
  CNF.computableInPolyTime_relabel (binary_add' id' (const (offset pins cap)))

private theorem spoke_poly :
    ComputableInPolyTime (fun d : Nat × Nat => spoke d.1 d.2) (encPair N N) R := by
  let x := fst N N
  let i := snd N N
  let hub := binary_add' i i
  let next := binary_add' hub (const 1)
  let first := x.prod (const (encOut := B) true)
  let second := hub.prod (const (encOut := B) true)
  let third := next.prod (const (encOut := B) true)
  exact (cons' first (cons' second (cons' third (const (encOut := R) [])))).of_enc_eq (fun d => by
    simp [spoke,two_mul])

theorem pad_poly (pins cap : Nat) : ComputableInPolyTime (pad pins cap) C C := by
  let names := listAppend' (const (encIn := C) (encOut := K) (reserves pins cap))
    ((CNF.computableInPolyTime_distinctVars N).comp (shifted_poly pins cap))
  let star := mapWithInput (f := spoke) (const (encIn := N) (encOut := K) (List.range (pairCount pins))) spoke_poly
  have shell : ComputableInPolyTime (padding pins cap) C C :=
    flatMapWithInput (f := fun (_ : Formula) x => (List.range (pairCount pins)).map (spoke x))
      names (star.comp (snd C N))
  exact listAppend' (shifted_poly pins cap) shell

def hardImage (f : Formula) : Formula := pad 5 8 (Quotient.Closure.terminalImage f)

theorem hardImage_poly : ComputableInPolyTime hardImage C C :=
  (pad_poly 5 8).comp Quotient.Closure.terminal_image_poly

theorem hardImage_shape (f : Formula) : (hardImage f).IsExactThreeDistinct :=
  pad_shape (source_shape NAE.PairedPivot.fanoWire f)

theorem hardImage_positive (f : Formula) : OneSAT.positiveCheck (hardImage f) = true :=
  pad_positive (Quotient.Closure.terminal_image_positive f)

theorem hardImage_exact (f : Formula) : (hardImage f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (pad_sat 5 8 _).trans (source_exact ..)

theorem hardImage_undecided (f : Formula) : AffineSubsumption.solveBoard ([],hardImage f) = none :=
  board_undecided (Quotient.Closure.terminalImage f) (by decide)
    (Quotient.Closure.terminal_image_positive f) (source_shape NAE.PairedPivot.fanoWire f)

theorem hardImage_projection (f : Formula) (outside : Nat → Bool) :
    ExtendsBoundary (hardImage f) fixedPorts outside ↔ f ∈ PositiveOneInExactThreeSAT :=
  (fixed_ports_cube (Quotient.Closure.terminalImage f) outside).trans (source_exact ..)

def stalledSyntax (f : Formula) : Bool :=
  EUThreeSAT.syntaxCheck f && !(AffineSubsumption.solveBoard ([],f)).isSome

def StalledLanguage : Set Formula :=
  {f | f.IsExactThreeDistinct ∧ AffineSubsumption.solveBoard ([],f) = none ∧ f.NAESatisfiable}

theorem stalled_syntax_exact (f : Formula) :
    stalledSyntax f = true ↔ f.IsExactThreeDistinct ∧ AffineSubsumption.solveBoard ([],f) = none := by
  cases answer : AffineSubsumption.solveBoard ([],f) <;> simp [stalledSyntax,EUThreeSAT.syntaxCheck_iff,answer]

theorem stalled_syntax_poly : ComputableInPolyTime stalledSyntax C B := by
  let run := AffineSubsumption.solveBoard_poly.comp ((const []).prod (id' (encIn := C)))
  exact bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (bool_not.comp (optionIsSome run))

theorem stalled_npComplete : NPComplete C StalledLanguage := by
  constructor
  · apply mem_NP_of_guard stalled_syntax_poly NAESAT.mem_NP
    intro f
    change (f.IsExactThreeDistinct ∧ AffineSubsumption.solveBoard ([],f) = none ∧ f.NAESatisfiable) ↔
      (stalledSyntax f = true ∧ f.NAESatisfiable)
    rw [stalled_syntax_exact,and_assoc]
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨hardImage,hardImage_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔
      (hardImage f).IsExactThreeDistinct ∧ AffineSubsumption.solveBoard ([],hardImage f) = none ∧
        (hardImage f).NAESatisfiable
    rw [and_iff_right (hardImage_shape f),and_iff_right (hardImage_undecided f),hardImage_exact]

def zeroProjectionLanguage : Set Formula :=
  {f | (∀ row ∈ f, row.length ≤ 3) ∧ ExtendsBoundary f fixedPorts (fun _ => false)}

private def fixedEqualities : Formula :=
  ([7,8,9,10] : Names).map (fun i => [(6,true),(i,false)])

private theorem fixed_equalities_exact (a : Nat → Bool) :
    fixedEqualities.evalNAE a = true ↔ ∀ x ∈ fixedPorts, a x = a 6 := by
  rw [models_iff]
  simp only [fixedEqualities,List.forall_mem_map]
  have pair (i : Nat) : Mix a [(6,true),(i,false)] ↔ a i = a 6 := by
    rw [ParityClosure.binary_exact]
    change ((a 6 ^^ a i) = false) ↔ a i = a 6
    cases a 6 <;> cases a i <;> decide
  simp only [pair]
  constructor
  · intro tied x seen
    rcases List.mem_cons.mp seen with rfl | old
    · rfl
    · exact tied x old
  · intro all i seen
    exact all i (List.mem_cons_of_mem _ seen)

def fixZero (f : Formula) : Formula := f ++ fixedEqualities

theorem fixZero_sat (f : Formula) : (fixZero f).NAESatisfiable ↔ ExtendsBoundary f fixedPorts (fun _ => false) := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨left,right⟩ := (FourBoundary.Affine.Joint.Mixed.nae_append ..).mp model
    have tied := (fixed_equalities_exact a).mp right
    cases anchor : a 6
    · exact ⟨a,fun x hx => (tied x hx).trans anchor,left⟩
    · exact ⟨fun v => !a v,fun x hx => by simp [tied x hx,anchor],by simpa using left⟩
  · rintro ⟨a,off,model⟩
    have atSix := off 6 (by simp [fixedPorts])
    exact ⟨a,(FourBoundary.Affine.Joint.Mixed.nae_append ..).mpr
      ⟨model,(fixed_equalities_exact a).mpr (fun x hx => (off x hx).trans atSix.symm)⟩⟩

theorem zero_projection_npComplete : NPComplete C zeroProjectionLanguage := by
  constructor
  · have polynomial : ComputableInPolyTime fixZero C C := listAppend' id' (const fixedEqualities)
    have reduction : PolyTimeReducible C C zeroProjectionLanguage NAEThreeSAT := by
      refine ⟨fixZero,polynomial,fun f => ?_⟩
      change ((∀ r ∈ f, r.length ≤ 3) ∧ ExtendsBoundary f fixedPorts (fun _ => false)) ↔
        ((∀ r ∈ fixZero f, r.length ≤ 3) ∧ (fixZero f).NAESatisfiable)
      rw [fixZero_sat]
      have widths : (∀ r ∈ fixZero f, r.length ≤ 3) ↔ ∀ r ∈ f, r.length ≤ 3 := by
        change (∀ r ∈ f ++ fixedEqualities, r.length ≤ 3) ↔ _
        rw [List.forall_mem_append]
        apply and_iff_left
        intro r used
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
        exact Nat.le_succ 2
      rw [widths]
    exact reduction.mem_NP NAEThreeSAT_npComplete.1
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨hardImage,hardImage_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔
      (∀ r ∈ hardImage f, r.length ≤ 3) ∧ ExtendsBoundary (hardImage f) fixedPorts (fun _ => false)
    rw [and_iff_right (fun r used => ((hardImage_shape f) r used).1.le),hardImage_projection]

#print axioms pad_poly
#print axioms hardImage_undecided
#print axioms hardImage_projection
#print axioms stalled_npComplete
#print axioms zero_projection_npComplete

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
