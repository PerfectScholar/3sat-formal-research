import ResidualImplicationSyndromeSharedSolve
import ResidualBinaryFramePolynomialNative
import ResidualPairProjectionSupportNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn labels_poly)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open BinaryFrameMonomials (Context encContext center_poly frameEval_poly closure_poly)
open PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3600000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev O := encOption B
private abbrev Opt := encOption Ns
private abbrev K := encContext
private abbrev S := encPair G K
private abbrev D := encPair Ns Ns
private abbrev I := encPair S Ns
private abbrev R := BatchBinary.encRow

theorem names_poly : ComputableInPolyTime names Q Ns :=
  listAppend' (labels_poly.comp (fst G C)) ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))

theorem prepare_poly : ComputableInPolyTime prepare Q S := by
  let f := snd G C
  let data := (f.prod (GuardImplicationTable.build_poly.comp f)).prod (center_poly.comp f)
  exact (fst G C).prod (data.prod names_poly)

private theorem flip_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Nat =>
      BinaryFrameMonomials.flip p.1.1 p.1.2.contains p.2) (encPair D N) B := by
  let p := fst D N
  let v := snd D N
  exact (bool_xor.comp ((contains p.fst' v).prod (contains p.snd' v))).of_enc_eq
    (fun p => by simp [BinaryFrameMonomials.flip,Bool.add_eq_xor])

private theorem checkRow_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Eqn =>
      (p.2.vars.map (BinaryFrameMonomials.flip p.1.1 p.1.2.contains)).sum == p.2.rhs)
      (encPair D E) B := by
  let R := encPair D E
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E Ns := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  let reads := flip_poly.comp ((fst R N).fst'.prod (snd R N))
  let bits := mapToBitsWithInput
    (f := fun (p : (Names × Names) × Eqn) v => BinaryFrameMonomials.flip p.1.1 p.1.2.contains v)
    (vars.comp (snd D E)) reads
  exact beq (XORSAT.computableInPolyTime_sum.comp bits) (rhs.comp (snd D E))

theorem check_poly :
    ComputableInPolyTime (fun p : Equations × (Names × Names) =>
      check p.1 (BinaryFrameMonomials.flip p.2.1 p.2.2.contains)) (encPair G D) B := by
  let V := encPair G D
  exact allWithInput (test := fun (p : Equations × (Names × Names)) (e : Eqn) =>
    (e.vars.map (BinaryFrameMonomials.flip p.2.1 p.2.2.contains)).sum == e.rhs)
    (fst G D) (checkRow_poly.comp ((fst V E).snd'.prod (snd V E)))

private theorem emit_poly :
    ComputableInPolyTime (fun p : Names × (Names × Names) =>
      p.1.filter (BinaryFrameMonomials.flip p.2.1 p.2.2.contains)) (encPair Ns D) Ns :=
  filterWithInput (test := fun (p : Names × (Names × Names)) v =>
    BinaryFrameMonomials.flip p.2.1 p.2.2.contains v)
    (fst Ns D) (flip_poly.comp ((fst (encPair Ns D) N).snd'.prod (snd (encPair Ns D) N)))

private theorem key_poly :
    ComputableInPolyTime (fun p : Context × Names => BinaryFrameMonomials.key p.1 p.2)
      (encPair K Ns) Opt := by
  let source := fst K Ns
  let model := (source.fst'.fst'.fst'.prod source.fst'.snd').prod closure_poly
  exact ((frameEval_poly.ite' ((optionSome Ns).comp (snd (encPair C Ns) Ns)) (const none)).comp model)

theorem attempt_poly :
    ComputableInPolyTime (fun p : Prepared × Names => attempt p.1 p.2) I Opt := by
  let p := (fst I Ns).fst'
  let drift := p.snd'.fst'.snd'.prod (snd I Ns)
  let test := check_poly.comp (p.fst'.prod drift)
  let output := emit_poly.comp (p.snd'.snd'.prod drift)
  let selected := key_poly.comp ((fst S Ns).snd'.prod (snd S Ns))
  refine (optionElimWithInput
    (body := fun (w : Prepared × Names) (changes : Names) =>
      let a := BinaryFrameMonomials.flip w.1.2.1.2 changes.contains
      if check w.1.1 a then some (w.1.2.2.filter a) else none)
    selected (const none) (test.ite' ((optionSome Ns).comp output) (const none))).of_enc_eq ?_
  intro w
  simp only [attempt,Function.comp_apply]
  cases BinaryFrameMonomials.key w.1.2 w.2 <;> rfl

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) S Opt :=
  findSome_poly ((PairProjectionSupport.lists_poly N k).comp (labels_poly.comp (fst G K))) attempt_poly

theorem fits_poly (k : Nat) : ComputableInPolyTime (fits k) Q B := by
  have each : ComputableInPolyTime (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2)
      (encPair Q R) B := unary_le' ((length_list (encPair N B)).comp (snd Q R)) (const 2)
  let binary := allWithInput
    (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd G C) each
  let small := unary_le' ((length_list E).comp (fst G C)) (const k)
  exact bool_and' binary small

theorem solveRaw_poly (k : Nat) : ComputableInPolyTime (solveRaw k) Q O := by
  have dead : ComputableInPolyTime inconsistent S B :=
    (id' (encIn := S)).snd'.fst'.fst'.snd'.fst'
  let solve := dead.ite' (const false) (optionIsSome (pick_poly k))
  exact (fits_poly k).ite' ((optionSome B).comp (solve.comp prepare_poly)) (const none)

private theorem solveGiven_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Equations => solveGiven k p.1 p.2) (encPair Q G) O := by
  let p := fst Q G
  let h := snd Q G
  let consistent := XORSAT.computableInPolyTime_solve.comp (listAppend' p.fst' h)
  let kept := AffineRelativeBasis.select_poly.comp (h.prod p.fst')
  exact consistent.ite' ((solveRaw_poly k).comp (kept.prod p.snd')) (const (some false))

private theorem project_poly : ComputableInPolyTime AffineRelativeBasis.project Q Q := by
  let hide := AffineAbsorption.hidden_poly.comp (id'.prod (const (encOut := Ns) []))
  exact (CanonicalResidual.PhaseJoin.AffineRows.project_poly.comp ((fst G C).prod hide)).prod (snd G C)

theorem solveRank_poly (k : Nat) : ComputableInPolyTime (solveRank k) Q O := by
  have each : ComputableInPolyTime (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2)
      (encPair Q R) B := unary_le' ((length_list (encPair N B)).comp (snd Q R)) (const 2)
  let width := allWithInput
    (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd G C) each
  let known := AffineFrameConsequences.hull_poly.comp (snd G C)
  exact width.ite' ((solveGiven_poly k).comp (project_poly.prod known)) (const none)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) C O := by
  let prepared := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := Ns) []))
  let fresh := (solveRank_poly k).comp prepared
  exact (optionElimWithInput (body := fun (f : CNF Nat) b => some b)
    fresh (BinaryFrameMonomials.decideCNF_poly k) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases h : solveRank k (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,h])

end CanonicalResidual.ImplicationSyndrome.SharedFrame
