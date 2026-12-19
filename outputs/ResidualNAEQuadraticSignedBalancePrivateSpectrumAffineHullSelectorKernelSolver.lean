import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelCache

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyState encTallyState encVector)
open Gram (Vector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open Iteration (Feasible evalInteger evalInteger_exact)
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2600000

def raw (vs : System) : Energy := (-diagonal vs,edges vs)

def energy (vs : System) : Energy := Budget.normalize (raw vs)

theorem energy_exact (vs : System) : Feasible (energy vs)↔∃ a,Satisfies vs a := by
  have pointwise (a : Nat→Bool) : energyCost a (raw vs).2≤((raw vs).1:ℚ)↔Satisfies vs a := by
    change _↔∀ v∈vs,Gram.read a v=0
    rw [←evalInteger_exact,←squares_zero]
    have eq := total_read vs a
    change (evalInteger (edges vs) a:ℚ)≤((-diagonal vs:Int):ℚ)↔_
    exact_mod_cast (show evalInteger (edges vs) a≤-diagonal vs↔_ by omega)
  exact (exists_congr (fun a=>Budget.normalize_exact a (raw vs))).trans (exists_congr pointwise)

def emptySystem (vs : System) : Bool := vs.all List.isEmpty

theorem empty_sat (vs : System) (h : emptySystem vs=true) : ∃ a,Satisfies vs a := by
  refine ⟨fun _=>false,fun v vm=>?_⟩
  have nil := List.isEmpty_iff.mp (List.all_eq_true.mp h v vm)
  rw [nil]
  rfl

def finish (k : Nat) (vs : System) : Option Bool :=
  if emptySystem vs then some true else AffineHull.Centered.Restriction.oracle k (energy vs)

theorem finish_exact (k : Nat) (vs : System) (b : Bool) (hit : finish k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  by_cases h : emptySystem vs=true
  · have eq : b=true := by simpa [finish,h] using hit.symm
    exact iff_of_true eq (empty_sat vs h)
  · exact (AffineHull.Centered.Restriction.oracle_exact k _ b (by simpa [finish,h] using hit)).trans (energy_exact vs)

def prepare (vs : System) : Context := (names vs,basis vs)

def runPrepared (k : Nat) (ctx : Context) (vs : System) : Option Bool :=
  if bad ctx.2 ctx.1.length then some false else finish k (compressedCached ctx vs)

def runSystem (k : Nat) (vs : System) : Option Bool := runPrepared k (prepare vs) vs

theorem run_exact (k : Nat) (vs : System) (b : Bool) (hit : runSystem k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  by_cases h : bad (basis vs) (names vs).length=true
  · have eq : b=false := by simpa [runSystem,runPrepared,prepare,h] using hit.symm
    subst b
    exact iff_of_false (by decide) (bad_reject vs h)
  · have result : finish k (compressedCached (names vs,basis vs) vs)=some b := by
      simpa [runSystem,runPrepared,prepare,h] using hit
    have exactResult := finish_exact k _ b result
    rw [compressed_cached_exact] at exactResult
    exact exactResult.trans (compressed_exact vs)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev S := encTallyState
private abbrev Ns := encList N
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev E := encEnergy
private abbrev X := encPair U S

theorem raw_poly : ComputableInPolyTime raw Vs E :=
  (intBin_neg.comp diagonal_poly).prod edges_poly

theorem energy_poly : ComputableInPolyTime energy Vs E :=
  CliqueBalance.Recover.normalize_poly.comp raw_poly

theorem empty_system_poly : ComputableInPolyTime emptySystem Vs B := by
  have test : ComputableInPolyTime (fun p : System×Vector=>p.2.isEmpty) (encPair Vs V) B :=
    (listIsEmpty' (encPair N I)).comp (snd Vs V)
  exact allWithInput (test:=fun (_ : System) (v : Vector)=>v.isEmpty) (id' (encIn:=Vs)) test

attribute [local irreducible] emptySystem energy AffineHull.Centered.Restriction.oracle in
theorem finish_poly (k : Nat) : ComputableInPolyTime (finish k) Vs O :=
  empty_system_poly.ite (const (some true)) ((AffineHull.Centered.Restriction.oracle_poly k).comp energy_poly)

theorem prepare_poly : ComputableInPolyTime prepare Vs C := names_poly.prod basis_poly

attribute [local irreducible] bad compressedCached finish in
theorem run_prepared_poly (k : Nat) : ComputableInPolyTime
    (fun p : Context×System=>runPrepared k p.1 p.2) (encPair C Vs) O := by
  let ctx := fst C Vs
  let count := (length_list N).comp ctx.fst'
  let reject := bad_poly.comp (ctx.snd'.prod count)
  exact reject.ite (const (some false)) ((finish_poly k).comp compressed_cached_poly)

attribute [local irreducible] runPrepared prepare in
theorem run_poly (k : Nat) : ComputableInPolyTime (runSystem k) Vs O :=
  (run_prepared_poly k).comp (prepare_poly.prod id')

def decideState (k : Nat) (s : TallyState) : Option Bool := runSystem k (Progression.directVectors s)

theorem decide_state_exact (k : Nat) (s : TallyState) (b : Bool) (hit : decideState k s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  have h := run_exact k _ b hit
  rw [Progression.direct_vectors_exact] at h
  exact h.trans (Progression.vectors_exact s)

theorem decide_state_poly (k : Nat) : ComputableInPolyTime (decideState k) S O :=
  (run_poly k).comp Progression.direct_vectors_poly

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (decideState k s).orElse (fun _=>Progression.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : decideState k s with
  | none => exact Progression.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact decide_state_exact k s b h

attribute [local irreducible] Progression.solve decideState in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((decide_state_poly k).comp (snd U S)) (Progression.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : decideState k p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) :
    b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

#print axioms energy_exact
#print axioms finish_exact
#print axioms run_exact
#print axioms prepare_poly
#print axioms run_poly
#print axioms decide_state_exact
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

