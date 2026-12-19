import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCoverNative
import ResidualAffinePhaseMaskSeedBinaryNative
import ResidualAffineBinaryPacketsSolve

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

def rawCompile (q : Query) : Option (CNF Nat) := SeedBinary.compile (AffineRelativeBasis.project q)

def compile (q : Query) : Option (CNF Nat) := (rawCompile q).map List.dedup

theorem compile_exact (q : Query) (f : CNF Nat) (hit : compile q=some f) :
    f.Satisfiable↔Satisfiable q := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have same : CNF.Satisfiable raw.dedup↔CNF.Satisfiable raw := by
    simp only [CNF.Satisfiable,CNF.eval_eq_true_iff,List.mem_dedup]
  exact same.trans ((SeedBinary.compile_exact found).trans (AffineRelativeBasis.project_sat q))

theorem compile_width (q : Query) (f : CNF Nat) (hit : compile q=some f) :
    ∀ r∈f,r.length≤2 := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact fun r rm=>SeedBinary.compile_width found r (List.mem_dedup.mp rm)

theorem raw_compile_count (q : Query) (f : CNF Nat) (hit : rawCompile q=some f) :
    f.length≤4*q.2.length+1 := by
  let p := AffineRelativeBasis.project q
  let g := SeedBinary.extend p
  change (if (SignedAffineStamps.analyze g).1 then SeedBinary.translate p.2 (SeedBinary.data g) else some [[]])=some f at hit
  split at hit
  · have len := SeedBinary.translate_count hit
    exact len.trans (by change 4*q.2.length≤_; omega)
  · obtain rfl := Option.some.inj hit
    simp

theorem compile_count (q : Query) (f : CNF Nat) (hit : compile q=some f) :
    f.length≤4*q.2.length+1 := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (List.dedup_sublist _).length_le.trans (raw_compile_count q raw found)

def decideCompiled (gate : Bool) (q : Query) : Option Bool :=
  match compile q with
  | none=>none
  | some f=>if TwoSAT.solve f then if gate then some true else none else some false

theorem decide_compiled_exact (gate : Bool) (q : Query) (P : Prop)
    (sound : P→Satisfiable q) (complete : gate=true→Satisfiable q→P)
    (b : Bool) (hit : decideCompiled gate q=some b) : b=true↔P := by
  cases h : compile q with
  | none => simp [decideCompiled,h] at hit
  | some f =>
    have eq : TwoSAT.solve f=true↔Satisfiable q :=
      ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (compile_width q f h))).trans (compile_exact q f h)
    cases ans : TwoSAT.solve f with
    | false =>
      have bf : b=false := by simpa [decideCompiled,h,ans] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun p=>Bool.false_ne_true (ans.symm.trans (eq.mpr (sound p))))
    | true =>
      cases good : gate with
      | false => simp [decideCompiled,h,ans,good] at hit
      | true =>
        have bt : b=true := by simpa [decideCompiled,h,ans,good] using hit.symm
        subst b
        exact iff_of_true rfl (complete good (eq.mp ans))

def finish (cap : Nat) (rows : TallyRows) (p : TagCover.Plan) : Option Bool :=
  (TagCover.finish cap rows p).orElse (fun _=>decideCompiled (TagCover.covers rows p.1) (TagCover.query p))

def solve (cap : Nat) (s : TallyState) : Option Bool := finish cap s.2 (TagCover.plan cap s)

theorem solve_retains (cap : Nat) (s : TallyState) (b : Bool) (hit : TagCover.solve cap s=some b) :
    solve cap s=some b := by
  change (TagCover.solve cap s).orElse (fun _=>decideCompiled (TagCover.covers s.2 (TagCover.plan cap s).1) (TagCover.query (TagCover.plan cap s)))=some b
  simp [hit]

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  cases old : TagCover.solve cap s with
  | some c =>
    have same : c=b := Option.some.inj ((solve_retains cap s c old).symm.trans hit)
    exact same ▸ TagCover.solve_exact cap s c valid old
  | none =>
    have found : decideCompiled (TagCover.covers s.2 (TagCover.plan cap s).1) (TagCover.query (TagCover.plan cap s))=some b := by
      change (TagCover.solve cap s).orElse (fun _=>decideCompiled (TagCover.covers s.2 (TagCover.plan cap s).1) (TagCover.query (TagCover.plan cap s)))=some b at hit
      simpa [old] using hit
    apply decide_compiled_exact _ _ _ ?_ ?_ b found
    · rintro ⟨a,fit⟩
      exact TagCover.query_sound cap s valid a fit
    · intro gate
      exact (TagCover.query_exact cap s valid gate).mp

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair B B
private abbrev Ks := encList K
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev R := encPair T (encPair T Ks)
private abbrev Cs := encList (encPair R B)
private abbrev Pl := encPair Cs G
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev X := encPair U S
private abbrev O := encOption B

theorem raw_compile_poly : ComputableInPolyTime rawCompile Q (encOption C) :=
  SeedBinary.compile_poly.comp BatchRepair.expose_poly

theorem compile_poly : ComputableInPolyTime compile Q (encOption C) := by
  have dedup : ComputableInPolyTime (fun p : Query×CNF Nat=>p.2.dedup) (encPair Q C) C :=
    (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (snd Q C)
  exact optionMapWithInput (f:=fun (_ : Query) (f : CNF Nat)=>f.dedup) raw_compile_poly dedup

attribute [local irreducible] compile TwoSAT.solve in
theorem decide_compiled_poly : ComputableInPolyTime (fun z : Bool×Query=>decideCompiled z.1 z.2) (encPair B Q) O := by
  let q := snd B Q
  let found := compile_poly.comp q
  let gate := (fst (encPair B Q) C).fst'
  let sat := TwoSAT.computableInPolyTime_solve.comp (snd (encPair B Q) C)
  let answer := sat.ite (gate.ite (const (encOut:=O) (some true)) (const none)) (const (some false))
  apply (optionElimWithInput (body:=fun (z : Bool×Query) f=>if TwoSAT.solve f then if z.1 then some true else none else some false)
    found (const (encOut:=O) none) answer).of_enc_eq
  intro z
  cases h : compile z.2 <;> simp [decideCompiled,Function.comp_apply,h]

attribute [local irreducible] TagCover.finish decideCompiled in
theorem finish_poly : ComputableInPolyTime (fun z : Nat×TallyRows×TagCover.Plan=>finish z.1 z.2.1 z.2.2)
    (encPair U (encPair Ts Pl)) O := by
  let ctx := snd U (encPair Ts Pl)
  let gate := TagCover.covers_poly.comp (ctx.fst'.prod ctx.snd'.fst')
  let q := TagCover.query_poly.comp ctx.snd'
  let fallback := decide_compiled_poly.comp (gate.prod q)
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyRows×TagCover.Plan) b=>some b)
    TagCover.finish_poly fallback ((optionSome B).comp (snd (encPair U (encPair Ts Pl)) B))).of_enc_eq
  intro z
  cases h : TagCover.finish z.1 z.2.1 z.2.2 <;> simp [finish,h]

attribute [local irreducible] finish TagCover.plan in
theorem solve_poly : ComputableInPolyTime (fun z : Nat×TallyState=>solve z.1 z.2) X O :=
  finish_poly.comp ((fst U S).prod ((snd U S).snd'.prod TagCover.plan_poly))

def solveMask (s : MaskState) : Option Bool := solve (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact _ _ b (CombinedJoint.mask_run_valid s) hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O :=
  solve_poly.comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O :=
  solve_mask_poly.comp Global.reduce_poly

#print axioms compile_exact
#print axioms compile_count
#print axioms compile_poly
#print axioms solve_exact
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagBasis

