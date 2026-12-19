import ResidualCyclicWindowAffineBranchClosureSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)

set_option maxHeartbeats 2800000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev W := encPair S B
private abbrev Y := encPair K S
private abbrev J := encPair K W
private abbrev P := encPair K G
private abbrev Q := encOption S
private abbrev O := encOption B

theorem names_poly : ComputableInPolyTime names S K := by
  let aff := AffineRows.labels_poly.comp (fst G F)
  let ordinary := ((map (fst N B)).comp (flatten L)).comp (snd G F)
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' aff ordinary)

attribute [local irreducible] AffineRows.normalize in
theorem normalized_poly : ComputableInPolyTime (fun p : Names × State => normalized p.1 p.2) Y S := by
  let s := snd K S
  exact (AffineRows.normalize_poly.comp ((fst K S).prod s.fst')).prod s.snd'

attribute [local irreducible] LeafContraction.pick LeafContraction.contract TwoBitContraction.pick normalized in
theorem update_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Names × State => update cap p.1 p.2) Y Q := by
  let s := snd K S
  let one := (LeafContraction.pick_poly cap).comp s
  let two := (TwoBitContraction.pick_poly cap).comp s
  let normalizedResult := normalized_poly.comp ((fst Y S).fst'.prod (snd Y S))
  let fallback := optionMapWithInput (f := fun (p : Names × State) s => normalized p.1 s) two normalizedResult
  let rewrite := LeafContraction.contract_poly.comp ((fst Y P).prod (snd Y P))
  let out := optionElimWithInput (body := fun (p : Names × State) (k : LeafContraction.Packet) =>
    some (LeafContraction.contract p.1 p.2 k.1 k.2)) one fallback ((optionSome S).comp rewrite)
  exact out.of_enc_eq (fun p => by
    dsimp only [Function.comp_apply,update]
    cases LeafContraction.pick cap p.2 <;> rfl)

attribute [local irreducible] update in
theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Names × Stage => tick cap p.1 p.2) J W := by
  let stage := snd K W
  let st := stage.fst'
  let move := (update_poly cap).comp ((fst K W).prod st)
  let next := optionElimWithInput (body := fun (_ : Names × Stage) (p : State) => (p,false)) move
    (st.prod (const (encOut := B) true)) ((snd J S).prod (const (encOut := B) false))
  exact stage.snd'.ite stage next

attribute [local irreducible] names normalized in
private theorem start_poly : ComputableInPolyTime start S W :=
  (normalized_poly.comp (names_poly.prod (id' (encIn := S)))).prod (const false)

private def limit (s : State) : Nat :=
  let n := (S s).length
  let v := (K (names s)).length
  4 * (5*n * (4*v+5)) + 2 * (n * (2*(n+8*v+10)+1)) + 4

private theorem history_bits {s : State} {spent : CNF Nat} {p : Stage}
    (past : History s spent p) (sub : spent <+: s.2) : (W p).length ≤ limit s := by
  let n := (S s).length
  let v := (K (names s)).length
  have baseEnc : (G s.1).length ≤ n := length_le_encPair_left G F s
  have bodyEnc : (F s.2).length ≤ n := length_le_encPair_right G F s
  have base : s.1.length ≤ n := (length_le_length_encList E s.1).trans baseEnc
  have body : s.2.length ≤ n := (length_le_length_encList R s.2).trans bodyEnc
  have spentLimit := sub.length_le.trans body
  have affineRows : p.1.1.length ≤ 5*n := by
    have hist := past.2.1
    omega
  have affEnc : (G p.1.1).length ≤ 5*n*(4*v+5) :=
    (AffineRows.board_size past.1.1).trans (Nat.mul_le_mul_right (4*v+5) affineRows)
  have each (r : Clause Nat) (hr : r ∈ p.1.2) : (R r).length ≤ n+8*v+10 := by
    rcases past.2.2.2 r hr with old | short
    · have small := (length_le_encList_of_mem R old).trans bodyEnc
      omega
    · have literalFits (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2*v+2 := by
        rcases l with ⟨w,b⟩
        have visible := past.1.2 (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)
        have enc : (N w).length ≤ v := length_le_encList_of_mem N visible
        change (encPair N B (w,b)).length ≤ 2*v+2
        rw [length_encPair]
        change 2 * (N w).length + 1 + (B b).length ≤ 2*v+2
        have flag : (B b).length = 1 := by cases b <;> rfl
        omega
      have rowCap := (length_encList_le L r literalFits).trans
        (Nat.mul_le_mul_right (2*(2*v+2)+1) short)
      change (R r).length ≤ 2*(2*(2*v+2)+1) at rowCap
      omega
  have bodyRows := past.2.2.1.trans body
  have bodyBits : (F p.1.2).length ≤ n*(2*(n+8*v+10)+1) :=
    (length_encList_le R p.1.2 each).trans (Nat.mul_le_mul_right (2*(n+8*v+10)+1) bodyRows)
  have flag : (B p.2).length = 1 := by cases p.2 <;> rfl
  change (W p).length ≤ 4*(5*n*(4*v+5)) + 2*(n*(2*(n+8*v+10)+1)) + 4
  simp only [W,S,length_encPair,flag]
  omega

attribute [local irreducible] tick start names in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S W := by
  have n : PolyBounded (fun s : State => (S s).length) (fun s => (S s).length) := PolyBounded.self
  have v := names_poly.polyBounded_length
  have a := ((PolyBounded.const 5).mul n).mul (((PolyBounded.const 4).mul v).add (.const 5))
  have b := n.mul (((PolyBounded.const 2).mul ((n.add ((PolyBounded.const 8).mul v)).add (.const 10))).add (.const 1))
  have size : PolyBounded (fun s : State => (S s).length) limit :=
    (((PolyBounded.const 4).mul a).add ((PolyBounded.const 2).mul b)).add (.const 4)
  let step := (tick_poly cap).comp (fst J R)
  exact (foldlWith_spec (encL := encList R) (step := fun ns p (_ : Clause Nat) => tick cap ns p)
    names_poly (snd G F) start_poly step History history_start
    (fun _ _ _ r _ history => history_step history r) size
    (fun _ _ _ sub history => history_bits history sub)).1

attribute [local irreducible] run XORSAT.solve OneBitBranch.solveResidual in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let q := (run_poly cap).fst'
  let flag := (listIsEmpty' R).comp (snd G F)
  let affine := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G F))
  exact (flag.ite affine (OneBitBranch.solveResidual_poly cap)).comp q

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O :=
    ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)
  let n := fst U G
  let rows := snd U G
  let scan (t : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) t)).prod rows)
  exact Orientation.recognized_poly.ite ((merge.comp ((scan false).prod (scan true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt TwoBitContraction.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly cap).comp TwoEdgePaths.image_poly)
    (TwoBitContraction.tryCNF_poly cap)

#print axioms names_poly
#print axioms update_poly
#print axioms tick_poly
#print axioms run_poly
#print axioms solveResidual_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure
