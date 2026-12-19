import ResidualCyclicWindowAffineCutStreamSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Pair (Axes Word)

set_option maxHeartbeats 1420000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev F := encCNF
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev A := encPair E E
private abbrev O := encOption B
private abbrev W := encPair B B
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev D := encPair M M
private abbrev T := encPair O (encPair O (encPair O O))
private abbrev L := encPair T (encPair T (encPair T T))
private abbrev H := encPair K A
private abbrev C := encPair H D
private abbrev Cₒ := encOption C
private abbrev J := encPair (encPair S (encPair K K)) (encPair A A)
private abbrev I := encPair (encPair S C) K
private abbrev Iₒ := encPair (encPair S Cₒ) K

attribute [local irreducible] Marginal.projectTo outsideNames in
theorem cutBoard_poly :
    ComputableInPolyTime (fun p : Rows × Names => cutBoard p.1 p.2) (encPair G K) G := by
  let outside := Marginal.projectTo_poly.comp ((fst G K).prod outsideNames_poly)
  exact listAppend' Marginal.projectTo_poly outside

attribute [local irreducible] cutBoard AffineRelativeBasis.select Pair.pack in
theorem axes_poly :
    ComputableInPolyTime (fun p : Rows × Names => axes p.1 p.2) (encPair G K) (encOption A) :=
  Pair.pack_poly.comp (AffineRelativeBasis.select_poly.comp (cutBoard_poly.prod (fst G K)))

private theorem mask_poly : ComputableInPolyTime (fun p : Eqn × Names => mask p.1 p.2) (encPair E K) K := by
  let arg := encPair E K
  let names := encAffineEquation_vars_polyTime N (fst E K)
  let scope := (fst arg N).snd'
  let v := snd arg N
  exact filterWithInput (test := fun (p : Eqn × Names) v => p.2.contains v) names (contains scope v)

attribute [local irreducible] mask in
theorem pins_poly :
    ComputableInPolyTime (fun p : (Names × Axes) × Word => pins p.1.1 p.1.2 p.2) (encPair H W) G := by
  let pair := fst H W
  let w := snd H W
  let v₁ := mask_poly.comp (pair.snd'.fst'.prod pair.fst')
  let v₂ := mask_poly.comp (pair.snd'.snd'.prod pair.fst')
  let e₁ := encAffineEquation_mk_polyTime N v₁ w.fst'
  let e₂ := encAffineEquation_mk_polyTime N v₂ w.snd'
  exact cons' e₁ (cons' e₂ (const (encOut := G) []))

attribute [local irreducible] pins Marginal.projectTo TwoTerminal.localRows in
theorem query_poly (x y : Word) :
    ComputableInPolyTime
      (fun p : (State × (Names × Names)) × (Axes × Axes) =>
        transitionQuery p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 x y) J S := by
  let arg := fst (encPair S (encPair K K)) (encPair A A)
  let scope := arg.snd'.snd'
  let past := arg.snd'.fst'
  let ax := snd (encPair S (encPair K K)) (encPair A A)
  let left := pins_poly.comp ((past.prod ax.fst').prod (const (encOut := W) x))
  let right := pins_poly.comp (((listAppend' past scope).prod ax.snd').prod (const (encOut := W) y))
  let rows := listAppend' (listAppend' arg.fst'.fst' left) right
  let board := Marginal.projectTo_poly.comp (rows.prod scope)
  let body := TwoTerminal.localRows_poly.comp (arg.fst'.snd'.prod scope)
  exact board.prod body

attribute [local irreducible] transitionQuery Component.solvePieces in
theorem replies_poly (cap : Nat) :
    ComputableInPolyTime
      (fun p : (State × (Names × Names)) × (Axes × Axes) =>
        replies cap p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) J L := by
  let solve (x y : Word) := (Component.solvePieces_poly cap).comp (query_poly x y)
  let line (x : Word) := (solve x (false,false)).prod ((solve x (false,true)).prod
    ((solve x (true,false)).prod (solve x (true,true))))
  unfold replies Pair.tabulate
  exact (line (false,false)).prod ((line (false,true)).prod ((line (true,false)).prod (line (true,true))))

private theorem advance_poly :
    ComputableInPolyTime (fun p : BoundsTable × Layer => advance p.1 p.2) (encPair D L) D :=
  ComputableInPolyTime.of_finite _

attribute [local irreducible] axes replies advance in
theorem stage_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Cursor) × Names => stage cap p.1.1 p.1.2 p.2) I Cₒ := by
  let base := fst (encPair S C) K
  let g := snd (encPair S C) K
  let past := base.snd'.fst'.fst'
  let next := listAppend' past g
  let chosen := axes_poly.comp (base.fst'.fst'.prod next)
  let loc := fst I A
  let dst := snd I A
  let comp := loc.fst'.snd'
  let regions := (past.prod g).comp loc
  let source := loc.fst'.fst'
  let axesPair := comp.fst'.snd'.prod dst
  let table := (replies_poly cap).comp ((source.prod regions).prod axesPair)
  let changed := advance_poly.comp (comp.snd'.prod table)
  let result := (optionSome C).comp ((((next.comp loc).prod dst)).prod changed)
  let out := optionElimWithInput
    (body := fun (p : (State × Cursor) × Names) d =>
      some (((p.1.2.1.1 ++ p.2),d),advance p.1.2.2 (replies cap p.1.1 p.1.2.1.1 p.2 p.1.2.1.2 d)))
    chosen (const (encOut := Cₒ) none) result
  unfold stage
  exact out.of_enc_eq (fun p => by
    dsimp only [Function.comp_apply]
    cases axes p.1.1.1 (p.1.2.1.1 ++ p.2) <;> rfl)

attribute [local irreducible] stage in
theorem step_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Option Cursor) × Names => step cap p.1.1 p.1.2 p.2)
      Iₒ Cₒ := by
  let arg := fst Iₒ C
  let state := snd Iₒ C
  let query := (stage_poly cap).comp ((arg.fst'.fst'.prod state).prod arg.snd')
  let out := optionElimWithInput (body := fun (p : (State × Option Cursor) × Names) c =>
    stage cap p.1.1 c p.2) (fst (encPair S Cₒ) K).snd' (const (encOut := Cₒ) none) query
  exact out.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

private theorem appended_size (x y : Names) :
    (K (x ++ y)).length = (K x).length + (K y).length := by
  induction x with
  | nil => simp
  | cons v x ih =>
    change ((encList N) (x ++ y)).length = ((encList N) x).length + ((encList N) y).length at ih
    change ((encList N) ((v :: x) ++ y)).length =
      ((encList N) (v :: x)).length + ((encList N) y).length
    simp only [List.cons_append,encList_cons,List.length_append,length_frame,ih]
    omega

private theorem axis_size {es : Rows} {past : Names} {p : Axes} (got : axes es past = some p) :
    (A p).length ≤ 3 * (G es).length + 31 := by
  have one (e : Eqn) (origin : e = Pair.pad ∨ e ∈ cutRows es past) : (E e).length ≤ (G es).length + 10 := by
    rcases origin with rfl | he
    · exact (by decide : (E Pair.pad).length ≤ 10).trans (Nat.le_add_left _ _)
    · have used := List.mem_reverse.mp ((AffineRelativeBasis.select_sublist (cutBoard es past) es).subset he)
      exact (length_le_encList_of_mem E used).trans (Nat.le_add_right _ _)
  have scope := Pair.pack_support got
  rw [length_encPair]
  have l := one p.1 scope.1
  have r := one p.2 scope.2
  omega

theorem step_size_for (cap : Nat) (s : State) (c : Option Cursor) {g : Names} {gs : List Names}
    (listed : g ∈ gs) :
    (Cₒ (step cap s c g)).length ≤ (Cₒ c).length +
      (6 * (S s).length + 4 * (Ks gs).length + 250) := by
  cases c with
  | none => simp [step]
  | some c =>
    cases chosen : axes s.1 (c.1.1 ++ g) with
    | none => simp [step,stage,chosen]
    | some dst =>
      have dl : ∀ d : BoundsTable, (D d).length ≤ 100 := by decide
      have board := axis_size chosen
      have srcSize : (G s.1).length ≤ (S s).length := length_le_encPair_left G F s
      have blockSize : (K g).length ≤ (Ks gs).length := length_le_encList_of_mem K listed
      simp only [step,Option.bind_some,stage,chosen,Option.map_some,encOption_some,List.length_cons]
      simp only [length_encPair (enc₁ := H) (enc₂ := D),
        length_encPair (enc₁ := K) (enc₂ := A),appended_size]
      have bounded := dl (advance c.2 (replies cap s c.1.1 g c.1.2 dst))
      omega

theorem step_size (cap : Nat) (s : State) (c : Option Cursor) {g : Names}
    (listed : g ∈ Marginal.layout s) :
    (Cₒ (step cap s c g)).length ≤ (Cₒ c).length +
      (6 * (S s).length + 4 * (Ks (Marginal.layout s)).length + 250) :=
  step_size_for cap s c listed

attribute [local irreducible] step axes in
theorem runOn_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × List Names => runOn cap p.1 p.2) (encPair S Ks) Cₒ := by
  let arg := encPair S Ks
  let Q := encPair arg A
  let frame := fst arg A
  let lists := frame.snd'
  let begin := (optionSome C).comp
    (((const (encOut := K) []).prod (snd arg A)).prod (const (encOut := D) (Pair.init,Pair.init)))
  let loc := fst (encPair Q Cₒ) K
  let job := ((loc.fst'.fst'.fst'.prod loc.snd').prod (snd (encPair Q Cₒ) K))
  let stepMachine := (step_poly cap).comp job
  let growth (p : (State × List Names) × Axes) := 6 * (S p.1.1).length + 4 * (Ks p.1.2).length + 250
  have inputSize : PolyBounded (fun p : (State × List Names) × Axes => (Q p).length)
      (fun p => (S p.1.1).length) := frame.fst'.polyBounded_length
  have capSize : PolyBounded (fun p : (State × List Names) × Axes => (Q p).length) growth :=
    (((PolyBounded.const 6).mul inputSize).add ((PolyBounded.const 4).mul lists.polyBounded_length)).add
      (.const 250)
  have loop := foldlWithInput_of_bounded_growth (encA := K) (encL := Ks) (encB := Cₒ)
    (list := fun p : (State × List Names) × Axes => p.1.2) (step := fun p => step cap p.1.1)
    (growth := growth) begin ⟨lists,stepMachine,inferInstance,inferInstance⟩
      ⟨capSize,fun p d _ h => step_size_for cap p.1.1 d h⟩
  let chosen := axes_poly.comp ((fst S Ks).fst'.prod (const (encOut := K) []))
  let out := optionElimWithInput (body := fun (s : State × List Names) p =>
    s.2.foldl (step cap s.1) (some (([],p),(Pair.init,Pair.init))))
    chosen (const (encOut := Cₒ) none) loop
  exact out.of_enc_eq (fun s => by
    dsimp only [runOn,Function.comp_apply]
    cases axes s.1.1 [] <;> rfl)

attribute [local irreducible] Marginal.layout runOn in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S Cₒ :=
  (runOn_poly cap).comp (id'.prod Marginal.layout_poly)

theorem rejects_poly : ComputableInPolyTime rejects S B := by
  let empty := (listIsEmpty' BatchBinary.encLit).comp (snd S BatchBinary.encRow)
  have hasEmpty := anyWithInput (test := fun (_ : State) r => List.isEmpty r) (snd G F) empty
  exact bool_or' hasEmpty (bool_not.comp (XORSAT.computableInPolyTime_solve.comp (fst G F)))

theorem finish_poly : ComputableInPolyTime finish C O :=
  (ComputableInPolyTime.of_finite (fun t : BoundsTable =>
    if Pair.words.any (Pair.read t.1) then some true
    else if Pair.words.any (Pair.read t.2) then none else some false)).comp (snd H D)

attribute [local irreducible] rejects run finish in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let out := optionElimWithInput (body := fun (_ : State) c => finish c)
    (run_poly cap) (const (encOut := O) none) (finish_poly.comp (snd S C))
  exact (rejects_poly.ite (const (some false)) out).of_enc_eq
    (fun s => by unfold solveResidual; cases rejects s <;> cases run cap s <;> rfl)

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let execute := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (execute.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt Marginal.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Marginal.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms cutBoard_poly
#print axioms axes_poly
#print axioms pins_poly
#print axioms query_poly
#print axioms replies_poly
#print axioms stage_poly
#print axioms step_poly
#print axioms step_size
#print axioms runOn_poly
#print axioms run_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream
