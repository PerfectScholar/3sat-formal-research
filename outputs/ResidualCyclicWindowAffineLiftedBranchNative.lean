import ResidualCyclicWindowAffineLiftedBranchSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open TernaryMixedRelation (Table encTable encPoint)
open TernaryMixedRelation.Lift (Naming encNaming)
open ThreeBitBranch (Axes Ports)
open BranchClosure (normalized)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3500000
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
private abbrev A := encPair E (encPair E E)
private abbrev Y := encPair N (encPair N N)
private abbrev O := encOption B
private abbrev Q := encOption S
private abbrev V := encPair encNaming B
private abbrev C := encPair S K
private abbrev H := encPair K A
private abbrev J := encPair C A
private abbrev T := encPair H encTable
private abbrev D := encPair J encTable
private abbrev Z := encPair T V
private abbrev Reports := encList (encPair encPoint O)

private theorem bindPoly {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {value : α → Option β} {body : α → β → Option γ}
    (read : ComputableInPolyTime value ea (encOption eb))
    (run : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encPair ea eb) (encOption ec)) :
    ComputableInPolyTime (fun a => (value a).bind (body a)) ea (encOption ec) :=
  (optionElimWithInput read (const none) run).of_enc_eq (fun a => by cases value a <;> rfl)

private theorem labels_poly : ComputableInPolyTime AffineScopedShortening.labels Y K := by
  let x := fst N (encPair N N)
  let yz := snd N (encPair N N)
  exact cons' x (cons' yz.fst' (cons' yz.snd' (const [])))

private theorem spare_poly :
    ComputableInPolyTime (fun a : Names × Ports => spare a.1 a.2) (encPair K Y) K := by
  let q := fst (encPair K Y) N
  let v := snd (encPair K Y) N
  let req := bool_not.comp (contains (labels_poly.comp q.snd') v)
  exact filterWithInput (test := fun (a : Names × Ports) n => !(AffineScopedShortening.labels a.2).contains n)
    ((AutarkyProfile.dedup_poly N).comp (fst K Y)) req

attribute [local irreducible] ThreeBitBranch.outsidePorts ThreeBitBranch.reusePorts TwoBitContraction.reuse spare in
theorem choose_poly :
    ComputableInPolyTime (fun a : Names × Axes => choose a.1 a.2) H (encOption V) := by
  let direct := ThreeBitBranch.outside_poly
  let fallback := ThreeBitBranch.reuse_poly.comp ((AutarkyProfile.dedup_poly N).comp (fst K A))
  let choosePort := optionElimWithInput (body := fun (_ : Names × Axes) (p : Ports) => some p)
    direct fallback ((optionSome Y).comp (snd H Y))
  have ports : ComputableInPolyTime (fun a : Names × Axes =>
      (ThreeBitBranch.outsidePorts a.1 a.2).orElse fun _ => ThreeBitBranch.reusePorts a.1.dedup) H (encOption Y) :=
    choosePort.of_enc_eq (fun a => by cases ThreeBitBranch.outsidePorts a.1 a.2 <;> rfl)
  let chosen := fst H Y
  let yz := snd H Y
  let private_ := TwoBitContraction.reuse_poly.comp (spare_poly.comp (chosen.fst'.prod yz))
  let frame := fst (encPair H Y) (encPair N N)
  let pair := frame.snd'.prod (snd (encPair H Y) (encPair N N))
  let flag := (optionIsSome direct).comp (frame.fst')
  let out := optionMapWithInput (f := fun (a : (Names × Axes) × Ports) k =>
    ((a.2,k),(ThreeBitBranch.outsidePorts a.1.1 a.1.2).isSome)) private_ (pair.prod flag)
  exact bindPoly (body := fun (a : Names × Axes) v => (TwoBitContraction.reuse (spare a.1 v)).map
    fun k => ((v,k),(ThreeBitBranch.outsidePorts a.1 a.2).isSome)) ports out

attribute [local irreducible] ThreeBitBranch.translate TernaryMixedRelation.Lift.compile ThreeBitBranch.readouts in
theorem compiled_poly :
    ComputableInPolyTime (fun q : ((Names × Axes) × Table) × Chart => compiled q.1.1.1 q.1.1.2 q.1.2 q.2) Z S := by
  let a := fst T V
  let c := snd T V
  let direct := c.snd'
  let t := direct.ite (ThreeBitBranch.translate_poly.comp (a.fst'.snd'.prod a.snd')) a.snd'
  let core := (TernaryMixedRelation.Lift.compile_poly.comp (c.fst'.prod t)).snd'
  let wires := ThreeBitBranch.readouts_poly.comp (a.fst'.prod c.fst'.fst')
  exact direct.ite core ((listAppend' wires core.fst').prod core.snd')

theorem weight_poly : ComputableInPolyTime weight S U := by
  let clauses := (length_list R).comp (snd G F)
  let active := (length_list N).comp BranchClosure.names_poly
  exact unary_add' clauses active

attribute [local irreducible] weight in
theorem accept_poly : ComputableInPolyTime (fun a : State × State => accept a.1 a.2)
    (encPair S S) Q := by
  let next := snd S S
  let less := unary_lt' (weight_poly.comp next) (weight_poly.comp (fst S S))
  exact (less.ite ((optionSome S).comp next) (const none)).of_enc_eq (fun a => by
    simp only [accept,Function.comp_apply]
    by_cases h : weight a.2 < weight a.1 <;> simp [h])

attribute [local irreducible] choose compiled ThreeBitBranch.replace normalized BranchClosure.names accept in
private theorem finish_poly :
    ComputableInPolyTime (fun a : ((State × Names) × Axes) × Table => finish a.1.1.1 a.1.1.2 a.1.2 a.2) D Q := by
  let frame := (fst J encTable)
  let t := snd J encTable
  let runOn := ((frame.fst'.snd').prod frame.snd')
  let chooseChart := choose_poly.comp runOn
  let input := fst D V
  let source := input.fst'.fst'
  let cooked := compiled_poly.comp (((runOn.prod t).comp input).prod (snd D V))
  let raw := ThreeBitBranch.replace_poly.comp (source.prod cooked)
  let ready := BranchClosure.normalized_poly.comp ((BranchClosure.names_poly.comp raw).prod raw)
  exact bindPoly (body := fun (a : ((State × Names) × Axes) × Table) k =>
    let raw := ThreeBitBranch.replace a.1.1.1 a.1.1.2 (compiled a.1.1.2 a.1.2 a.2 k)
    accept a.1.1.1 (normalized (BranchClosure.names raw) raw)) chooseChart
    (accept_poly.comp (source.fst'.prod ready))

attribute [local irreducible] ThreeBitBranch.replies ThreeBitBranch.Encoding.complete ThreeBitBranch.Encoding.admitted finish in
private theorem atAxes_poly (cap : Nat) :
    ComputableInPolyTime (fun a : (State × Names) × Axes => atAxes cap a.1.1 a.1.2 a.2) J Q := by
  let current := fst J Reports
  let r := snd J Reports
  let ready := ThreeBitBranch.Encoding.complete_poly.comp r
  let once := finish_poly.comp (current.prod (ThreeBitBranch.Encoding.admitted_poly.comp r))
  exact (ready.ite once (const (encOut := Q) none)).comp (id'.prod (ThreeBitBranch.replies_poly cap))

attribute [local irreducible] ThreeBitBranch.axes atAxes TwoTerminal.localRows in
theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun a : State × Names => offer cap a.1 a.2) C Q := by
  let s := fst S K
  let g := snd S K
  let absent := (listIsEmpty' R).comp (TwoTerminal.localRows_poly.comp (s.snd'.prod g))
  let trial := bindPoly (body := fun (a : State × Names) p => atAxes cap a.1 a.2 p)
    (ThreeBitBranch.axes_poly.comp (s.fst'.prod g)) (atAxes_poly cap)
  exact absent.ite (const none) trial

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S Q :=
  findSome_poly Marginal.layout_poly (offer_poly cap)

attribute [local irreducible] pick in
theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (tick cap) W W := by
  let old := fst S B
  let next := optionElimWithInput (body := fun (_ : BranchClosure.Stage) (s : State) => (s,false))
    ((pick_poly cap).comp old) (old.prod (const (encOut := B) true))
    ((snd W S).prod (const (encOut := B) false))
  exact (snd S B).ite id' next

attribute [local irreducible] normalized BranchClosure.names in
private theorem start_poly : ComputableInPolyTime BranchClosure.start S W :=
  ((BranchClosure.normalized_poly.comp (BranchClosure.names_poly.prod (id' (encIn := S))))).prod (const false)

private def sizeBudget (s : State) : Nat :=
  let n := (S s).length
  let v := (K (BranchClosure.names s)).length
  let w := weight s
  4*((n+5*w)*(4*(v*(2*v+1))+5)) + 2*(w*(2*(n+8*v+10)+1)) + 4

private theorem bounded_state {s : State} {i : Nat} {p : BranchClosure.Stage}
    (bounds : Bounds s i p) (fuel : i ≤ weight s) : (W p).length ≤ sizeBudget s := by
  let n := (S s).length
  let v := (K (BranchClosure.names s)).length
  let w := weight s
  have baseEnc : (G s.1).length ≤ n := length_le_encPair_left G F s
  have bodyEnc : (F s.2).length ≤ n := length_le_encPair_right G F s
  have base : s.1.length ≤ n := (length_le_length_encList E s.1).trans baseEnc
  have nameCode {x : Nat} (used : x ∈ BranchClosure.names p.1) : (N x).length ≤ v :=
    length_le_encList_of_mem N (bounds.support used)
  have varsLength : (BranchClosure.names s).length ≤ v := length_le_length_encList N (BranchClosure.names s)
  have varsCode (e : AffineRows.Eqn) (used : e ∈ p.1.1) :
      (K e.vars).length ≤ v*(2*v+1) := by
    have contained : e.vars ⊆ BranchClosure.names s := by
      intro x hx
      exact bounds.support (List.mem_dedup.mpr (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,used,hx⟩)))
    have short := ((bounds.ordered e used).length_le_of_subset contained).trans varsLength
    exact (length_encList_le N e.vars (fun x hx => length_le_encList_of_mem N (contained hx))).trans
      (Nat.mul_le_mul_right _ short)
  have rowCode (e : AffineRows.Eqn) (used : e ∈ p.1.1) :
      (E e).length ≤ 2*(v*(2*v+1))+2 := by
    change (encPair K B (e.vars,e.rhs)).length ≤ _
    rw [length_encPair]
    change 2*(K e.vars).length + 1 + (B e.rhs).length ≤ _
    have flag : (B e.rhs).length = 1 := by cases e.rhs <;> rfl
    have small := varsCode e used
    omega
  have affineRows : p.1.1.length ≤ n+5*w := by have h := bounds.rows; change i ≤ w at fuel; omega
  have affEnc : (G p.1.1).length ≤ (n+5*w)*(4*(v*(2*v+1))+5) := by
    have hn := (length_encList_le E p.1.1 rowCode).trans
      (Nat.mul_le_mul_right (2*(2*(v*(2*v+1))+2)+1) affineRows)
    change ((encList E) p.1.1).length ≤ _
    simpa only [show 2*(2*(v*(2*v+1))+2)+1 = 4*(v*(2*v+1))+5 by omega] using hn
  have each (r : Clause Nat) (hr : r ∈ p.1.2) : (R r).length ≤ n+8*v+10 := by
    rcases bounds.narrow r hr with old | short
    · have small := (length_le_encList_of_mem R old).trans bodyEnc
      omega
    · have literalFits (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2*v+2 := by
        rcases l with ⟨x,b⟩
        have used : x ∈ BranchClosure.names p.1 := List.mem_dedup.mpr
          (List.mem_append_right _ (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩))
        have n := nameCode used
        change (encPair N B (x,b)).length ≤ 2*v+2
        rw [length_encPair]
        change 2*(N x).length + 1 + (B b).length ≤ 2*v+2
        have flag : (B b).length = 1 := by cases b <;> rfl
        omega
      have rowCap := (length_encList_le L r literalFits).trans (Nat.mul_le_mul_right (2*(2*v+2)+1) short)
      change (R r).length ≤ 2*(2*(2*v+2)+1) at rowCap
      omega
  have bodyRows : p.1.2.length ≤ w := (Nat.le_add_right ..).trans bounds.weight_le
  have bodyBits : (F p.1.2).length ≤ w*(2*(n+8*v+10)+1) :=
    (length_encList_le R p.1.2 each).trans (Nat.mul_le_mul_right (2*(n+8*v+10)+1) bodyRows)
  have flag : (B p.2).length = 1 := by cases p.2 <;> rfl
  change (W p).length ≤ 4*((n+5*w)*(4*(v*(2*v+1))+5)) + 2*(w*(2*(n+8*v+10)+1)) + 4
  simp only [W,S,length_encPair,flag]
  omega

attribute [local irreducible] tick BranchClosure.start weight in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S W := by
  have n : PolyBounded (fun s : State => (S s).length) (fun s => (S s).length) := PolyBounded.self
  have v := BranchClosure.names_poly.polyBounded_length
  have w : PolyBounded (fun s : State => (S s).length) weight := by
    simpa only [encUnary_apply,List.length_replicate] using weight_poly.polyBounded_length
  have ref := v.mul (((PolyBounded.const 2).mul v).add (.const 1))
  have a := (n.add ((PolyBounded.const 5).mul w)).mul (((PolyBounded.const 4).mul ref).add (.const 5))
  have b := w.mul (((PolyBounded.const 2).mul ((n.add ((PolyBounded.const 8).mul v)).add (.const 10))).add (.const 1))
  have capSize : PolyBounded (fun s : State => (S s).length) sizeBudget :=
    (((PolyBounded.const 4).mul a).add ((PolyBounded.const 2).mul b)).add (.const 4)
  exact iterate weight_poly start_poly (tick_poly cap) capSize
    (fun s i le => bounded_state (iter_bound cap s i) le)

attribute [local irreducible] BranchClosure.run ThreeBitBranch.solveResidual run in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O :=
  (ThreeBitBranch.solveResidual_poly cap).comp (((run_poly cap).fst').comp (BranchClosure.run_poly cap).fst')

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)
  let n := fst U G
  let rows := snd U G
  let scan (t : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) t)).prod rows)
  exact Orientation.recognized_poly.ite ((merge.comp ((scan false).prod (scan true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt ThreeBitBranch.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly cap).comp TwoEdgePaths.image_poly) (ThreeBitBranch.tryCNF_poly cap)

#print axioms choose_poly
#print axioms compiled_poly
#print axioms weight_poly
#print axioms pick_poly
#print axioms run_poly
#print axioms solveResidual_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LiftedBranch
