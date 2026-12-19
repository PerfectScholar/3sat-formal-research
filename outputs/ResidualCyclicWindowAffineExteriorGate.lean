import ResidualCyclicWindowAffineLiftedBranchNative
import ResidualChainMatchingLayoutNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names outsideRows mem_outside)
open TernaryMixedRelation (Point Table points indices toggle)
open ThreeBitBranch (Axes Summary Feasible axes signature query pins_exact replace prune_exact splice_three)
open TwoBitContraction (localBase)

set_option maxHeartbeats 2900000
set_option maxRecDepth 17000

def unitEquations (f : CNF Nat) : Rows :=
  (ChainMatching.Layout.units f).map fun l => ⟨[l.1],l.2⟩

theorem units_hold {f : CNF Nat} {a : Nat → Bool} (valid : f.eval a = true) :
    (unitEquations f).Holds a := by
  intro e he
  obtain ⟨⟨v,b⟩,used,rfl⟩ := List.mem_map.mp he
  have hv : [(v,b)] ∈ f := ChainMatching.Layout.units_exact.mp used
  have bit := (CNF.eval_eq_true_iff ..).mp valid _ hv
  simpa [AffineEquation.Holds,Clause.eval_cons,Literal.eval] using bit

def strengthened (s : State) (g : Names) : State := (s.1 ++ unitEquations (outsideRows s.2 g),s.2)

def prepare (s : State) (g : Names) : State := localBase (strengthened s g) g

abbrev Answer := Option (Option Bool)
abbrev Reports := List (Point × Answer)

/-- No outer value means the affine gate excluded the word. An inner none is an unfinished query. -/
def trial (cap : Nat) (q : State) : Answer :=
  if XORSAT.solve q.1 then some (Component.solvePieces cap q) else none

def report (cap : Nat) (s : State) (g : Names) (p : Axes) : Reports :=
  let base := prepare s g
  points.map fun w => (w,trial cap (query base g p w))

def ready : Answer → Bool
  | none => true
  | some answer => answer.isSome

def complete (rs : Reports) : Bool := rs.all fun r => ready r.2

def cells (rs : Reports) (b : Bool) : Table :=
  (rs.filter fun entry => entry.2 == some (some b)).map Prod.fst

theorem cell_lookup (f : Point → Answer) (w : Point) (b : Bool) :
    w ∈ cells (points.map fun v => (v,f v)) b ↔ f w = some (some b) := by
  constructor
  · intro h
    obtain ⟨r,selected,rfl⟩ := List.mem_map.mp h
    obtain ⟨reported,answer⟩ := List.mem_filter.mp selected
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp reported
    exact beq_iff_eq.mp answer
  · intro h
    exact List.mem_map.mpr ⟨(w,f w),List.mem_filter.mpr
      ⟨List.mem_map_of_mem (TernaryMixedRelation.points_complete w),beq_iff_eq.mpr h⟩,rfl⟩

def binaryHull (yes : Table) : Table :=
  points.filter fun w => yes.contains w || indices.all (fun i => yes.contains (toggle w i))

def completion (yes no : Table) : Table :=
  if no.isEmpty then points
  else if no.any (binaryHull yes).contains then yes else binaryHull yes

theorem binaryHull_exact (yes : Table) (w : Point) :
    w ∈ binaryHull yes ↔ (TernaryMixedRelation.pairClosures yes.contains).eval (TernaryMixedRelation.reads w) = true := by
  rw [TernaryMixedRelation.pairClosures_exact]
  simp only [binaryHull,List.mem_filter,TernaryMixedRelation.points_complete,true_and,
    Bool.or_eq_true,List.contains_iff_mem,List.all_eq_true]
  exact or_congr Iff.rfl ⟨fun h i => h i (TernaryMixedRelation.indices_complete i),fun h i _ => h i⟩

theorem completion_agrees {yes no : Table} (separate : ∀ w ∈ no,w ∉ yes) :
    yes ⊆ completion yes no ∧ ∀ w ∈ no,w ∉ completion yes no := by
  by_cases empty : no.isEmpty = true
  · have nil : no = [] := List.isEmpty_iff.mp empty
    refine ⟨?_,?_⟩
    · intro w _
      simpa only [completion,empty,ite_true] using TernaryMixedRelation.points_complete w
    · simp [nil]
  · by_cases clash : no.any (binaryHull yes).contains = true
    · rw [completion,ite_eq_right empty,ite_eq_left clash]
      exact ⟨fun _ hv => hv,separate⟩
    · rw [completion,ite_eq_right empty,ite_eq_right clash]
      refine ⟨?_,?_⟩
      · intro w hw
        exact List.mem_filter.mpr ⟨TernaryMixedRelation.points_complete w,by simp [hw]⟩
      · intro w hw found
        exact clash (List.any_eq_true.mpr ⟨w,hw,List.contains_iff_mem.mpr found⟩)

theorem completion_binary {yes no : Table} (noClash : no.any (binaryHull yes).contains = false)
    (w : Point) : w ∈ completion yes no ↔
      no.isEmpty = true ∨ (TernaryMixedRelation.pairClosures yes.contains).eval (TernaryMixedRelation.reads w) = true := by
  by_cases empty : no.isEmpty = true
  · simp [completion,empty,TernaryMixedRelation.points_complete]
  · simpa only [completion,ite_eq_right empty,noClash,Bool.false_eq_true,ite_false,empty,false_or] using binaryHull_exact yes w

attribute [local irreducible] XORSAT.solve Component.solvePieces ThreeBitBranch.query prepare in
theorem report_agrees {cap : Nat} {s : State} {g : Names} {p : Axes}
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) (width : ∀ r ∈ s.2,r.length ≤ 2)
    (done : complete (report cap s g p) = true) {b : Nat → Bool}
    (affine : s.1.Holds b) (exterior : (outsideRows s.2 g).eval b = true) :
    let w := signature g p b
    let r := report cap s g p
    (completion (cells r true) (cells r false)).contains w = true ↔ Feasible (strengthened s g) g p w := by
  dsimp only
  let w := signature g p b
  let q := query (prepare s g) g p w
  let call := fun v => trial cap (query (prepare s g) g p v)
  let rs := report cap s g p
  have separated (v : Point) (bad : v ∈ cells rs false) (good : v ∈ cells rs true) : False := by
    have l := (cell_lookup call v false).mp bad
    have r := (cell_lookup call v true).mp good
    rw [l] at r
    contradiction
  have agreement := completion_agrees separated
  have holds : (strengthened s g).1.Holds b := (holds_append ..).mpr ⟨affine,units_hold exterior⟩
  have localBoard : (Marginal.projectTo (strengthened s g).1 g).Holds b :=
    (AffineRows.project_exact ..).mpr ⟨b,fun _ _ => rfl,holds⟩
  have canSolve : XORSAT.solve q.1 = true := by
    apply (XORSAT.solve_eq_true_iff q.1).mpr
    refine ⟨b,?_⟩
    unfold q query prepare localBase
    exact (holds_append ..).mpr ⟨localBoard,(pins_exact ..).mpr rfl⟩
  have listed : (w,call w) ∈ rs := List.mem_map_of_mem (TernaryMixedRelation.points_complete w)
  have hit := List.all_eq_true.mp done _ listed
  change ready (trial cap q) = true at hit
  have result : (Component.solvePieces cap q).isSome = true := by
    simpa only [trial,canSolve,ite_true,ready] using hit
  obtain ⟨value,reply⟩ := Option.isSome_iff_exists.mp result
  have known : call w = some (some value) := by
    change trial cap q = _
    rw [trial,ite_eq_left canSolve,reply]
  have small (c : Clause Nat) (hr : c ∈ q.2) : c.length ≤ 2 := by
    unfold q query prepare localBase at hr
    exact width c (TwoTerminal.mem_local.mp hr).1
  have projected : Satisfiable q ↔ Feasible (strengthened s g) g p w := by
    unfold q prepare
    exact ThreeBitBranch.query_exact (strengthened s g) p w inside
  have spec : value = true ↔ Feasible (strengthened s g) g p w :=
    (Component.solvePieces_exact small reply).trans projected
  cases value
  · have bad := (cell_lookup call w false).mpr known
    have absent := agreement.2 w bad
    rw [← spec,List.contains_iff_mem]
    exact ⟨fun h => False.elim (absent h),fun h => by contradiction⟩
  · have good := (cell_lookup call w true).mpr known
    rw [← spec,List.contains_iff_mem]
    exact ⟨fun _ => rfl,fun _ => agreement.1 good⟩

theorem replace_relative {s : State} {g : Names} {p : Axes} {t : Table} {out : State}
    (built : axes s.1 g = some p) (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (solved : ∀ b,s.1.Holds b → (outsideRows s.2 g).eval b = true →
      (t.contains (signature g p b) = true ↔ Feasible (strengthened s g) g p (signature g p b)))
    (summary : Summary s.1 g p t out) : Satisfiable (replace s g out) ↔ Satisfiable s := by
  have outerEq {a b : Nat → Bool} (agree : Cofactor.AgreesOutside g b a) :
      (outsideRows s.2 g).eval b = (outsideRows s.2 g).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,l,hl⟩ := CNF.mem_vars.mp hv
    exact agree v ((mem_outside.mp hc).2 (v,l) hl)
  constructor
  · rintro ⟨a,board,body⟩
    obtain ⟨proj,extra⟩ := (holds_append ..).mp board
    obtain ⟨outLook,allowed⟩ := (prune_exact ..).mp body
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp proj
    have harmless := (solved b valid ((outerEq agree).trans outLook)).mp (summary.reads valid agree extra allowed)
    obtain ⟨w,full,leaf,matchWord⟩ := harmless
    have base := ((holds_append ..).mp full).1
    let c := CutStream.splice g w b
    have aff := splice_three built base valid matchWord
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval w :=
      CNF.eval_congr fun v hv => by simp [c,CutStream.splice,inside hv]
    have same : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval a :=
      outerEq (fun v hv => by simpa [c,CutStream.splice,hv] using agree v hv)
    refine ⟨c,aff,?_⟩
    rw [LeafContraction.ordinary_join s.2 g c,localEq,same]
    exact (Bool.and_eq_true _ _).mpr ⟨leaf,outLook⟩
  · rintro ⟨b,valid,body⟩
    have clauses : (TwoTerminal.localRows s.2 g).eval b = true ∧ (outsideRows s.2 g).eval b = true := by
      simpa only [LeafContraction.ordinary_join s.2 g b,Bool.and_eq_true] using body
    have extra : (strengthened s g).1.Holds b := (holds_append ..).mpr ⟨valid,units_hold clauses.2⟩
    obtain ⟨a,agree,checked,allowed⟩ := summary.realizes b valid ((solved b valid clauses.2).mpr ⟨b,extra,clauses.1,rfl⟩)
    exact ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨b,agree,valid⟩,checked⟩,
      (prune_exact ..).mpr ⟨(outerEq agree).symm.trans clauses.2,allowed⟩⟩

#print axioms units_hold
#print axioms binaryHull_exact
#print axioms completion_agrees
#print axioms completion_binary
#print axioms report_agrees
#print axioms replace_relative

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate
