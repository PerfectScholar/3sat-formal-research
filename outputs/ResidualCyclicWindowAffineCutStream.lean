import ResidualCyclicWindowAffineMarginalInterfaceNative

/-! Two consecutive affine cuts can exchange bounded parity words even when the
combined interface of all clause components is large. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineRelativeBasis (holds_append)
open Pair (Axes Word)

set_option maxHeartbeats 2200000
set_option maxRecDepth 15500

def cutBoard (es : Rows) (past : Names) : Rows :=
  Marginal.projectTo es past ++ Marginal.projectTo es (outsideNames es past)

def cutRows (es : Rows) (past : Names) : Rows :=
  AffineRelativeBasis.select (cutBoard es past) es

def axes (es : Rows) (past : Names) : Option Axes := Pair.pack (cutRows es past)

def signature (past : Names) (p : Axes) (a : Nat → Bool) : Word :=
  (parity (mask p.1 past) a,parity (mask p.2 past) a)

def splice (past : Names) (a b : Nat → Bool) : Nat → Bool :=
  fun v => if past.contains v then a v else b v

private theorem source_project (es : Rows) (g : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (Marginal.projectTo es g).Holds a :=
  (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩

private theorem source_board (es : Rows) (past : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (cutBoard es past).Holds a :=
  (holds_append ..).mpr ⟨source_project es past valid,source_project es _ valid⟩

theorem source_axes {es : Rows} {past : Names} {p : Axes} (built : axes es past = some p)
    {a : Nat → Bool} (valid : es.Holds a) : p.1.Holds a ∧ p.2.Holds a := by
  have exactness := AffineRelativeBasis.select_exact (cutBoard es past) es a (source_board es past valid)
  exact (Pair.pack_spec built a).mp (exactness.mpr valid)

private theorem splice_parity (past vs : Names) (a b : Nat → Bool) :
    parity vs (splice past a b) =
      parity (vs.filter past.contains) a + parity (vs.filter fun v => !past.contains v) b := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases inside : v ∈ past
    · simp [parity,List.map_cons,List.sum_cons,splice,inside] at ih ⊢
      rw [ih,add_assoc]
    · simp [parity,List.map_cons,List.sum_cons,splice,inside] at ih ⊢
      rw [ih]
      ac_rfl

private theorem splice_self (past : Names) (a : Nat → Bool) : splice past a a = a := by
  funext v
  simp [splice]

/-- Equal left parity words are exactly what is required to splice two affine models. -/
theorem splice_exact {es : Rows} {past : Names} {p : Axes} (built : axes es past = some p)
    {a b : Nat → Bool} (ha : es.Holds a) (hb : es.Holds b) :
    es.Holds (splice past a b) ↔ signature past p a = signature past p b := by
  have sameLeft {e : Eqn} (ea : e.Holds a) (eb : e.Holds b) :
      e.Holds (splice past a b) ↔ parity (mask e past) a = parity (mask e past) b := by
    change parity e.vars (splice past a b) = e.rhs ↔ _
    change parity e.vars b = e.rhs at eb
    rw [← splice_self past b] at eb
    rw [splice_parity] at eb ⊢
    rw [← eb]
    exact add_right_cancel_iff
  have fromA := source_axes built ha
  have fromB := source_axes built hb
  constructor
  · intro joined
    have hh := source_axes built joined
    exact Prod.ext ((sameLeft fromA.1 fromB.1).mp hh.1) ((sameLeft fromA.2 fromB.2).mp hh.2)
  · intro same
    have projects (g : Names) (side : ∀ v ∈ g, splice past a b v = a v) :
        (Marginal.projectTo es g).Holds (splice past a b) := by
      intro e used
      have keep := source_project es g ha e used
      have support := Marginal.projectTo_scope used
      unfold AffineEquation.Holds at keep ⊢
      rwa [List.map_congr_left (fun v hv => side v (support hv))]
    have left := projects past (fun v hv => by simp [splice,hv])
    have right : (Marginal.projectTo es (outsideNames es past)).Holds (splice past a b) := by
      intro e used
      have keep := source_project es (outsideNames es past) hb e used
      have support := Marginal.projectTo_scope used
      have agrees (v : Nat) (hv : v ∈ e.vars) : splice past a b v = b v := by
        have outside := (List.mem_filter.mp (support hv)).2
        cases h : past.contains v <;> simp_all [splice]
      unfold AffineEquation.Holds at keep ⊢
      rwa [List.map_congr_left agrees]
    have base : (cutBoard es past).Holds (splice past a b) :=
      (holds_append ..).mpr ⟨left,right⟩
    apply (AffineRelativeBasis.select_exact (cutBoard es past) es _ base).mp
    apply (Pair.pack_spec built _).mpr
    exact ⟨(sameLeft fromA.1 fromB.1).mpr (congrArg Prod.fst same),
      (sameLeft fromA.2 fromB.2).mpr (congrArg Prod.snd same)⟩

theorem signatures_of_same_outside {es : Rows} {past : Names} {p : Axes}
    (built : axes es past = some p) {a b : Nat → Bool} (ha : es.Holds a) (hb : es.Holds b)
    (same : ∀ v, v ∉ past → a v = b v) : signature past p a = signature past p b := by
  have joined : splice past a b = a := by
    funext v
    by_cases h : v ∈ past
    · simp [splice,h]
    · simp [splice,h,same v h]
  exact (splice_exact built ha hb).mp (joined.symm ▸ ha)

def pins (past : Names) (p : Axes) (w : Word) : Rows :=
  [⟨mask p.1 past,w.1⟩,⟨mask p.2 past,w.2⟩]

theorem pins_exact (past : Names) (p : Axes) (w : Word) (a : Nat → Bool) :
    (pins past p w).Holds a ↔ signature past p a = w := by
  rcases w with ⟨x,y⟩
  simp [pins,signature,AffineSystem.Holds,AffineEquation.Holds,parity]

def kernel (es : Rows) (past g : Names) (src dst : Axes) (x y : Word) : Rows :=
  Marginal.projectTo (es ++ pins past src x ++ pins (past ++ g) dst y) g

def transitionQuery (s : State) (past g : Names) (src dst : Axes) (x y : Word) : State :=
  (kernel s.1 past g src dst x y,TwoTerminal.localRows s.2 g)

def Transition (s : State) (past g : Names) (src dst : Axes) (x y : Word) : Prop :=
  ∃ a, s.1.Holds a ∧ signature past src a = x ∧ signature (past ++ g) dst a = y ∧
    (TwoTerminal.localRows s.2 g).eval a = true

def LocalOn (f : CNF Nat) (g : Names) : Prop := f.vars ⊆ g

theorem transition_exact (s : State) (past g : Names) (src dst : Axes) (x y : Word)
    (locality : LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (transitionQuery s past g src dst x y) ↔ Transition s past g src dst x y := by
  let board := (s.1 ++ pins past src x ++ pins (past ++ g) dst y : Rows)
  have preserve : Satisfiable (transitionQuery s past g src dst x y) ↔
      Satisfiable (board,TwoTerminal.localRows s.2 g) :=
    projectAway_sat (board,TwoTerminal.localRows s.2 g) (outsideNames board g)
      (fun v hv => by simp [outsideNames,locality hv])
  rw [preserve]
  apply exists_congr
  intro a
  change board.Holds a ∧ _ ↔ _
  simp only [board,holds_append,pins_exact]
  tauto

def Prefix (s : State) (f : CNF Nat) (past : Names) (src : Axes) (x : Word) : Prop :=
  ∃ a, s.1.Holds a ∧ f.eval a = true ∧ signature past src a = x

/-- A local transition composes with a feasible prefix without choosing a global assignment
or retaining any values from the prefix beyond the cut word. -/
theorem prefix_step {s : State} {f : CNF Nat} {past g : Names} {src dst : Axes}
    (srcBuilt : axes s.1 past = some src) (dstBuilt : axes s.1 (past ++ g) = some dst)
    (prefixLocal : LocalOn f past) (currentLocal : LocalOn (TwoTerminal.localRows s.2 g) g)
    (separate : ∀ v ∈ g, v ∉ past) (y : Word) :
    Prefix s (f ++ TwoTerminal.localRows s.2 g) (past ++ g) dst y ↔
      ∃ x, Prefix s f past src x ∧ Transition s past g src dst x y := by
  constructor
  · rintro ⟨a,valid,clauses,eq⟩
    have parts : f.eval a = true ∧ (TwoTerminal.localRows s.2 g).eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using clauses
    exact ⟨signature past src a,⟨a,valid,parts.1,rfl⟩,⟨a,valid,rfl,eq,parts.2⟩⟩
  · rintro ⟨x,⟨a,ha,old,xa⟩,⟨b,hb,xb,yb,new⟩⟩
    let c := splice past a b
    have hc : s.1.Holds c := (splice_exact srcBuilt ha hb).mpr (xa.trans xb.symm)
    have stillOld : f.eval c = f.eval a :=
      CNF.eval_congr (fun v hv => by simp [c,splice,prefixLocal hv])
    have stillNew : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval b :=
      CNF.eval_congr (fun v hv => by simp [c,splice,separate v (currentLocal hv)])
    have stillWord := signatures_of_same_outside dstBuilt hc hb
      (fun v out => by
        have also : v ∉ past := fun hv => out (List.mem_append_left _ hv)
        simp [c,splice,also])
    refine ⟨c,hc,?_,stillWord.trans yb⟩
    simp [CNF.eval_append,stillOld,stillNew,old,new]

#print axioms source_axes
#print axioms splice_exact
#print axioms signatures_of_same_outside
#print axioms pins_exact
#print axioms transition_exact
#print axioms prefix_step

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream
