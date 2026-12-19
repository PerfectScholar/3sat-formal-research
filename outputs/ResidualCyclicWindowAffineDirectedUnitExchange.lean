import ResidualCyclicWindowAffineDirectedThreatFixedSolver

/-! Close a threatened source reading by exchanging forced literals between
its binary implication graph and its affine equations. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SharedAffineDenialReplay (Book Cut condition survives)
open GuardImplicationTable (Oracle)

set_option maxRecDepth 17500
set_option maxHeartbeats 3600000

abbrev Cache := (Oracle × Book) × Clause Nat
abbrev Job := Cache × Clause Nat
abbrev Snapshot := Bool × Clause Nat

def prepare (s : State) : Cache :=
  ((GuardImplicationTable.build s.2,SharedAffineDenialReplay.build (Conditional.core s)),
    GuardImplicationTable.vertices s.2)

def forbid (rest : Clause Nat) (l : Literal Nat) : Clause Nat := l.negate :: rest

def excludes (p : (Cache × Cut) × Clause Nat) (l : Literal Nat) : Bool :=
  !(GuardedPrivateEnvelope.possible p.1.1.1.1 (forbid p.2 l)) ||
  !(survives p.1.1.1.2 p.1.2 [l.negate])

def consistent (c : Cache) (known : Clause Nat) : Bool :=
  GuardedPrivateEnvelope.possible c.1.1 known &&
    survives c.1.2 (condition c.1.2 known) []

def step (p : Job) (known : Clause Nat) : Clause Nat :=
  let pins := p.2 ++ known
  let branch := condition p.1.1.2 pins
  p.1.2.filter fun l => known.contains l || excludes ((p.1,branch),pins) l

def tick (p : Job) (w : Snapshot) : Snapshot :=
  if w.1 then w else
    let next := step p w.2
    (next.length == w.2.length,next)

def replay (p : Job) (n : Nat) : Snapshot := (tick p)^[n] (false,[])

def close (p : Job) : Clause Nat := (replay p p.1.2.length).2

def search (c : Cache) (r : Clause Nat) : Bool :=
  !consistent c (r ++ close (c,r))

theorem labels_covered (s : State) {r : Clause Nat}
    (inside : ∀ l ∈ r,l.1 ∈ s.2.vars) : SharedAffineDenialReplay.Covers (Conditional.core s) r := by
  intro l used
  have h := CNF.mem_distinctVars.mpr (inside l used)
  exact XORSAT.mem_labels.mpr ⟨Conditional.zeroLabel l.1,
    List.mem_append_right _ (List.mem_map_of_mem h),by simp [Conditional.zeroLabel]⟩

theorem covered_step {s : State} {r : Clause Nat} (inside : SharedAffineDenialReplay.Covers (Conditional.core s) r)
    {known : Clause Nat} (subset : known.Sublist (prepare s).2) :
    SharedAffineDenialReplay.Covers (Conditional.core s) (r ++ known) := by
  have stored := labels_covered s (r := known)
    (fun l h => (GuardImplicationTable.vertices_mem s.2 l).mp (subset.subset h))
  exact fun l used => (List.mem_append.mp used).elim (inside l) (stored l)

theorem step_spec {p : Job} {known : Clause Nat} {l : Literal Nat} :
    l ∈ step p known ↔ l ∈ p.1.2 ∧ (l ∈ known ∨
      excludes ((p.1,condition p.1.1.2 (p.2 ++ known)),p.2 ++ known) l = true) := by
  simp only [step,List.mem_filter,Bool.or_eq_true_iff,List.contains_iff_mem]

theorem step_sublist (p : Job) (known : Clause Nat) : (step p known).Sublist p.1.2 :=
  List.filter_sublist

theorem step_keeps (p : Job) {known : Clause Nat} (inside : known.Sublist p.1.2) :
    known.Sublist (step p known) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨known,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro l used
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr used))

private theorem append_false {r q : Clause Nat} {x : Nat → Bool}
    (leftFalse : r.eval x = false) (rightFalse : q.eval x = false) :
    Clause.eval x (r ++ q) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro on
  obtain ⟨l,hl,hb⟩ := (Clause.eval_eq_true_iff ..).mp on
  rcases List.mem_append.mp hl with here | here
  · exact Bool.false_ne_true (leftFalse.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,here,hb⟩))
  · exact Bool.false_ne_true (rightFalse.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,here,hb⟩))

theorem step_sound {s : State} {r known : Clause Nat} {x : Nat → Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (guide : (Conditional.core s).Holds x)
    (ordinary : s.2.eval x = true) (given : r.eval x = false) (prior : known.eval x = false)
    (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r) (sub : known.Sublist (prepare s).2) :
    (step (prepare s,r) known).eval x = false := by
  apply Bool.eq_false_of_not_eq_true
  intro used
  obtain ⟨l,found,bit⟩ := (Clause.eval_eq_true_iff ..).mp used
  obtain ⟨named,have_ | checked⟩ := step_spec.mp found
  · exact Bool.false_ne_true (prior.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,have_,bit⟩))
  · have off := append_false given prior
    have pin : Clause.eval x [l.negate] = false := by
      rcases l with ⟨v,b⟩
      change x v = b at bit
      cases b <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate,bit]
    have both : (forbid (r ++ known) l).eval x = false := by
      change Clause.eval x (l.negate :: (r ++ known)) = false
      have nil : Literal.eval x l.negate = false := by
        simpa [Clause.eval_cons,Clause.eval_nil] using pin
      simp [Clause.eval_cons,nil,off]
    have fromBinary := (GuardedPrivateEnvelope.possible_exact thin _).mpr ⟨x,ordinary,both⟩
    have queryCovered : SharedAffineDenialReplay.Covers (Conditional.core s) [l.negate] := by
      apply labels_covered
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact (GuardImplicationTable.vertices_mem s.2 l).mp named
    have fromAffine := (SharedAffineDenialReplay.survives_exact _ (covered_step covered sub) queryCovered).mpr
      ⟨x,guide,off,pin⟩
    change (!(GuardedPrivateEnvelope.possible (GuardImplicationTable.build s.2) (forbid (r ++ known) l)) ||
      !(survives (SharedAffineDenialReplay.build (Conditional.core s))
        (condition (SharedAffineDenialReplay.build (Conditional.core s)) (r ++ known)) [l.negate])) = true at checked
    simp [fromBinary,fromAffine] at checked

theorem tick_sublist (p : Job) {w : Snapshot} (inside : w.2.Sublist p.1.2) :
    (tick p w).2.Sublist p.1.2 := by
  unfold tick
  split
  · exact inside
  · exact step_sublist ..

private theorem tick_second {p : Job} {w : Snapshot}
    (honest : w.1 = true → step p w.2 = w.2) : (tick p w).2 = step p w.2 := by
  unfold tick
  split
  · rename_i stop
    exact (honest stop).symm
  · rfl

private theorem tick_honest {p : Job} {w : Snapshot} (inside : w.2.Sublist p.1.2)
    (honest : w.1 = true → step p w.2 = w.2) :
    (tick p w).1 = true → step p (tick p w).2 = (tick p w).2 := by
  by_cases stop : w.1 = true
  · simpa only [tick,stop,ite_true] using honest
  · simp only [tick,stop,Bool.false_eq_true,ite_false,beq_iff_eq]
    intro equal
    exact congrArg (step p) ((step_keeps p inside).eq_of_length equal.symm).symm

theorem replay_inv (p : Job) (n : Nat) :
    (replay p n).2.Sublist p.1.2 ∧
      ((replay p n).1 = true → step p (replay p n).2 = (replay p n).2) ∧
      (replay p n).2 = (step p)^[n] [] := by
  induction n with
  | zero => exact ⟨List.nil_sublist _,by simp [replay],rfl⟩
  | succ n ih =>
    unfold replay
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨tick_sublist p ih.1,tick_honest ih.1 ih.2.1,
      (tick_second ih.2.1).trans (congrArg (step p) ih.2.2)⟩

private theorem fixed_after (p : Job) (n : Nat) (old : Clause Nat) (inside : old.Sublist p.1.2)
    (room : p.1.2.length ≤ old.length+n) :
    step p ((step p)^[n] old) = ((step p)^[n] old) := by
  induction n generalizing old with
  | zero =>
    change step p old = old
    have keep := step_keeps p inside
    have bound := (step_sublist p old).length_le
    exact (keep.eq_of_length (by have lo := keep.length_le; omega)).symm
  | succ n ih =>
    by_cases fixed : step p old = old
    · rwa [Function.iterate_fixed fixed]
    · have keep := step_keeps p inside
      have rise := Nat.lt_of_le_of_ne keep.length_le (fun same => fixed (keep.eq_of_length same).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (step_sublist ..) (by omega)

theorem close_fixed (p : Job) : step p (close p) = close p := by
  rw [close,(replay_inv p _).2.2]
  exact fixed_after p p.1.2.length [] (List.nil_sublist _) (by simp)

theorem close_sublist (p : Job) : (close p).Sublist p.1.2 := (replay_inv p _).1

theorem close_complete_for_units {p : Job} {l : Literal Nat} (present : l ∈ p.1.2)
    (notLearned : l ∉ close p) :
    excludes ((p.1,condition p.1.1.2 (p.2 ++ close p)),p.2 ++ close p) l = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  apply notLearned
  rw [← close_fixed p]
  exact step_spec.mpr ⟨present,Or.inr yes⟩

theorem close_sound {s : State} {r : Clause Nat} {x : Nat → Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (guide : (Conditional.core s).Holds x)
    (ordinary : s.2.eval x = true) (given : r.eval x = false) (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r) :
    (close (prepare s,r)).eval x = false := by
  let p := ((prepare s,r) : Job)
  have loop (n : Nat) : (replay p n).2.eval x = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold replay
      rw [Function.iterate_succ_apply']
      change (tick p (replay p n)).2.eval x = false
      rw [tick_second (replay_inv p n).2.1]
      exact step_sound thin guide ordinary given ih covered (replay_inv p n).1
  exact loop p.1.2.length

theorem core_holds {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {x : Nat → Bool}
    (board : s.1.Holds x) (body : s.2.eval x = true) : (Conditional.core s).Holds x := by
  have frame : BinarySide.binaryFrame s = s.2 :=
    List.filter_eq_self.mpr fun c hc => decide_eq_true (thin c hc)
  exact Conditional.core_model s board (frame.symm ▸ body)

theorem search_sound {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {r : Clause Nat}
    (covered : SharedAffineDenialReplay.Covers (Conditional.core s) r) (hit : search (prepare s) r = true)
    {x : Nat → Bool} (board : s.1.Holds x) (ordinary : s.2.eval x = true) :
    r.eval x = true := by
  apply Bool.eq_true_of_not_eq_false
  intro given
  have guide := core_holds thin board ordinary
  have off := close_sound thin guide ordinary given covered
  let pins := r ++ close (prepare s,r)
  have denies : pins.eval x = false := append_false given off
  have binary := (GuardedPrivateEnvelope.possible_exact thin pins).mpr ⟨x,ordinary,denies⟩
  have affine := (SharedAffineDenialReplay.survives_exact (Conditional.core s)
    (covered_step covered (close_sublist _)) (by intro l h; contradiction : SharedAffineDenialReplay.Covers (Conditional.core s) [])).mpr
      ⟨x,guide,denies,rfl⟩
  change survives (SharedAffineDenialReplay.build (Conditional.core s))
    (condition (SharedAffineDenialReplay.build (Conditional.core s)) pins) [] = true at affine
  change !(GuardedPrivateEnvelope.possible (GuardImplicationTable.build s.2) pins &&
    survives (SharedAffineDenialReplay.build (Conditional.core s))
      (condition (SharedAffineDenialReplay.build (Conditional.core s)) pins) []) = true at hit
  simp [binary,affine] at hit

#print axioms close_fixed
#print axioms close_complete_for_units
#print axioms search_sound

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange
