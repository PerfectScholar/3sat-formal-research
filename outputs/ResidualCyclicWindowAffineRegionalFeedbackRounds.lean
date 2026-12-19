import ResidualCyclicWindowAffineRegionalFeedback

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

namespace Ports
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem boundary_poly)
end Ports

set_option maxHeartbeats 2800000
set_option maxRecDepth 16500

abbrev Work := CNF Nat × (List Names × Bool)
abbrev Plan := State × (Names × CNF Nat)
abbrev Report := Names × Option (CNF Nat)

def makePlan (s : State) (layout : List Names × CNF Nat) : Plan :=
  let names := layout.2.distinctVars
  (s,names,BinaryCoreSummary.catalog names)

def initial (layout : List Names × CNF Nat) : Work :=
  (layout.2,layout.1,false)

def readSite (p : Plan) (ctx : Context) (b : Names) : Option (CNF Nat) :=
  summarize ctx (Site.piece p.1 b) (Ports.boundary p.2.1 b)

def reports (p : Plan) (w : Work) : List Report :=
  let ctx := (w.1,GuardImplicationTable.build w.1)
  w.2.1.map fun b => (b,readSite p ctx b)

def pending (rs : List Report) : List Names :=
  (rs.filter fun r => !r.2.isSome).map Prod.fst

def learned (rs : List Report) : CNF Nat :=
  rs.flatMap fun r => r.2.getD []

def reduce (pool rows : CNF Nat) : CNF Nat :=
  pool.filter rows.contains

def update (p : Plan) (w : Work) (rs : List Report) : Work :=
  let todo := pending rs
  if todo.length < w.2.1.length then
    (reduce p.2.2 (w.1 ++ learned rs),todo,false)
  else (w.1,w.2.1,true)

def advance (p : Plan) (w : Work) : Work :=
  if w.2.2 || w.2.1.isEmpty then w else update p w (reports p w)

def iterate (p : Plan) (w : Work) : Work :=
  (advance p)^[w.2.1.length] w

def run (s : State) : Work :=
  let layout := Site.layout s
  iterate (makePlan s layout) (initial layout)

def finish (w : Work) : Option Bool :=
  if (GuardImplicationTable.build w.1).1 then some false
  else if w.2.1.isEmpty then some true else none

def decideState (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve s.1 then finish (run s) else some false
  else none

def Meaning (p : Plan) (w : Work) (a : Nat → Bool) : Prop :=
  w.1.eval a = true ∧ ∀ b ∈ w.2.1,Site.Extends (Site.piece p.1 b) (Ports.boundary p.2.1 b) a

theorem pending_mem {rs : List Report} {b : Names} :
    b ∈ pending rs ↔ (b,none) ∈ rs := by
  simp only [pending,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨p,g⟩,⟨mem,absent⟩,rfl⟩
    cases g <;> simp_all
  · intro h
    exact ⟨(b,none),⟨h,rfl⟩,rfl⟩

theorem pending_sublist (f : Names → Option (CNF Nat)) (xs : List Names) :
    List.Sublist (pending (xs.map fun b => (b,f b))) xs := by
  induction xs with
  | nil => simp [pending]
  | cons b bs ih =>
    cases h : f b with
    | none =>
      simpa [pending,h] using ih.cons_cons b
    | some g =>
      simpa [pending,h] using ih.cons b

theorem learned_mem {rs : List Report} {c : Clause Nat} :
    c ∈ learned rs ↔ ∃ b g,(b,some g) ∈ rs ∧ c ∈ g := by
  simp only [learned,List.mem_flatMap]
  constructor
  · rintro ⟨⟨b,g⟩,h,listed⟩
    cases g with
    | none => exact (List.not_mem_nil listed).elim
    | some f => exact ⟨b,f,h,listed⟩
  · rintro ⟨b,g,h,listed⟩
    exact ⟨(b,some g),h,listed⟩

theorem reports_mem {p : Plan} {w : Work} {b : Names} {g : Option (CNF Nat)} :
    (b,g) ∈ reports p w ↔ b ∈ w.2.1 ∧ readSite p (w.1,GuardImplicationTable.build w.1) b = g := by
  simp [reports]

theorem reduce_eval {pool rows : CNF Nat} (covered : rows ⊆ pool) (a : Nat → Bool) :
    (reduce pool rows).eval a = true ↔ rows.eval a = true := by
  have same (c : Clause Nat) : c ∈ reduce pool rows ↔ c ∈ rows := by
    simp only [reduce,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨covered h,h⟩⟩
  simp only [CNF.eval_eq_true_iff,same]

theorem next_subset (p : Plan) (w : Work) (before : w.1 ⊆ p.2.2) :
    (advance p w).1 ⊆ p.2.2 := by
  unfold advance update
  split
  · exact before
  · dsimp only
    split
    · exact List.filter_sublist.subset
    · exact before

theorem advance_exact {p : Plan} {w : Work}
    (pool : p.2.2 = BinaryCoreSummary.catalog p.2.1) (covered : w.1 ⊆ p.2.2)
    (thin : ∀ c ∈ p.1.2,c.length ≤ 2) (a : Nat → Bool) :
    Meaning p (advance p w) a ↔ Meaning p w a := by
  unfold advance update
  split
  · rfl
  · dsimp only
    split
    · let ctx := (w.1,GuardImplicationTable.build w.1)
      let rs := reports p w
      have width : ∀ c ∈ w.1,c.length ≤ 2 := by
        intro c hc
        exact ((BinaryCoreSummary.catalog_spec _ _).mp (pool ▸ covered hc)).1
      have admit : learned rs ⊆ p.2.2 := by
        intro c hc
        obtain ⟨b,g,seen,hc⟩ := learned_mem.mp hc
        have hit := (reports_mem.mp seen).2
        have shape := summarize_shape hit hc
        rw [pool]
        exact (BinaryCoreSummary.catalog_spec _ _).mpr
          ⟨shape.1,fun l hl => (Ports.boundary_mem.mp (shape.2 l hl)).2⟩
      have whole : w.1 ++ learned rs ⊆ p.2.2 := fun _ hc =>
        (List.mem_append.mp hc).elim (fun h => covered h) (fun h => admit h)
      rw [Meaning,reduce_eval whole,CNF.eval_append,Bool.and_eq_true]
      change ((w.1.eval a = true ∧ (learned rs).eval a = true) ∧
        ∀ b ∈ pending rs,Site.Extends (Site.piece p.1 b) (Ports.boundary p.2.1 b) a) ↔ Meaning p w a
      have exactLocal {b g} (base : w.1.eval a = true) (hit : readSite p ctx b = some g) :
          g.eval a = true ↔ Site.Extends (Site.piece p.1 b) (Ports.boundary p.2.1 b) a :=
        summarize_exact width (Site.piece_width thin b) base hit
      constructor
      · rintro ⟨⟨base,newRows⟩,remain⟩
        refine ⟨base,fun b hb => ?_⟩
        cases hit : readSite p ctx b with
        | none => exact remain b (pending_mem.mpr (reports_mem.mpr ⟨hb,hit⟩))
        | some g =>
          apply (exactLocal base hit).mp
          exact (CNF.eval_eq_true_iff _ _).mpr fun c hc =>
            (CNF.eval_eq_true_iff _ _).mp newRows c
              (learned_mem.mpr ⟨b,g,reports_mem.mpr ⟨hb,hit⟩,hc⟩)
      · rintro ⟨base,localModel⟩
        refine ⟨⟨base,?_⟩,fun b hb => localModel b (reports_mem.mp (pending_mem.mp hb)).1⟩
        apply (CNF.eval_eq_true_iff _ _).mpr
        intro c hc
        obtain ⟨b,g,seen,hc⟩ := learned_mem.mp hc
        obtain ⟨hb,hit⟩ := reports_mem.mp seen
        exact (CNF.eval_eq_true_iff _ _).mp ((exactLocal base hit).mpr (localModel b hb)) c hc
    · rfl

theorem rounds_invariant (p : Plan) (w : Work)
    (pool : p.2.2 = BinaryCoreSummary.catalog p.2.1) (covered : w.1 ⊆ p.2.2)
    (thin : ∀ c ∈ p.1.2,c.length ≤ 2) (n : Nat) :
    ((advance p)^[n] w).1 ⊆ p.2.2 ∧
      ∀ a,Meaning p ((advance p)^[n] w) a ↔ Meaning p w a := by
  induction n with
  | zero => exact ⟨covered,fun _ => Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨next_subset p _ ih.1,fun a => (advance_exact pool ih.1 thin a).trans (ih.2 a)⟩

theorem run_invariant (s : State) (thin : ∀ c ∈ s.2,c.length ≤ 2) :
    (∀ c ∈ (run s).1,c.length ≤ 2) ∧
      ∀ a,Meaning (makePlan s (Site.layout s)) (run s) a ↔ Site.RegionalModels s a := by
  let q := Site.layout s
  let p := makePlan s q
  have covered : q.2 ⊆ p.2.2 := fun c hc =>
    (BinaryCoreSummary.catalog_spec _ _).mpr ⟨Site.cross_width thin c hc,
      fun l hl => CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)⟩
  obtain ⟨shape,exactRun⟩ := rounds_invariant p (initial q) rfl covered thin q.1.length
  exact ⟨fun c hc => ((BinaryCoreSummary.catalog_spec _ _).mp (shape hc)).1,exactRun⟩

theorem stopped_fixed (p : Plan) (w : Work) (closed : (w.2.2 || w.2.1.isEmpty) = true) :
    advance p w = w := by
  simp [advance,closed]

theorem advance_progress (p : Plan) (w : Work) (open_ : (w.2.2 || w.2.1.isEmpty) = false) :
    (advance p w).2.2 = true ∨ (advance p w).2.1.length < w.2.1.length := by
  simp only [advance,open_,Bool.false_eq_true,ite_false,update]
  split
  · exact Or.inr (by assumption)
  · exact Or.inl rfl

theorem terminal_after_budget (p : Plan) (n : Nat) (w : Work) (budget : w.2.1.length ≤ n) :
    let q := (advance p)^[n] w
    (q.2.2 || q.2.1.isEmpty) = true := by
  have fixed {w : Work} (h : (w.2.2 || w.2.1.isEmpty) = true) (k : Nat) :
      (advance p)^[k] w = w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,stopped_fixed p w h,ih]
  dsimp only
  induction n generalizing w with
  | zero =>
    have empty : w.2.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero budget)
    simp [empty]
  | succ n ih =>
    cases h : (w.2.2 || w.2.1.isEmpty)
    · rw [Function.iterate_succ_apply]
      rcases advance_progress p w h with frozen | smaller
      · have done_ : ((advance p w).2.2 || (advance p w).2.1.isEmpty) = true := by simp [frozen]
        rw [fixed done_]
        exact done_
      · exact ih _ (by omega)
    · rw [fixed h]
      exact h

theorem finish_exact {p : Plan} {w : Work} {b : Bool} (width : ∀ c ∈ w.1,c.length ≤ 2)
    (hit : finish w = some b) : b = true ↔ ∃ a,Meaning p w a := by
  have test : (GuardImplicationTable.build w.1).1 = true ↔ ¬w.1.Satisfiable :=
    GuardImplicationTable.conflict_exact width
  unfold finish at hit
  split at hit
  · rename_i dead
    injection hit with bit
    subst b
    constructor
    · intro h
      cases h
    · rintro ⟨a,h,_⟩
      exact ((test.mp dead) ⟨a,h⟩).elim
  · rename_i live
    split at hit
    · rename_i empty
      injection hit with bit
      subst b
      have opens : w.1.Satisfiable := Classical.not_not.mp (mt test.mpr live)
      obtain ⟨a,h⟩ := opens
      have done_ : w.2.1 = [] := List.isEmpty_iff.mp empty
      exact ⟨fun _ => ⟨a,h,fun b hb => by rw [done_] at hb; cases hb⟩,fun _ => rfl⟩
    · contradiction

theorem decideState_exact {s : State} {b : Bool} (hit : decideState s = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable s := by
  unfold decideState at hit
  split at hit
  · rename_i thin
    have width : ∀ c ∈ s.2,c.length ≤ 2 := fun c hc =>
      decide_eq_true_eq.mp (List.all_eq_true.mp thin c hc)
    split at hit
    · rename_i live
      obtain ⟨short,exactRun⟩ := run_invariant s width
      exact ((finish_exact (p := makePlan s (Site.layout s)) short hit).trans
        (exists_congr exactRun)).trans (Site.regional_sat s ((XORSAT.solve_eq_true_iff _).mp live))
    · rename_i dead
      injection hit with bit
      subst b
      constructor
      · intro h
        cases h
      · rintro ⟨a,ha,_⟩
        exact (dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)).elim
  · contradiction

#print axioms advance_exact
#print axioms rounds_invariant
#print axioms decideState_exact
#print axioms terminal_after_budget

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback
