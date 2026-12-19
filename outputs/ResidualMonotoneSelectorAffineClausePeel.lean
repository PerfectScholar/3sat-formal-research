import ResidualMonotoneSelectorAffineInterfaceScope
import ResidualBoundedPivot
import ResidualCoveredPivot
import ResidualAffineDisjointCover

/-! Eliminate a branch-invisible clause pivot when every resolvent is enforced
by the common affine equations or by a surviving common clause. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2800000

abbrev Context := Equations × Names

def affineBlocks (f : Equations) (r : Clause Nat) : Bool :=
  !XORSAT.solve (AffineClauseVolume.deny r ++ f)

def covered (f : Equations) (outside : CNF Nat) (r : Clause Nat) : Bool :=
  CoveredPivot.coveredPair outside r || affineBlocks f r

def safe (f : Equations) (p : BoundedPivot.Input) : Bool :=
  (BoundedPivot.summary p).all (covered f (BoundedPivot.outsideRows p))

abbrev Criterion := Equations → BoundedPivot.Input → Bool

def Criterion.Sound (rule : Criterion) : Prop :=
  ∀ {f : Equations} {p : BoundedPivot.Input} {a : Assignment}, rule f p = true →
    f.Holds a → (BoundedPivot.outsideRows p).eval a = true →
      ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true

def eligibleBy (rule : Criterion) (ctx : Context) (p : BoundedPivot.Input) : Bool :=
  (!ctx.2.contains p.2 && !(XORSAT.labels ctx.1).contains p.2) && rule ctx.1 p

def pickBy (rule : Criterion) (ctx : Context) (f : CNF Nat) : Option Nat :=
  f.distinctVars.find? fun v => eligibleBy rule ctx (f,v)

def stepBy (rule : Criterion) (ctx : Context) (f : CNF Nat) : CNF Nat :=
  (pickBy rule ctx f).elim f (fun v => BoundedPivot.outsideRows (f,v))

def peelBy (rule : Criterion) (ctx : Context) (f : CNF Nat) : CNF Nat :=
  (stepBy rule ctx)^[f.length] f

abbrev eligible := eligibleBy safe
abbrev pick := pickBy safe
abbrev step := stepBy safe
abbrev peel := peelBy safe

theorem affineBlocks_exact (f : Equations) (r : Clause Nat) :
    affineBlocks f r = true ↔ ∀ a : Assignment, f.Holds a → r.eval a = true := by
  have live : XORSAT.solve (AffineClauseVolume.deny r ++ f) = true ↔
      ∃ a : Assignment, r.eval a = false ∧ f.Holds a := by
    simp only [XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,
      List.forall_mem_append,← AffineClauseVolume.deny_exact]
  rw [affineBlocks,Bool.not_eq_true',Bool.eq_false_iff]
  rw [show (XORSAT.solve (AffineClauseVolume.deny r ++ f) ≠ true) ↔
    ¬ ∃ a : Assignment, r.eval a = false ∧ f.Holds a from not_congr live]
  constructor
  · intro no a board
    exact Bool.eq_true_of_ne_false (fun miss => no ⟨a,miss,board⟩)
  · rintro every ⟨a,miss,board⟩
    exact Bool.false_ne_true (miss.symm.trans (every a board))

private theorem covered_sound {f : Equations} {outside : CNF Nat} {r : Clause Nat} {a : Assignment}
    (on : covered f outside r = true) (board : f.Holds a) (kept : outside.eval a = true) :
    r.eval a = true := by
  simp only [covered,Bool.or_eq_true] at on
  rcases on with localCover | affine
  · rcases CoveredPivot.pair_exact.mp localCover with taut | ⟨row,used,sub⟩
    · exact SignedPropagationSubstitution.tautology_true r a ((SilentPivot.taut_iff r).mpr taut)
    · obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp kept row used)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,bit⟩
  · exact (affineBlocks_exact ..).mp affine a board

theorem erase_exact {f : Equations} {p : BoundedPivot.Input}
    (on : safe f p = true) {a : Assignment} (board : f.Holds a) :
    (BoundedPivot.outsideRows p).eval a = true ↔
      ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  rw [← BoundedPivot.output_exact]
  simp only [BoundedPivot.output,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun kept => ⟨kept,(CNF.eval_eq_true_iff ..).mpr fun row used =>
    covered_sound (List.all_eq_true.mp on row used) board kept⟩,And.left⟩

theorem eligibleBy_exact (rule : Criterion) (ctx : Context) (p : BoundedPivot.Input) :
    eligibleBy rule ctx p = true ↔ (p.2 ∉ ctx.2 ∧ p.2 ∉ XORSAT.labels ctx.1) ∧ rule ctx.1 p = true := by
  simp [eligibleBy]

private theorem board_congr {f : Equations} {a b : Assignment}
    (same : ∀ v ∈ XORSAT.labels f, b v = a v) : f.Holds b ↔ f.Holds a := by
  have each (e : AffineRows.Eqn) (used : e ∈ f) : e.Holds b ↔ e.Holds a := by
    simp only [AffineEquation.Holds,List.map_congr_left
      (fun v hv => same v (XORSAT.mem_labels.mpr ⟨e,used,hv⟩))]
  exact ⟨fun h e he => (each e he).mp (h e he),fun h e he => (each e he).mpr (h e he)⟩

private theorem picked {rule : Criterion} {ctx : Context} {f : CNF Nat} {v : Nat} (chosen : pickBy rule ctx f = some v) :
    eligibleBy rule ctx (f,v) = true := List.find?_some (p := fun w => eligibleBy rule ctx (f,w)) chosen

theorem stepBy_sublist (rule : Criterion) (ctx : Context) (f : CNF Nat) : (stepBy rule ctx f).Sublist f := by
  cases got : pickBy rule ctx f with
  | none => simp [stepBy,got]
  | some v =>
    rw [stepBy,got,Option.elim_some]
    exact List.filter_sublist

theorem roundsBy_sublist (rule : Criterion) (ctx : Context) (f : CNF Nat) (n : Nat) : ((stepBy rule ctx)^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (stepBy_sublist ..).trans ih

theorem stepBy_decreases {rule : Criterion} {ctx : Context} {f : CNF Nat} {v : Nat} (got : pickBy rule ctx f = some v) :
    (stepBy rule ctx f).length < f.length := by
  have active := CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some got)
  apply lt_of_le_of_ne (stepBy_sublist rule ctx f).length_le
  intro same
  have eq := (stepBy_sublist rule ctx f).eq_of_length same
  rw [← eq,stepBy,got,Option.elim_some] at active
  exact BoundedPivot.outside_notMem (f,v) active

theorem peelBy_fixed (rule : Criterion) (ctx : Context) (f : CNF Nat) : pickBy rule ctx (peelBy rule ctx f) = none := by
  have fixed (n : Nat) (f : CNF Nat) (bound : f.length ≤ n) : pickBy rule ctx ((stepBy rule ctx)^[n] f) = none := by
    induction n generalizing f with
    | zero =>
      change pickBy rule ctx f = none
      cases got : pickBy rule ctx f with
      | none => rfl
      | some v => have := stepBy_decreases got; omega
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      cases got : pickBy rule ctx f with
      | some v => exact ih _ (by have := stepBy_decreases got; omega)
      | none =>
        have stay (m : Nat) : (stepBy rule ctx)^[m] f = f := by
          induction m with
          | zero => rfl
          | succ m same => rw [Function.iterate_succ_apply',same]; simp [stepBy,got]
        rw [show stepBy rule ctx f = f by simp [stepBy,got],stay]
        exact got
  exact fixed _ _ le_rfl

private theorem vars_of_subset {f g : CNF Nat} (sub : f ⊆ g) : f.vars ⊆ g.vars := by
  rintro v used
  obtain ⟨row,hr,bit,hl⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨row,sub hr,bit,hl⟩

private def Retains (ctx : Context) (f : CNF Nat) (b a : Assignment) : Prop :=
  ∀ v, v ∈ ctx.2 ∨ v ∈ XORSAT.labels ctx.1 ∨ v ∈ f.vars → b v = a v

private theorem step_lift {rule : Criterion} (sound : rule.Sound) {ctx : Context} {f : CNF Nat} {a : Assignment}
    (board : ctx.1.Holds a) (rows : (stepBy rule ctx f).eval a = true) :
    ∃ b : Assignment, Retains ctx (stepBy rule ctx f) b a ∧ f.eval b = true := by
  cases got : pickBy rule ctx f with
  | none => exact ⟨a,fun _ _ => rfl,by simpa [stepBy,got] using rows⟩
  | some v =>
    have info := (eligibleBy_exact rule ctx (f,v)).mp (picked got)
    have kept : (BoundedPivot.outsideRows (f,v)).eval a = true := by simpa [stepBy,got] using rows
    obtain ⟨bit,recovered⟩ := sound info.2 board kept
    refine ⟨Function.update a v bit,?_ ,recovered⟩
    intro n seen
    apply Function.update_of_ne
    intro equal
    subst n
    rcases seen with selected | inBoard | inRest
    · exact info.1.1 selected
    · exact info.1.2 inBoard
    · exact BoundedPivot.outside_notMem (f,v) (by simpa [stepBy,got] using inRest)

private theorem rounds_lift {rule : Criterion} (sound : rule.Sound) (ctx : Context) (f : CNF Nat) (n : Nat) {a : Assignment}
    (board : ctx.1.Holds a) (rows : ((stepBy rule ctx)^[n] f).eval a = true) :
    ∃ b : Assignment, Retains ctx ((stepBy rule ctx)^[n] f) b a ∧ f.eval b = true := by
  induction n generalizing a with
  | zero => exact ⟨a,fun _ _ => rfl,rows⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at rows ⊢
    obtain ⟨mid,agree,old⟩ := step_lift sound board rows
    have midBoard := (board_congr (fun v used => agree v (.inr (.inl used)))).mpr board
    obtain ⟨b,back,source⟩ := ih midBoard old
    refine ⟨b,fun v used => (back v ?_).trans (agree v used),source⟩
    exact used.imp_right (Or.imp_right (fun h => vars_of_subset (stepBy_sublist ..).subset h))

theorem peelBy_context_exact {rule : Criterion} (sound : rule.Sound) {ctx : Context} {f extra : CNF Nat} (scope : extra.vars ⊆ ctx.2)
    (a : Assignment) :
    AffineUnitPropagation.Holds (attach (ctx.1,peelBy rule ctx f) extra) a ↔
      ∃ b : Assignment, (∀ v ∈ ctx.2,b v = a v) ∧
        (∀ v ∈ XORSAT.labels ctx.1,b v = a v) ∧ (∀ v ∈ (peelBy rule ctx f).vars,b v = a v) ∧
        AffineUnitPropagation.Holds (attach (ctx.1,f) extra) b := by
  change ctx.1.Holds a ∧ (peelBy rule ctx f ++ extra : CNF Nat).eval a = true ↔ _
  constructor
  · rintro ⟨board,allRows⟩
    rw [CNF.eval_append,Bool.and_eq_true] at allRows
    obtain ⟨rows,added⟩ := allRows
    obtain ⟨b,agree,prior⟩ := rounds_lift sound ctx f f.length board rows
    refine ⟨b,fun v used => agree v (.inl used),fun v used => agree v (.inr (.inl used)),
      fun v used => agree v (.inr (.inr used)),?_⟩
    change ctx.1.Holds b ∧ (f ++ extra : CNF Nat).eval b = true
    refine ⟨(board_congr (fun v used => agree v (.inr (.inl used)))).mpr board,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_congr (φ := extra) (τ := a)
      (fun v used => agree v (.inl (scope used)))]
    exact ⟨prior,added⟩
  · rintro ⟨b,shared,affine,survived,board,allRows⟩
    refine ⟨(board_congr affine).mp board,?_⟩
    have eq : (peelBy rule ctx f ++ extra : CNF Nat).eval b =
        (peelBy rule ctx f ++ extra : CNF Nat).eval a := by
      rw [CNF.eval_append,CNF.eval_append,CNF.eval_congr (φ := peelBy rule ctx f) (τ := a) survived,
        CNF.eval_congr (φ := extra) (τ := a) (fun v used => shared v (scope used))]
    rw [← eq]
    exact (CNF.eval_eq_true_iff ..).mpr fun row used =>
      (CNF.eval_eq_true_iff ..).mp allRows row
        ((List.mem_append.mp used).elim
          (fun hr => List.mem_append_left _ ((roundsBy_sublist rule ctx f f.length).subset hr))
          (List.mem_append_right _))


theorem eligible_exact (ctx : Context) (p : BoundedPivot.Input) :
    eligible ctx p = true ↔ (p.2 ∉ ctx.2 ∧ p.2 ∉ XORSAT.labels ctx.1) ∧ safe ctx.1 p = true :=
  eligibleBy_exact safe ctx p

theorem step_sublist (ctx : Context) (f : CNF Nat) : (step ctx f).Sublist f :=
  stepBy_sublist safe ctx f

theorem rounds_sublist (ctx : Context) (f : CNF Nat) (n : Nat) : ((step ctx)^[n] f).Sublist f :=
  roundsBy_sublist safe ctx f n

theorem step_decreases {ctx : Context} {f : CNF Nat} {v : Nat} (got : pick ctx f = some v) :
    (step ctx f).length < f.length :=
  stepBy_decreases got

theorem peel_fixed (ctx : Context) (f : CNF Nat) : pick ctx (peel ctx f) = none :=
  peelBy_fixed safe ctx f

theorem peel_context_exact {ctx : Context} {f extra : CNF Nat} (scope : extra.vars ⊆ ctx.2)
    (a : Assignment) :
    AffineUnitPropagation.Holds (attach (ctx.1,peel ctx f) extra) a ↔
      ∃ b : Assignment, (∀ v ∈ ctx.2,b v = a v) ∧
        (∀ v ∈ XORSAT.labels ctx.1,b v = a v) ∧ (∀ v ∈ (peel ctx f).vars,b v = a v) ∧
        AffineUnitPropagation.Holds (attach (ctx.1,f) extra) b :=
  peelBy_context_exact (fun hit board keep => (erase_exact hit board).mp keep) scope a

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

