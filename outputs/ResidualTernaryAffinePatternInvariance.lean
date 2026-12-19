import ResidualTernaryAffinePatternNative

/-! A pairwise-compatible projection captures exactly what one pattern scan can learn. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open PhaseJoin.AffineWidthTwo (mix3)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

def SameOn (ns : Names) (a b : Assignment) : Prop := ∀ v ∈ ns, a v = b v

theorem map_eq_iff (ns : Names) (a b : Assignment) : ns.map a = ns.map b ↔ SameOn ns a b :=
  ⟨fun eq => List.map_inj_left.mp eq,fun same => List.map_congr_left same⟩

def Local (ctx : Context) (ns : Names) (a : Assignment) : Prop :=
  (∃ t, ctx.1.Holds t ∧ SameOn ns t a) ∧
    ∀ r ∈ ctx.2, ∀ s ∈ ctx.2,
      ∃ t, ctx.1.Holds t ∧ SameOn ns t a ∧ r.eval t = true ∧ s.eval t = true

theorem local_iff {ctx : Context} {ns : Names} {a : Assignment} :
    Local ctx ns a ↔ covered ctx.2 (pins ns (ns.map a) ++ ctx.1) = false := by
  classical
  have pin (t : Assignment) : (pins ns (ns.map a) ++ ctx.1).Holds t ↔ ctx.1.Holds t ∧ SameOn ns t a := by
    rw [holds_append,pins_exact _ _ (List.length_map _) _,map_eq_iff,and_comm]
  rw [Bool.eq_false_iff]
  change Local ctx ns a ↔ ¬ (covered ctx.2 (pins ns (ns.map a) ++ ctx.1) = true)
  rw [covered_exact]
  constructor
  · rintro ⟨⟨t,here,agrees⟩,extend⟩ (empty | other)
    · exact empty ⟨t,(pin t).mpr ⟨here,agrees⟩⟩
    · obtain ⟨r,hr,s,hs,denial⟩ := other
      obtain ⟨u,board,match',first,second⟩ := extend r hr s hs
      exact denial ⟨u,(pin u).mpr ⟨board,match'⟩,first,second⟩
  · intro viable
    refine ⟨?_,?_⟩
    · by_contra no
      exact viable (.inl fun ⟨t,here⟩ => no ⟨t,(pin t).mp here⟩)
    · intro r hr s hs
      by_contra no
      apply viable (.inr ⟨r,hr,s,hs,?_⟩)
      rintro ⟨u,yes,left,right⟩
      obtain ⟨board,match'⟩ := (pin u).mp yes
      exact no ⟨u,board,match',left,right⟩

theorem inspect_local_iff {ctx : Context} {e : Eqn} (width : e.vars.length ≤ 3) :
    inspect ctx e = true ↔ ∀ a, Local ctx e.vars a → e.Holds a := by
  classical
  constructor
  · intro tests a local'
    by_contra bad
    let w := e.vars.map a
    have wrong : wordParity w ≠ e.rhs := by simpa [w,wordParity_eq_sum,AffineEquation.Holds] using bad
    have yes := (inspect_exact width).mp tests w (List.length_map _) wrong
    have nothing := local_iff.mp local'
    exact Bool.noConfusion (nothing.symm.trans yes)
  · intro fits
    apply (inspect_exact width).mpr
    intro w len wrong
    cases test : covered ctx.2 (pins e.vars w ++ ctx.1)
    · exfalso
      have possible : ∃ a : Assignment, (pins e.vars w ++ ctx.1).Holds a := by
        by_contra bad
        have yes := (covered_exact ctx.2 (pins e.vars w ++ ctx.1)).mpr (.inl bad)
        exact Bool.noConfusion (test.symm.trans yes)
      obtain ⟨a,model⟩ := possible
      have reads := (pins_exact _ _ len _).mp ((holds_append _ _ _).mp model).1
      have has : Local ctx e.vars a := local_iff.mpr (by simpa only [reads] using test)
      have ok := fits a has
      have good : wordParity (e.vars.map a) = e.rhs := by simpa [wordParity_eq_sum,AffineEquation.Holds] using ok
      exact wrong (reads ▸ good)
    · rfl

def Spans (ctx : Context) (ns : Names) (base : Assignment → Prop) : Prop :=
  ∀ (P : Assignment → Prop),
    (∀ a b c, P a → P b → P c → P (fun v => a v + b v + c v)) →
    (∀ a, Local ctx ns a → P a) → ∀ a, base a → P a

theorem span_blocks_learning {ctx : Context} {e : Eqn} (width : e.vars.length ≤ 3) {base : Assignment → Prop}
    (span : Spans ctx e.vars base) (check : inspect ctx e = true) (a : Assignment) (ha : base a) :
    e.Holds a := by
  apply span (fun t => e.Holds t) _ ((inspect_local_iff width).mp check) a ha
  intro a b c A B C
  have model (f : Assignment) (yes : e.Holds f) : AffineSystem.Holds ([e] : Equations) f := by
    simpa only [AffineSystem.Holds,List.forall_mem_singleton] using yes
  exact mix3 (model a A) (model b B) (model c C) e List.mem_cons_self

def StaysTautological (f : Form) : Prop :=
  ∀ g : Equations, (∀ a, g.Holds a) →
    ∀ e ∈ catalog f.distinctVars, Spans (g,f) e.vars (fun _ => True)

theorem rounds_taut {f : Form} (initial : ∀ a : Assignment, (seed f).Holds a)
    (keeps : StaysTautological f) (n : Nat) (a : Assignment) : (rounds f n).Holds a := by
  induction n generalizing a with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    change ((teach (plan f))^[n+1] []).Holds a
    rw [Function.iterate_succ_apply']
    intro e he
    obtain ⟨listed,why⟩ := List.mem_filter.mp he
    have steps : (rounds f n).contains e = true ∨ inspect (seed f ++ rounds f n,f) e = true :=
      Bool.or_eq_true_iff.mp why
    rcases steps with direct | learned
    · exact ih a e (List.contains_iff_mem.mp direct)
    · have board (t : Assignment) : (seed f ++ rounds f n).Holds t :=
        (holds_append _ _ _).mpr ⟨initial t,ih t⟩
      exact span_blocks_learning (catalog_width listed) (keeps _ board e listed) learned a trivial

theorem system_taut {f : Form} (initial : ∀ a : Assignment, (seed f).Holds a)
    (keeps : StaysTautological f) (a : Assignment) : (system f).Holds a :=
  (holds_append _ _ _).mpr ⟨initial a,rounds_taut initial keeps _ a⟩

theorem checked_declines {f : Form} (initial : ∀ a : Assignment, (seed f).Holds a)
    (keeps : StaysTautological f) {row : Clause Nat} (seen : row ∈ f) {a : Assignment}
    (fails : row.eval a = false) : checked f = none := by
  have sat := (XORSAT.solve_eq_true_iff (system f)).mpr ⟨a,system_taut initial keeps a⟩
  have lacks : f.all (affineImplies (system f)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro all
    have yes := (affineImplies_exact _ _).mp (List.all_eq_true.mp all row seen) a (system_taut initial keeps a)
    exact Bool.noConfusion (fails.symm.trans yes)
  simp only [checked,finish,sat,Bool.not_true,Bool.false_eq_true,ite_false,lacks]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance
