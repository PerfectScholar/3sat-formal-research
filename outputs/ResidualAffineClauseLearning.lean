import ResidualAffineWidthTwo

/-! Learn genuine affine consequences of ordinary clause pairs and saturate a fixed pool. -/
namespace CanonicalResidual.PhaseJoin.AffineClauseLearning

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineWidthTwo (negate negate_exact implies implies_exact)

abbrev Query := Equations × CNF Nat
abbrev Context := Query × Equations

def pin (l : Literal Nat) : Eqn := ⟨[l.1],l.2⟩

theorem pin_exact (l : Literal Nat) (a : Assignment) : (pin l).Holds a ↔ Literal.eval a l = true := by
  simp [pin,AffineEquation.Holds]

def compatible (p : Equations × (Clause Nat × Clause Nat)) : Bool :=
  p.2.1.any fun l => p.2.2.any fun r => XORSAT.solve (pin l :: pin r :: p.1)

theorem compatible_exact (F : Equations) (c d : Clause Nat) : compatible (F,(c,d)) = true ↔
    ∃ a : Assignment, F.Holds a ∧ c.eval a = true ∧ d.eval a = true := by
  simp only [compatible,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,
    List.forall_mem_cons,pin_exact,Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,r,hr,a,ml,mr,model⟩
    exact ⟨a,model,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,ml⟩,(Clause.eval_eq_true_iff ..).mpr ⟨r,hr,mr⟩⟩
  · rintro ⟨a,model,mc,md⟩
    obtain ⟨l,hl,ml⟩ := (Clause.eval_eq_true_iff ..).mp mc
    obtain ⟨r,hr,mr⟩ := (Clause.eval_eq_true_iff ..).mp md
    exact ⟨l,hl,r,hr,a,ml,mr,model⟩

def derives (p : Query × Eqn) : Bool :=
  implies (p.1.1,p.2) || p.1.2.any fun c => p.1.2.any fun d => !compatible (negate p.2 :: p.1.1,(c,d))

theorem derives_exact (q : Query) (e : Eqn) : derives (q,e) = true ↔
    (∀ a : Assignment, q.1.Holds a → e.Holds a) ∨
    ∃ c ∈ q.2, ∃ d ∈ q.2, ∀ a : Assignment, q.1.Holds a → c.eval a = true → d.eval a = true → e.Holds a := by
  have pair (c d : Clause Nat) : (!compatible (negate e :: q.1,(c,d))) = true ↔
      ∀ a : Assignment, q.1.Holds a → c.eval a = true → d.eval a = true → e.Holds a := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · intro no a model mc md
      by_contra hn
      have entire : AffineSystem.Holds (negate e :: q.1) a := by
        simpa only [AffineSystem.Holds,List.forall_mem_cons,negate_exact] using And.intro hn model
      exact no ((compatible_exact _ c d).mpr ⟨a,entire,mc,md⟩)
    · intro law conflict
      obtain ⟨a,model,mc,md⟩ := (compatible_exact _ c d).mp conflict
      have parts : ¬e.Holds a ∧ q.1.Holds a := by
        simpa only [AffineSystem.Holds,List.forall_mem_cons,negate_exact] using model
      exact parts.1 (law a parts.2 mc md)
  simp only [derives,Bool.or_eq_true,implies_exact,List.any_eq_true,pair]

def Valid (q : Query) (a : Assignment) : Prop := q.1.Holds a ∧ q.2.eval a = true

theorem derives_sound {q : Query} {e : Eqn} {a : Assignment} (found : derives (q,e) = true) (model : Valid q a) :
    e.Holds a := by
  rcases (derives_exact q e).mp found with simple | ⟨c,hc,d,hd,law⟩
  · exact simple a model.1
  · exact law a model.1 ((CNF.eval_eq_true_iff ..).mp model.2 c hc) ((CNF.eval_eq_true_iff ..).mp model.2 d hd)

def names (q : Query) : List Nat := (XORSAT.labels q.1 ++ q.2.distinctVars).dedup

def pool (q : Query) : Equations := (AffineWidthTwo.supports (names q)).flatMap AffineWidthTwo.alternatives

def active (ctx : Context) (remaining : Equations) : Equations :=
  ctx.1.1 ++ ctx.2.filter fun e => !remaining.contains e

def advance (ctx : Context) (remaining : Equations) : Equations :=
  remaining.filter fun e => !derives ((active ctx remaining,ctx.1.2),e)

theorem advance_sublist (ctx : Context) (remaining : Equations) : (advance ctx remaining).Sublist remaining :=
  List.filter_sublist

theorem advance_sound {ctx : Context} {rem : Equations} {a : Assignment}
    (model : Valid (active ctx rem,ctx.1.2) a) : Valid (active ctx (advance ctx rem),ctx.1.2) a := by
  refine ⟨?_,model.2⟩
  intro e used
  rcases List.mem_append.mp used with initial | tail
  · exact model.1 e (List.mem_append_left _ initial)
  · obtain ⟨inPool,fresh⟩ := List.mem_filter.mp tail
    by_cases before : e ∈ rem
    · have gone : e ∉ advance ctx rem := by simpa using fresh
      have found : derives ((active ctx rem,ctx.1.2),e) = true := by
        by_contra bad
        exact gone (List.mem_filter.mpr ⟨before,by simp [bad]⟩)
      exact derives_sound found model
    · exact model.1 e (List.mem_append_right _ (List.mem_filter.mpr ⟨inPool,by simpa using before⟩))

private theorem fixed_after (ctx : Context) (n : Nat) (rem : Equations) (cap : rem.length ≤ n) :
    advance ctx ((advance ctx)^[n] rem) = (advance ctx)^[n] rem := by
  induction n generalizing rem with
  | zero =>
    have empty : rem = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap)
    subst rem
    rfl
  | succ n ih =>
    by_cases fixed : advance ctx rem = rem
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      apply ih
      have le := (advance_sublist ctx rem).length_le
      have ne : (advance ctx rem).length ≠ rem.length := fun e => fixed ((advance_sublist ctx rem).eq_of_length e)
      omega

abbrev State := Bool × Equations

def fastStep (ctx : Context) (s : State) : State :=
  if s.1 then s else
    let next := advance ctx s.2
    (next.length == s.2.length,next)

def run (ctx : Context) (n : Nat) : State := (fastStep ctx)^[n] (false,ctx.2)

theorem run_exact (ctx : Context) (i : Nat) :
    (run ctx i).2 = (advance ctx)^[i] ctx.2 ∧ ((run ctx i).1 = true → advance ctx (run ctx i).2 = (run ctx i).2) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    have next : run ctx (i+1) = fastStep ctx (run ctx i) := Function.iterate_succ_apply' ..
    rw [next,Function.iterate_succ_apply',← ih.1]
    cases h : (run ctx i).1 with
    | true => exact ⟨by simp [fastStep,h,ih.2 h],by simpa [fastStep,h] using ih.2⟩
    | false =>
      simp only [fastStep,h,Bool.false_eq_true,ite_false,beq_iff_eq,true_and]
      intro len
      have fixed := (advance_sublist ctx (run ctx i).2).eq_of_length len
      rw [fixed]
      exact fixed

theorem run_sublist (ctx : Context) (i : Nat) : (run ctx i).2.Sublist ctx.2 := by
  rw [(run_exact ctx i).1]
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_sublist ..).trans ih

def close (ctx : Context) : Equations := (run ctx ctx.2.length).2

theorem close_fixed (ctx : Context) : advance ctx (close ctx) = close ctx := by
  unfold close
  rw [(run_exact ctx ctx.2.length).1]
  exact fixed_after ctx ctx.2.length ctx.2 le_rfl

def enrich (q : Query) : Equations := active (q,pool q) (close (q,pool q))

private theorem initially (ctx : Context) : active ctx ctx.2 = ctx.1.1 := by
  have none : ctx.2.filter (fun e => !ctx.2.contains e) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [he]
  unfold active
  rw [none,List.append_nil]

theorem enrich_exact (q : Query) (a : Assignment) : Valid (enrich q,q.2) a ↔ Valid q a := by
  constructor
  · intro model
    exact ⟨fun e he => model.1 e (List.mem_append_left _ he),model.2⟩
  · intro model
    let ctx : Context := (q,pool q)
    have all (i : Nat) : Valid (active ctx ((advance ctx)^[i] ctx.2),ctx.1.2) a := by
      induction i with
      | zero => simpa only [Function.iterate_zero,id_eq,initially] using model
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact advance_sound ih
    change Valid (active ctx (close ctx),ctx.1.2) a
    rw [close,(run_exact ctx ctx.2.length).1]
    exact all ctx.2.length

theorem closed_under_local_checks {q : Query} {e : Eqn} (inPool : e ∈ pool q)
    (found : derives ((enrich q,q.2),e) = true) : e ∈ enrich q := by
  let ctx : Context := (q,pool q)
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨inPool,?_⟩
  have absent : e ∉ close ctx := by
    intro here
    have stays : e ∈ advance ctx (close ctx) := by rw [close_fixed ctx]; exact here
    have allowed := (List.mem_filter.mp stays).2
    change (!derives ((enrich q,q.2),e)) = true at allowed
    simp [found] at allowed
  simpa using absent

end CanonicalResidual.PhaseJoin.AffineClauseLearning

#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.derives_exact
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.enrich_exact
#print axioms CanonicalResidual.PhaseJoin.AffineClauseLearning.close_fixed
