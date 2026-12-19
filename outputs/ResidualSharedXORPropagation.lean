import ResidualSharedXORFactors

/-! Learn affine consequences of whole factored disjunctions without emitting their clause products. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseLearning (pin pin_exact)
open PrivateXORProjection (Loads)

abbrev Context := State × Equations

def pins (t : Clause Nat) : Equations := t.map pin

theorem pins_exact (t : Clause Nat) (a : Assignment) : (pins t).Holds a ↔ ∀ l ∈ t, Literal.eval a l = true := by
  simp only [pins,AffineSystem.Holds,List.forall_mem_map,pin_exact]

def consequence (p : (Equations × Loads) × Eqn) : Bool :=
  (terms p.1.2).all fun t => AffineWidthTwo.implies (pins t ++ p.1.1,p.2)

theorem consequence_exact (F : Equations) (f : Loads) (e : Eqn) : consequence ((F,f),e) = true ↔
    ∀ a : Assignment, F.Holds a → PrivateXORProjection.factor f a = true → e.Holds a := by
  simp only [consequence,List.all_eq_true,AffineWidthTwo.implies_exact,factor_true]
  have model t (a : Assignment) : (pins t ++ F).Holds a ↔ (pins t).Holds a ∧ F.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  constructor
  · rintro each a hF ⟨t,ht,all⟩
    exact each t ht a ((model t a).mpr ⟨(pins_exact t a).mpr all,hF⟩)
  · intro exactHere t ht a h
    obtain ⟨chosen,board⟩ := (model t a).mp h
    exact exactHere a board ⟨t,ht,(pins_exact t a).mp chosen⟩

def pool (s : State) : Equations := ⟨[],true⟩ :: ((s.2.flatMap terms).flatten).map pin

def active (ctx : Context) (remaining : Equations) : Equations :=
  ctx.1.1.1 ++ ctx.2.filter fun e => !remaining.contains e

def advance (ctx : Context) (remaining : Equations) : Equations :=
  remaining.filter fun e => !ctx.1.2.any (fun f => consequence ((active ctx remaining,f),e))

def installed (ctx : Context) (remaining : Equations) : State := ((active ctx remaining,ctx.1.1.2),ctx.1.2)

theorem advance_sublist (ctx : Context) (remaining : Equations) : (advance ctx remaining).Sublist remaining := List.filter_sublist

private theorem missing {rem : Equations} {e : Eqn} : (!rem.contains e) = true ↔ e ∉ rem := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr List.contains_iff_mem

theorem installed_advance_exact (ctx : Context) (rem : Equations) (a : Assignment) :
    Holds (installed ctx (advance ctx rem)) a ↔ Holds (installed ctx rem) a := by
  have split (remaining : Equations) : Holds (installed ctx remaining) a ↔
      (active ctx remaining).Holds a ∧ ctx.1.1.2.eval a = true ∧
        ∀ f ∈ ctx.1.2, PrivateXORProjection.factor f a = true := by
    simp only [installed,Holds,AffineUnitPropagation.Holds,and_assoc]
  rw [split,split]
  constructor
  · rintro ⟨board,ordinary,all⟩
    refine ⟨?_,ordinary,all⟩
    intro e he
    rcases List.mem_append.mp he with old | entry
    · exact board e (List.mem_append_left _ old)
    · obtain ⟨member,notRemaining⟩ := List.mem_filter.mp entry
      have absent : e ∉ rem := missing.mp notRemaining
      have gone : e ∉ advance ctx rem := fun hit => absent ((List.mem_filter.mp hit).1)
      exact board e (List.mem_append_right _ (List.mem_filter.mpr ⟨member,missing.mpr gone⟩))
  · rintro ⟨board,ordinary,all⟩
    refine ⟨?_,ordinary,all⟩
    intro e he
    rcases List.mem_append.mp he with old | entry
    · exact board e (List.mem_append_left _ old)
    · obtain ⟨member,notRemaining⟩ := List.mem_filter.mp entry
      by_cases before : e ∈ rem
      · have gone : e ∉ advance ctx rem := missing.mp notRemaining
        have reason : ctx.1.2.any (fun f => consequence ((active ctx rem,f),e)) = true := by
          by_contra no
          have test : (!ctx.1.2.any (fun f => consequence ((active ctx rem,f),e))) = true := by
            rw [Bool.not_eq_true',Bool.eq_false_iff]
            exact no
          exact gone (List.mem_filter.mpr ⟨before,test⟩)
        obtain ⟨f,hf,entails⟩ := List.any_eq_true.mp reason
        exact (consequence_exact _ _ _).mp entails a board (all f hf)
      · exact board e (List.mem_append_right _ (List.mem_filter.mpr ⟨member,missing.mpr before⟩))

private theorem advance_fixed_after (ctx : Context) (fuel : Nat) (rem : Equations) (cap : rem.length ≤ fuel) :
    advance ctx ((advance ctx)^[fuel] rem) = (advance ctx)^[fuel] rem := by
  induction fuel generalizing rem with
  | zero =>
    have empty : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    subst rem
    rfl
  | succ fuel ih =>
    by_cases same : advance ctx rem = rem
    · rw [Function.iterate_fixed same]
      exact same
    · rw [Function.iterate_succ_apply]
      apply ih
      have subset := advance_sublist ctx rem
      have changed : (advance ctx rem).length < rem.length := by
        by_contra notLess
        exact same (subset.eq_of_length (Nat.le_antisymm subset.length_le (Nat.le_of_not_gt notLess)))
      omega

theorem iterate_sublist (ctx : Context) (n : Nat) (rem : Equations) : ((advance ctx)^[n] rem).Sublist rem := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_sublist _ _).trans ih

def learn (ctx : Context) : Equations := (advance ctx)^[ctx.2.length] ctx.2

theorem learn_fixed (ctx : Context) : advance ctx (learn ctx) = learn ctx := advance_fixed_after _ _ _ le_rfl

def strengthen (s : State) : State := let ctx := (s,pool s); installed ctx (learn ctx)

theorem strengthen_exact (s : State) (a : Assignment) : Holds (strengthen s) a ↔ Holds s a := by
  let ctx : Context := (s,pool s)
  have all (n : Nat) : Holds (installed ctx ((advance ctx)^[n] ctx.2)) a ↔ Holds (installed ctx ctx.2) a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',installed_advance_exact,ih]
  have noneLearned : (ctx.2.filter fun e => !ctx.2.contains e) = [] :=
    List.filter_eq_nil_iff.mpr (fun e he check => missing.mp check he)
  have initEq : active ctx ctx.2 = s.1.1 := by
    unfold active
    rw [noneLearned,List.append_nil]
  change Holds (installed ctx ((advance ctx)^[ctx.2.length] ctx.2)) a ↔ Holds s a
  rw [all]
  change Holds ((active ctx ctx.2,s.1.2),s.2) a ↔ Holds s a
  rw [initEq]

def guaranteed (p : Equations × Loads) : Bool :=
  (terms p.2).any fun term => term.all fun l => AffineWidthTwo.implies (p.1,pin l)

private theorem guaranteed_sound {p : Equations × Loads} (test : guaranteed p = true) {a : Assignment} (model : p.1.Holds a) :
    PrivateXORProjection.factor p.2 a = true := by
  obtain ⟨t,ht,checked⟩ := List.any_eq_true.mp test
  refine (factor_true _ _).mpr ⟨t,ht,fun l hl => ?_⟩
  have law := (AffineWidthTwo.implies_exact _ _).mp (List.all_eq_true.mp checked l hl)
  exact (pin_exact l a).mp (law a model)

def decideStrengthened (s : State) : Option Bool :=
  if XORSAT.solve s.1.1 then
    if s.2.all (fun f => guaranteed (s.1.1,f)) then AffineClauseVolume.solve s.1 else none
  else some false

theorem decideStrengthened_exact {s : State} {b : Bool} (found : decideStrengthened s = some b) : b = true ↔ Satisfiable s := by
  unfold decideStrengthened at found
  split at found
  · split at found
    · rename_i done
      refine (AffineClauseVolume.solve_exact found).trans ?_
      apply exists_congr
      intro a
      exact ⟨fun h => ⟨h,fun f hf => guaranteed_sound (List.all_eq_true.mp done f hf) h.1⟩,And.left⟩
    · cases found
  · rename_i no
    obtain rfl := (Option.some.inj found).symm
    exact iff_of_false Bool.false_ne_true (fun ⟨a,h,_⟩ => no ((XORSAT.solve_eq_true_iff _).mpr ⟨a,h.1⟩))

def solve (s : State) : Option Bool := decideStrengthened (strengthen s)

theorem solve_exact {s : State} {b : Bool} (found : solve s = some b) : b = true ↔ Satisfiable s :=
  (decideStrengthened_exact found).trans (exists_congr (strengthen_exact s))

end CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation.consequence_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation.learn_fixed
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation.solve_exact
