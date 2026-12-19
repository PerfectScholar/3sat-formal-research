import ResidualNAESelectorMotifNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientNative

/-! Normalize complementary rows at one guard, then share the signed equalities they imply. -/
namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient

open Cslib.Logic.PL
open NAEMotif (Lit neg neg_eval sameRow sameRow_eval)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 1600000

abbrev Input := CNF Nat × Nat
abbrev Plan := CommonQuotient.Plan
abbrev Pair := Nat × (Nat × Bool)

def suitable (p : Input) (r : Clause Nat) : Bool :=
  decide (r.length ≤ 3) && (r.any fun l => l.1 == p.2) &&
    p.1.any (fun s => sameRow s (r.map neg))

def paired (p : Input) : CNF Nat := p.1.filter (suitable p)

theorem paired_spec {p : Input} {r : Clause Nat} (seen : r ∈ paired p) :
    r ∈ p.1 ∧ r.length ≤ 3 ∧ (∃ l ∈ r,l.1 = p.2) ∧
      ∃ s ∈ p.1,sameRow s (r.map neg) = true := by
  simpa [paired,suitable,Bool.and_eq_true,List.any_eq_true,and_assoc] using seen

def board (p : Input) : CNF Nat := [(p.2,true)] :: (paired p).restrict p.2 true

theorem board_width (p : Input) : ∀ r ∈ board p,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · simp
  · obtain ⟨s,hs,away,rfl⟩ := CNF.mem_restrict.mp hr
    obtain ⟨_,size,⟨l,hl,he⟩,_⟩ := paired_spec hs
    have falseIn : (p.2,false) ∈ s := by
      obtain ⟨k,b⟩ := l
      change k = p.2 at he
      subst k
      cases b
      · exact hl
      · exact (away hl).elim
    have less : (s.filter fun x => decide (x ≠ (p.2,!true))).length < s.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨(p.2,false),falseIn,by simp⟩
    omega

def normalize (g : Nat) (a : Nat → Bool) : Nat → Bool := if a g then a else fun v => !a v

theorem normalize_at (g : Nat) (a : Nat → Bool) : normalize g a g = true := by
  cases h : a g <;> simp [normalize,h]

private theorem row_negated (r : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (r.map neg) = r.eval (fun v => !a v) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,Clause.eval_cons,ih,neg_eval]
    obtain ⟨v,b⟩ := l
    cases b <;> cases value : a v <;> simp [Literal.eval,value]

theorem normalize_board {p : Input} {a : Nat → Bool} (model : p.1.eval a = true) :
    (board p).eval (normalize p.2 a) = true := by
  have norm := normalize_at p.2 a
  simp only [board,CNF.eval_cons,Clause.eval_cons,Literal.eval,Clause.eval_nil,norm,Bool.or_false,
    beq_self_eq_true,Bool.true_and,CNF.eval_restrict]
  have unchanged : Function.update (normalize p.2 a) p.2 true = normalize p.2 a := by
    rw [← norm,Function.update_eq_self]
  rw [unchanged]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have spec := paired_spec hr
  cases h : a p.2
  · obtain ⟨s,hs,equivalent⟩ := spec.2.2.2
    simp only [normalize,h,Bool.false_eq_true,ite_false]
    rw [← row_negated]
    rw [← sameRow_eval equivalent]
    exact (CNF.eval_eq_true_iff ..).mp model s hs
  · simp [normalize,h,(CNF.eval_eq_true_iff ..).mp model r spec.1]

theorem normalize_preserves_match {g x y : Nat} {flip : Bool} {a : Nat → Bool}
    (eq : normalize g a x = SignedPropagationSubstitution.signedValue (normalize g a y) flip) :
    a x = SignedPropagationSubstitution.signedValue (a y) flip := by
  cases hg : a g <;> cases hx : a x <;> cases hy : a y <;> cases flip <;>
    simp_all [normalize,SignedPropagationSubstitution.signedValue]

def state (b : CNF Nat) : Projected.State := (b,[])

def equalRows (r : Pair) : CNF Nat := CommonQuotient.rows r.1 r.2.1 r.2.2

theorem equalRows_eval (r : Pair) (a : Nat → Bool) :
    (equalRows r).eval a = true ↔ a r.1 = SignedPropagationSubstitution.signedValue (a r.2.1) r.2.2 :=
  CommonQuotient.rows_eval a r.1 r.2.1 r.2.2

def planWith (o : GuardImplicationTable.Oracle) (ks : List Nat) : Plan :=
  ks.map fun x => (x,SignedQuotient.choose o ks x)

theorem planWith_eq (b : CNF Nat) :
    planWith (GuardImplicationTable.build b) (Projected.keys (state b)) =
      SignedQuotient.buildPlan (state b) := rfl

def learned (p : Input) : CNF Nat :=
  let b := board p
  let o := GuardImplicationTable.build b
  if o.1 then [[]] else (planWith o (Projected.keys (state b))).flatMap equalRows

theorem learned_width (p : Input) : ∀ r ∈ learned p,r.length ≤ 2 := by
  intro r hr
  simp only [learned] at hr
  split at hr
  · obtain rfl : r = [] := List.mem_singleton.mp hr
    decide
  · obtain ⟨pair,_,used⟩ := List.mem_flatMap.mp hr
    simp only [equalRows,CommonQuotient.rows,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp

theorem learned_entails {p : Input} {a : Nat → Bool} (model : p.1.eval a = true) :
    (learned p).eval a = true := by
  have normalized := normalize_board model
  simp only [learned]
  split
  · rename_i dead
    have noModel := (GuardImplicationTable.conflict_exact (board_width p)).mp dead
    exact (noModel ⟨_,normalized⟩).elim
  · rw [planWith_eq,CNF.eval_flatMap_eq_true_iff]
    intro pair hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    apply (equalRows_eval _ _).mpr
    have localWidth : Width (state (board p)) := board_width p
    have agree := (SignedQuotient.substitution_spec localWidth hx).2.1 (normalize p.2 a) normalized
    rw [SignedQuotient.substitution_lookup hx] at agree
    exact normalize_preserves_match agree

def aggregate (f : CNF Nat) : CNF Nat := f.distinctVars.flatMap fun g => learned (f,g)

theorem aggregate_width (f : CNF Nat) : ∀ r ∈ aggregate f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨g,_,inside⟩ := List.mem_flatMap.mp hr
  exact learned_width (f,g) r inside

theorem aggregate_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (aggregate f).eval a = true := by
  rw [aggregate,CNF.eval_flatMap_eq_true_iff]
  exact fun g _ => learned_entails (p := (f,g)) model

open SignedPropagationSubstitution (signedValue) in
private theorem transfer_signs {a b sx sy flip : Bool}
    (witness : signedValue a sx = signedValue (signedValue a sy) flip) :
    signedValue b sx = signedValue (signedValue b sy) flip := by
  cases a <;> cases b <;> cases sx <;> cases sy <;> cases flip <;> simp_all [signedValue]

theorem learned_preserves_matches {p : Input} {x y : Nat} {flip : Bool}
    (useX : x ∈ Projected.keys (state (board p))) (useY : y ∈ Projected.keys (state (board p)))
    (related : SignedQuotient.Matches (board p) x y flip) :
    SignedQuotient.Matches (learned p) x y flip := by
  intro a model
  simp only [learned] at model
  split at model
  · simp [CNF.eval_cons,Clause.eval_nil] at model
  · rename_i live
    let s := state (board p)
    let rep := SignedQuotient.substitution s
    have width : Width s := board_width p
    obtain ⟨b,hb⟩ : (board p).Satisfiable := Classical.byContradiction
      (fun no => live ((GuardImplicationTable.conflict_exact (board_width p)).mpr no))
    have same : (rep x).1 = (rep y).1 :=
      (SignedQuotient.class_exact width useX useY).mpr ⟨flip,related⟩
    rw [planWith_eq,CNF.eval_flatMap_eq_true_iff] at model
    have emitted {z : Nat} (hz : z ∈ Projected.keys s) :
        a z = SignedPropagationSubstitution.signedValue (a (rep z).1) (rep z).2 := by
      have read := model _ (List.mem_map_of_mem hz)
      rw [show rep z = _ from SignedQuotient.substitution_lookup hz]
      exact (equalRows_eval _ _).mp read
    have ax := emitted useX
    have ay := emitted useY
    have bx := (SignedQuotient.substitution_spec width useX).2.1 b hb
    have by' := (SignedQuotient.substitution_spec width useY).2.1 b hb
    have witness := related b hb
    change b x = SignedPropagationSubstitution.signedValue (b (rep x).1) (rep x).2 at bx
    change b y = SignedPropagationSubstitution.signedValue (b (rep y).1) (rep y).2 at by'
    rw [same] at bx ax
    rw [bx,by'] at witness
    rw [ax,ay]
    exact transfer_signs witness

theorem cross_guard_representative {f : CNF Nat} {g h x y z : Nat}
    (hg : g ∈ f.distinctVars) (hh : h ∈ f.distinctVars)
    (gx : x ∈ Projected.keys (state (board (f,g)))) (gy : y ∈ Projected.keys (state (board (f,g))))
    (hy : y ∈ Projected.keys (state (board (f,h)))) (hz : z ∈ Projected.keys (state (board (f,h))))
    (first : SignedQuotient.Related (board (f,g)) x y) (second : SignedQuotient.Related (board (f,h)) y z)
    (ax : x ∈ Projected.keys (state (aggregate f))) (az : z ∈ Projected.keys (state (aggregate f))) :
    (SignedQuotient.substitution (state (aggregate f)) x).1 =
      (SignedQuotient.substitution (state (aggregate f)) z).1 := by
  have part (a : Nat → Bool) (sat : (aggregate f).eval a = true) (j : Nat) (hj : j ∈ f.distinctVars) :
      (learned (f,j)).eval a = true := (CNF.eval_flatMap_eq_true_iff ..).mp sat j hj
  obtain ⟨alpha,first⟩ := first
  obtain ⟨beta,second⟩ := second
  have lr : SignedQuotient.Related (aggregate f) x y :=
    ⟨alpha,fun a sat => learned_preserves_matches gx gy first a (part a sat g hg)⟩
  have rr : SignedQuotient.Related (aggregate f) y z :=
    ⟨beta,fun a sat => learned_preserves_matches hy hz second a (part a sat h hh)⟩
  exact (SignedQuotient.class_exact (s := state (aggregate f)) (aggregate_width f) ax az).mpr
    (SignedQuotient.related_trans lr rr)

def reduce (f : CNF Nat) : CNF Nat :=
  let b := aggregate f
  let o := GuardImplicationTable.build b
  if o.1 then [[]] else SignedQuotient.contract (planWith o (Projected.keys (state b))) f

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  simp only [reduce]
  split
  · rename_i dead
    have bad := (GuardImplicationTable.conflict_exact (aggregate_width f)).mp dead
    have no : ¬f.Satisfiable := fun ⟨a,ok⟩ => bad ⟨a,aggregate_entails ok⟩
    constructor
    · rintro ⟨a,h⟩
      simp [CNF.eval_cons,Clause.eval_nil] at h
    · intro good
      exact (no good).elim
  · rw [planWith_eq]
    have eq (a : Nat → Bool) :
        (SignedQuotient.contract (SignedQuotient.buildPlan (state (aggregate f))) f).eval a =
          f.eval (SignedPropagationSubstitution.restore (SignedQuotient.substitution (state (aggregate f))) a) := by
      rw [SignedQuotient.contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
      rfl
    constructor
    · exact fun ⟨a,h⟩ => ⟨_,(eq a).symm.trans h⟩
    · intro ⟨a,model⟩
      have known := aggregate_entails model
      have width : Width (state (aggregate f)) := aggregate_width f
      refine ⟨a,(eq a).trans ?_⟩
      apply (CNF.eval_congr (fun v _ => ?_)).trans model
      by_cases seen : v ∈ Projected.keys (state (aggregate f))
      · exact (SignedQuotient.board_restores width known seen).symm
      · unfold SignedPropagationSubstitution.restore SignedQuotient.substitution CommonQuotient.lookup
        cases h : (SignedQuotient.buildPlan (state (aggregate f))).find? (fun p => p.1 == v) with
        | none => simp [SignedPropagationSubstitution.signedValue]
        | some y =>
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
          have same : k = v := beq_iff_eq.mp (List.find?_some (p := fun q : Pair => q.1 == v) h)
          exact (seen (same ▸ hk)).elim

theorem reduce_width {f : CNF Nat} {width : Nat} (bound : ∀ r ∈ f,r.length ≤ width) :
    ∀ r ∈ reduce f,r.length ≤ width := by
  simp only [reduce]
  split
  · intro r hr
    obtain rfl : r = [] := List.mem_singleton.mp hr
    simp
  · rw [SignedQuotient.contract]
    apply HornPair.clean_width
    intro r hr
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    simpa only [List.length_map] using bound old seen

end CanonicalResidual.LiteralSelector.NAEGuardQuotient
