import ResidualSignedChoiceHallCoverageAnchorMarking
import ResidualPairEntailmentNative
import ResidualPairEntailmentShape
import GridEliminationNative

/-! Exact cross-parent equality detection in the anchor quotient is coNP-complete. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000

def ExtendsMarks (p : MarkedCore) (x y : Bool) : Prop :=
  ∃ a : Nat → Bool, p.1.eval a = true ∧ a p.2.1 = x ∧ a p.2.2 = y

def ForcesEquality (p : MarkedCore) : Prop :=
  ∀ a : Nat → Bool, p.1.eval a = true → a p.2.1 = a p.2.2

theorem marked_phases {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {s t : Nat}
    (first : s ∈ (sourceCore f).vars) (second : t ∈ (sourceCore f).vars) (x y : Bool) :
    ExtendsMarks (mark (f,s,t)) x y ↔ (∃ a : Nat → Bool, f.eval a = true ∧ a s = x ∧ a t = y) := by
  let p := mark (f,s,t)
  obtain ⟨left,right,readLeft,readRight⟩ := mark_names three first second
  have names : parent f p.2.1 = s ∧ parent f p.2.2 = t := ⟨readLeft,readRight⟩
  have liveLeft : p.2.1 ∈ (rawQuotient f).vars := left
  have liveRight : p.2.2 ∈ (rawQuotient f).vars := right
  constructor
  · rintro ⟨a,model,atX,atY⟩
    refine ⟨extendSource f a,(quotient_extend_eval three a).trans model,?_,?_⟩
    · rw [← names.1,extends_live_quotient three a liveLeft]
      exact atX
    · rw [← names.2,extends_live_quotient three a liveRight]
      exact atY
  · rintro ⟨a,model,atX,atY⟩
    refine ⟨a ∘ parent f,(quotient_pullback_eval three a).trans model,?_,?_⟩
    · change a (parent f p.2.1) = x
      rwa [names.1]
    · change a (parent f p.2.2) = y
      rwa [names.2]

def markedPair (n : Nat) (f : CNF Nat) : MarkedCore := mark (PairEntailment.reduce n f,0,1)

theorem pair_shape (n : Nat) (f : CNF Nat) :
    DistinctSupports.DistinctThree (PairEntailment.reduce n f) :=
  PairEntailment.image_distinct n (SupportBlindReduction.reduceThreeSAT_shape f)

theorem pair_core (n : Nat) (f : CNF Nat) :
    sourceCore (PairEntailment.reduce n f) = PairEntailment.reduce n f := by
  unfold sourceCore
  apply List.filter_eq_self.mpr
  intro r used
  have shape := (pair_shape n f).1 r used
  have clean := (GridBarrier.source_row shape.1 shape.2).2
  have no : SignedPropagationSubstitution.tautology r = false := by
    apply Bool.eq_false_iff.mpr
    intro taut
    obtain ⟨l,hit,opposite⟩ := List.any_eq_true.mp taut
    exact clean ⟨l,List.mem_toFinset.mpr hit,List.mem_toFinset.mpr (List.contains_iff_mem.mp opposite)⟩
  simp [no]

private theorem frame_marks : 0 ∈ PairEntailment.frame.vars ∧ 1 ∈ PairEntailment.frame.vars := by decide

private theorem pair_visible (n : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ PairEntailment.frame.vars) :
    v ∈ (sourceCore (PairEntailment.reduce n f)).vars := by
  rw [pair_core,PairEntailment.reduce,PairEntailment.image,CNF.vars_append,CNF.vars_append]
  exact List.mem_append_left _ (List.mem_append_left _ used)

theorem marked_pair_names (n : Nat) (f : CNF Nat) :
    let p := markedPair n f
    p.2.1 ∈ p.1.vars ∧ p.2.2 ∈ p.1.vars ∧
      parent (PairEntailment.reduce n f) p.2.1 = 0 ∧ parent (PairEntailment.reduce n f) p.2.2 = 1 :=
  mark_names (fun r used => ((pair_shape n f).1 r used).1)
    (pair_visible n f frame_marks.1) (pair_visible n f frame_marks.2)

theorem marked_pair_distinct (n : Nat) (f : CNF Nat) : (markedPair n f).2.1 ≠ (markedPair n f).2.2 := by
  have visible := (marked_pair_names n f).2.2
  intro same
  have equality := congrArg (parent (PairEntailment.reduce n f)) same
  exact (by decide : (1 : Nat) ≠ 0) (visible.2.symm.trans (equality.symm.trans visible.1))

theorem marked_pair_phase (n : Nat) (f : CNF Nat) (x y : Bool) :
    ExtendsMarks (markedPair n f) x y ↔ x = y ∨ f ∈ ThreeSAT :=
  (marked_phases (fun r used => ((pair_shape n f).1 r used).1)
    (pair_visible n f frame_marks.1) (pair_visible n f frame_marks.2) x y).trans
    (PairEntailment.reduce_phase n f x y)

theorem marked_pair_equal (n : Nat) (f : CNF Nat) :
    ForcesEquality (markedPair n f) ↔ f ∉ ThreeSAT := by
  constructor
  · intro all sat
    obtain ⟨a,model,x,y⟩ := (marked_pair_phase n f false true).mpr (Or.inr sat)
    exact Bool.false_ne_true (x.symm.trans ((all a model).trans y))
  · intro no a model
    exact ((marked_pair_phase n f _ _).mp ⟨a,model,rfl,rfl⟩).resolve_right no

theorem marked_pair_poly (n : Nat) : ComputableInPolyTime (markedPair n) encCNF encMarkedCore :=
  (mark_poly.comp ((PairEntailment.reduce_poly n).prod
    (const (encOut := encPair encNat encNat) (0,1)))).of_enc_eq (fun _ => rfl)

def counterexampleCNF (p : MarkedCore) : CNF Nat :=
  [(p.2.1,true),(p.2.2,true)] :: [(p.2.1,false),(p.2.2,false)] :: p.1

private theorem counterexample_eval (p : MarkedCore) (a : Nat → Bool) :
    (counterexampleCNF p).eval a = true ↔ p.1.eval a = true ∧ a p.2.1 ≠ a p.2.2 := by
  cases x : a p.2.1 <;> cases y : a p.2.2 <;>
    simp [counterexampleCNF,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem counterexample_sat (p : MarkedCore) : (counterexampleCNF p).Satisfiable ↔ ¬ ForcesEquality p := by
  classical
  constructor
  · rintro ⟨a,accepts⟩ every
    have outcome := (counterexample_eval p a).mp accepts
    exact outcome.2 (every a outcome.1)
  · intro diff
    by_contra no
    apply diff
    intro a model
    by_contra opposite
    exact no ⟨a,(counterexample_eval p a).mpr ⟨model,opposite⟩⟩

theorem counterexample_poly : ComputableInPolyTime counterexampleCNF encMarkedCore encCNF := by
  let names := snd encCNF (encPair encNat encNat)
  let body := fst encCNF (encPair encNat encNat)
  have clause (b : Bool) : ComputableInPolyTime (fun p : MarkedCore => [(p.2.1,b),(p.2.2,b)])
      encMarkedCore BatchBinary.encRow :=
    cons' (names.fst'.prod (const b)) (cons' (names.snd'.prod (const b)) (const []))
  exact cons' (clause true) (cons' (clause false) body)

def EqualityLanguage : Set MarkedCore := {p | ForcesEquality p}

theorem equality_coNP_complete : coNPComplete encMarkedCore EqualityLanguage := by
  classical
  have input : PolyTimeReducible encCNF encMarkedCore ThreeSAT EqualityLanguageᶜ :=
    ⟨markedPair 2,marked_pair_poly 2,fun f => by
      change f ∈ ThreeSAT ↔ ¬ ForcesEquality (markedPair 2 f)
      exact ((not_congr (marked_pair_equal 2 f)).trans not_not).symm⟩
  have back : PolyTimeReducible encMarkedCore encCNF EqualityLanguageᶜ SAT :=
    ⟨counterexampleCNF,counterexample_poly,fun p => (counterexample_sat p).symm⟩
  have complete : NPComplete encMarkedCore EqualityLanguageᶜ :=
    ⟨PolyTimeReducible.mem_NP back CookLevin.SAT_npComplete.1,ThreeSAT_npComplete.2.trans input⟩
  simpa only [compl_compl] using complete.compl

theorem P_eq_NP_of_marked_image_solver (n : Nat) (ask : MarkedCore → Bool)
    (runtime : ComputableInPolyTime ask encMarkedCore encBool)
    (correct : ∀ f, ask (markedPair n f) = true ↔ ForcesEquality (markedPair n f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  classical
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !(ask (markedPair n f)))
    (bool_not.comp (runtime.comp (marked_pair_poly n))) _ enc
  intro f
  have obstruction := (not_congr ((correct f).trans (marked_pair_equal n f))).trans not_not
  change (!(ask (markedPair n f))) = true ↔ f ∈ ThreeSAT
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact obstruction

theorem P_eq_NP_of_marked_solver (ask : MarkedCore → Bool)
    (runtime : ComputableInPolyTime ask encMarkedCore encBool)
    (correct : ∀ p, p.2.1 ≠ p.2.2 → ExtendsMarks p false false → ExtendsMarks p true true →
      (ask p = true ↔ ForcesEquality p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_marked_image_solver 2 ask runtime
    (fun f => correct _ (marked_pair_distinct 2 f)
      ((marked_pair_phase 2 f false false).mpr (Or.inl rfl))
      ((marked_pair_phase 2 f true true).mpr (Or.inl rfl))) enc

theorem marked_pair_comparison (n : Nat) :
    ExtendsMarks (markedPair n []) false true ∧
      ¬ ExtendsMarks (markedPair n [[]]) false true ∧
      ExtendsMarks (markedPair n [[]]) true true := by
  refine ⟨(marked_pair_phase n [] false true).mpr (Or.inr ⟨by simp,⟨fun _ => false,rfl⟩⟩),?_,?_⟩
  · intro bad
    rcases (marked_pair_phase n [[]] false true).mp bad with eq | ⟨_,a,model⟩
    · contradiction
    · change false = true at model
      contradiction
  · exact (marked_pair_phase n [[]] true true).mpr (Or.inl rfl)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
