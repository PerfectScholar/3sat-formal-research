import ResidualBinaryBankScopedAffineDecision
import ResidualBinaryBankDenialFeedbackBarrier

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Controls

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows phase localProjection)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

private def localForce (v : Nat) : CNF Nat :=
  [[(0,true),(1,true),(v,false)],[(0,true),(1,false),(v,false)],
   [(0,false),(1,true),(v,false)],[(0,false),(1,false),(v,false)]]

private def guard : Clause Nat := [(2,true),(3,true)]

private def exterior (charge : Bool) : CNF Nat :=
  [[(2,true),(5,true),(8,true)],[(3,true),(5,true),(8,false)],
   [(2,true),(6,true),(9,true)],[(3,true),(6,true),(9,false)],
   [(2,true),(7,true),(10,true)],[(3,true),(7,true),(10,false)]] ++
  AffineCertificate.rows (5,6,7,charge)

def fixture (charge : Bool) : Input := (localForce 2 ++ localForce 3 ++ exterior charge,(0,1))

theorem fixture_shape (charge : Bool) : (fixture charge).1.IsExactThreeDistinct := by
  cases charge <;> exact (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width (charge : Bool) : ∀ r ∈ (fixture charge).1,r.length ≤ 3 :=
  fun r hr => (fixture_shape charge r hr).1.le

private theorem local_units (charge : Bool) (a : Nat → Bool) :
    (localProjection (fixture charge)).eval a = true ↔ a 2 = false ∧ a 3 = false := by
  have phaseRows (x y : Bool) : phase (fixture charge) x y = [[(2,false)],[(3,false)]] := by
    cases charge <;> cases x <;> cases y <;> decide +kernel
  simp [localProjection,PairProjection.disjoin_eval,phaseRows,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.and_eq_true]

private abbrev source := fixture false
private abbrev conditioned (q : Clause Nat) := directCore q source ++ Feedback.denialPins q
private abbrev equations := exteriorSystem (AffineCertificate.extract source.1) source.2
private abbrev result := frame (cache source.1) (AffineCertificate.extract source.1) source.2

private theorem guard_test : guard ∈ tests source.1 := by decide +kernel

private theorem forced (a : Nat → Bool) (model : (conditioned guard).eval a = true) :
    a 5 = true ∧ a 6 = true ∧ a 7 = true := by
  have pair (v w : Nat) (pos : [(v,true),(w,true)] ∈ conditioned guard)
      (neg : [(v,true),(w,false)] ∈ conditioned guard) : a v = true := by
    have hp := (CNF.eval_eq_true_iff ..).mp model _ pos
    have hn := (CNF.eval_eq_true_iff ..).mp model _ neg
    cases x : a v <;> cases z : a w <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,z] at hp hn ⊢
  exact ⟨pair 5 8 (by decide +kernel) (by decide +kernel),pair 6 9 (by decide +kernel) (by decide +kernel),
    pair 7 10 (by decide +kernel) (by decide +kernel)⟩

theorem separate_relaxations_satisfiable : (conditioned guard).Satisfiable ∧
    (∃ a, equations.Holds a ∧ guard.eval a = false) := by
  have check : equations.all (fun e => decide ((e.vars.map fun _ => false).sum = e.rhs)) = true := by
    decide +kernel
  exact ⟨⟨fun v => v == 5 || v == 6 || v == 7,by decide +kernel⟩,
    ⟨fun _ => false,fun e used => of_decide_eq_true (List.all_eq_true.mp check e used),by decide +kernel⟩⟩

theorem mixed_guard : mixedDenied equations (guard,conditioned guard) = true := by
  have e : AffineCertificate.equation (5,6,7,false) ∈ equations := by
    unfold equations
    rw [exterior_extract source]
    apply AffineCertificate.offered_of_rows
    decide +kernel
  have short : ∀ r ∈ conditioned guard,r.length ≤ 2 := by
    intro r hr
    exact (List.mem_append.mp hr).elim (directCore_width guard source r) (Feedback.denialPins_width guard r)
  have unit (v : Nat) (used : v ∈ (conditioned guard).vars)
      (law : ∀ a, (conditioned guard).eval a = true → a v = true) :
      (⟨[v],true⟩ : AffineEquation Nat) ∈ AffineFrameConsequences.hull (conditioned guard) := by
    apply (AffineFrameConsequences.hull_iff short _).mpr
    exact ⟨by simp,by simpa using used,fun a sat => by simpa [AffineEquation.Holds] using law a sat⟩
  apply (mixedDenied_exact ..).mpr
  rintro ⟨a,all⟩
  obtain ⟨ext,learned⟩ := (AffineRelativeBasis.holds_append ..).mp all
  have h5 := learned _ (unit 5 (by decide +kernel) (fun b model => (forced b model).1))
  have h6 := learned _ (unit 6 (by decide +kernel) (fun b model => (forced b model).2.1))
  have h7 := learned _ (unit 7 (by decide +kernel) (fun b model => (forced b model).2.2))
  have parity := ext _ e
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h5 h6 h7
  simp [AffineCertificate.equation,AffineEquation.Holds,Bool.add_eq_xor,h5,h6,h7] at parity

private theorem guard_mem : guard ∈ result := frame_contains_seeds source (seed_contains guard_test mixed_guard)

private theorem positive_no_model (a : Nat → Bool) : ¬ Models (ownBanks source) a := by
  intro model
  obtain ⟨learned,localModel⟩ := (TernaryTriples.withFrame_model ..).mp model
  have ⟨h2,h3⟩ := (local_units false a).mp localModel
  have yes := (CNF.eval_eq_true_iff ..).mp learned _ guard_mem
  simp [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,h2,h3] at yes

theorem positive_unsat : ¬ source.1.Satisfiable := by
  intro native
  obtain ⟨a,pa⟩ := (PairProjection.project_sat source).mpr native
  rw [PairProjection.project,CNF.eval_append,Bool.and_eq_true] at pa
  exact positive_no_model a ((TernaryTriples.withFrame_model ..).mpr ⟨frame_sound pa.1,pa.2⟩)

private def pin (q : Clause Nat) (v : Nat) (fallback : Bool) : Bool :=
  ((q.find? fun l => l.1 == v).map fun l => !l.2).getD fallback

private def candidate (q : Clause Nat) (xyz : Bool × Bool × Bool) (v : Nat) : Bool :=
  match v with
  | 2 | 3 => pin q v true
  | 5 => xyz.1
  | 6 => xyz.2.1
  | 7 => xyz.2.2
  | 8 | 9 | 10 => pin q v (!(pin q 2 true))
  | _ => pin q v false

private def affinePatterns : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,true,true),(true,false,true),(true,true,false),(true,true,true)]

private theorem binary_table : (tests source.1).all (fun q => tautology q ||
    affinePatterns.any (fun xyz => (conditioned q).eval (candidate q xyz))) = true := by
  decide +kernel

private theorem conditioned_sat {q : Clause Nat} (tested : q ∈ tests source.1) (plain : tautology q = false) :
    (conditioned q).Satisfiable := by
  have yes := List.all_eq_true.mp binary_table q tested
  simp only [plain,Bool.false_or] at yes
  obtain ⟨xyz,_,model⟩ := List.any_eq_true.mp yes
  exact ⟨candidate q xyz,model⟩

private theorem old_round_taut (n : Nat) :
    ∀ q ∈ Feedback.facts (Feedback.step^[n] (Feedback.prepare (cache source.1) source.2)),tautology q = true := by
  induction n with
  | zero =>
    intro q used
    obtain ⟨c,seen⟩ := Feedback.facts_exact.mp used
    simp [Feedback.prepare] at seen
  | succ n ih =>
    intro q used
    rw [Function.iterate_succ_apply'] at used
    rcases Feedback.facts_step.mp used with old | ⟨c,listed,rejected⟩
    · exact ih q old
    · rw [Feedback.round_keys] at listed
      obtain ⟨tested,body⟩ := Feedback.prepared_exact (p := source) |>.mp listed
      change c = conditioned q at body
      subst c
      cases plain : tautology q
      · obtain ⟨a,sat⟩ := conditioned_sat tested plain
        have known : (Feedback.facts (Feedback.step^[n] (Feedback.prepare (cache source.1) source.2))).eval a = true :=
          (CNF.eval_eq_true_iff ..).mpr fun r hr => (SilentPivot.tautology_iff_eval _).mp (ih r hr) a
        have no := (Feedback.blocked_exact (Feedback.conditioned_width source q (Feedback.round_facts_width source n))).mp rejected
        apply (no ⟨a,?_⟩).elim
        rw [CNF.eval_append,Bool.and_eq_true]
        exact ⟨sat,known⟩
      · rfl

theorem binary_feedback_declines : Feedback.decideWith (cache source.1) source = none := by
  apply Feedback.no_decision_of_unsat_with_bank_model (fixture_shape false) positive_unsat
  use fun _ => false
  apply (TernaryTriples.withFrame_model ..).mpr
  exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (SilentPivot.tautology_iff_eval _).mp (old_round_taut _ r hr) _, (local_units false _).mpr ⟨rfl,rfl⟩⟩

theorem mixed_feedback_decides : decideWith (book source.1) source = some false := by
  have recognized : exactCheck (ownBanks source) = true :=
    (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width (fixture_width false))).mpr
      fun a _ _ live _ _ => (positive_no_model a live).elim
  let g := compact (hull (ownBanks source))
  have ready : summary (ownBanks source) = some g := by simp [g,summary,recognized]
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width (fixture_width false)) ready
  have keptEmpty : kept source g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r _
    have yes : JointPivot.implies (g,[r]) = true := (JointPivot.implies_spec g [r] thin).mpr fun a live =>
      (positive_no_model a ((meaning a).mp live)).elim
    simp [yes]
  have hit : projectWith (book source.1) source = some g.dedup := by
    unfold projectWith
    rw [ready,Option.map_some,finish,keptEmpty,List.append_nil]
  have available : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next bad => exact (bad (List.all_eq_true.mpr fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))).elim
  have planned : decideWith (book source.1) source = some (TwoSAT.solve g.dedup) := by
    rw [decideWith,hit,Option.bind_some,available]
  have no : TwoSAT.solve g.dedup = false := Bool.eq_false_iff.mpr fun yes =>
    positive_unsat ((decideWith_sound (fixture_width false) planned).mp yes)
  simpa [no] using planned

private theorem scan_reaches {f : CNF Nat} {ends : Nat × Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (present : ends ∈ PairUniversalErase.pairs f) (unsat : ¬ f.Satisfiable)
    (hit : decideWith (book f) (f,ends) = some false) : scan f (book f) = some false := by
  cases chosen : scan f (book f) with
  | none =>
    unfold scan at chosen
    have absent := List.findSome?_eq_none_iff.mp chosen ends present
    rw [hit] at absent
    contradiction
  | some answer =>
    have no : answer = false := Bool.eq_false_iff.mpr fun yes =>
      unsat ((scan_sound wide chosen).mp yes)
    rw [no]

theorem mixed_probe_decides : probe source.1 = some false := by
  have global : XORSAT.solve (AffineCertificate.extract source.1) = true := by decide +kernel
  have noEarly : ¬ (!XORSAT.solve (AffineCertificate.extract source.1)) = true := by simp [global]
  have shape := (EUThreeSAT.syntaxCheck_iff _).mpr (fixture_shape false)
  have present : source.2 ∈ PairUniversalErase.pairs source.1 := by decide +kernel
  unfold probe probeWith
  rw [ite_eq_right noEarly,ite_eq_left shape]
  exact scan_reaches (fixture_width false) present positive_unsat mixed_feedback_decides

theorem flipped_parity_removes_guard : (fixture true).1.Satisfiable ∧
    guard ∉ frame (cache (fixture true).1) (AffineCertificate.extract (fixture true).1) (fixture true).2 := by
  let a (v : Nat) := v == 5 || v == 6 || v == 7
  refine ⟨⟨a,by decide +kernel⟩,?_⟩
  intro used
  have exteriorModel : (outsideRows (fixture true)).eval a = true := by decide +kernel
  have yes := (CNF.eval_eq_true_iff ..).mp (frame_sound exteriorModel) guard used
  exact Bool.false_ne_true ((show guard.eval a = false by decide +kernel).symm.trans yes)

theorem k33_global_probe : probe ProjectionWidth.K33Parity.cnf = some false := by
  decide +kernel

private def zeroInputs : XORSAT.System := [⟨[0],false⟩,⟨[1],false⟩]
private def positivePair : CNF Nat := [[(0,true),(1,true)]]

theorem mixed_test_incomplete : mixedDenied zeroInputs ([],positivePair) = false ∧
    ¬ ∃ a, zeroInputs.Holds a ∧ positivePair.eval a = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,zeros,yes⟩
  have first := zeros ⟨[0],false⟩ (by simp [zeroInputs])
  have second := zeros ⟨[1],false⟩ (by simp [zeroInputs])
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at first second
  simp [positivePair,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,first,second] at yes

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Controls
