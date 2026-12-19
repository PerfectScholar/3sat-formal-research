import ResidualBinaryBankScopedExchangeFrame

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.Controls

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows phase localProjection)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000

private def localForce (v : Nat) : CNF Nat :=
  [[(0,true),(1,true),(v,false)],[(0,true),(1,false),(v,false)],
   [(0,false),(1,true),(v,false)],[(0,false),(1,false),(v,false)]]

private def guard : Clause Nat := [(2,true),(3,true)]

private def links : CNF Nat :=
  [[(2,true),(5,true),(9,true)],[(3,true),(6,true),(9,false)],
   [(2,true),(5,false),(10,true)],[(3,true),(7,false),(10,false)],
   [(2,true),(8,false),(11,true)],[(3,true),(8,false),(11,false)],
   [(2,true),(12,false),(13,true)],[(3,true),(12,false),(13,false)]]

private def gates : CNF Nat := AffineCertificate.rows (5,6,8,false) ++ AffineCertificate.rows (5,7,12,false)

def fixture : Input := (localForce 2 ++ localForce 3 ++ links ++ gates,(0,1))

theorem fixture_shape : fixture.1.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width : ∀ r ∈ fixture.1,r.length ≤ 3 := fun r hr => (fixture_shape r hr).1.le

private theorem local_units (a : Nat → Bool) :
    (localProjection fixture).eval a = true ↔ a 2 = false ∧ a 3 = false := by
  have rows (x y : Bool) : phase fixture x y = [[(2,false)],[(3,false)]] := by cases x <;> cases y <;> decide +kernel
  simp [localProjection,PairProjection.disjoin_eval,rows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
    Clause.eval_nil,Literal.eval,Bool.and_eq_true]

private abbrev equations := exteriorSystem (AffineCertificate.extract fixture.1) fixture.2
private abbrev raw (q : Clause Nat) := directCore q fixture ++ Feedback.denialPins q
private abbrev prior := Affine.frame (cache fixture.1) (AffineCertificate.extract fixture.1) fixture.2
private abbrev candidates := pool (cache fixture.1)
private abbrev intf := prepare equations candidates
private abbrev plan : Plan := (intf,raw guard ++ prior)

private theorem gates_offered :
    AffineCertificate.equation (5,6,8,false) ∈ equations ∧ AffineCertificate.equation (5,7,12,false) ∈ equations := by
  unfold equations
  rw [exterior_extract fixture]
  exact ⟨AffineCertificate.offered_of_rows (by decide +kernel),AffineCertificate.offered_of_rows (by decide +kernel)⟩

private theorem boolCore (a : Nat → Bool) (sat : (raw guard).eval a = true) :
    (a 5 = true ∨ a 6 = true) ∧ (a 5 = false ∨ a 7 = false) ∧ a 8 = false ∧ a 12 = false := by
  have uses (r : Clause Nat) (seen : r ∈ raw guard) := (CNF.eval_eq_true_iff ..).mp sat r seen
  have r1 := uses [(5,true),(9,true)] (by decide +kernel)
  have r2 := uses [(6,true),(9,false)] (by decide +kernel)
  have r3 := uses [(5,false),(10,true)] (by decide +kernel)
  have r4 := uses [(7,false),(10,false)] (by decide +kernel)
  have r5 := uses [(8,false),(11,true)] (by decide +kernel)
  have r6 := uses [(8,false),(11,false)] (by decide +kernel)
  have r7 := uses [(12,false),(13,true)] (by decide +kernel)
  have r8 := uses [(12,false),(13,false)] (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · cases s : a 9 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,s] at r1 r2
    · exact Or.inl r1
    · exact Or.inr r2
  · cases s : a 10 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,s] at r3 r4
    · exact Or.inl r3
    · exact Or.inr r4
  · cases s : a 11 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,s] at r5 r6
    · exact r5
    · exact r6
  · cases s : a 13 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,s] at r7 r8
    · exact r7
    · exact r8

private theorem width_board (seen : ∀ r ∈ candidates,r.length ≤ 2) (g : CNF Nat)
    (inside : g.Sublist candidates) : ∀ r ∈ plan.2 ++ g,r.length ≤ 2 := by
  intro r used
  exact (List.mem_append.mp used).elim (Feedback.conditioned_width fixture guard (Affine.frame_width fixture) r)
    (fun h => seen r (inside.subset h))

private theorem board_equalities {g : CNF Nat} (narrow : ∀ r ∈ plan.2 ++ g,r.length ≤ 2)
    {a : Nat → Bool} (system : (board plan g).Holds a) : a 5 = a 6 ∧ a 5 = a 7 := by
  obtain ⟨original,derived⟩ := (holds_append ..).mp system
  have even := (prepare_holds ..).mp original
  have unit (v w : Nat) (used : [(v,false),(w,true)] ∈ raw guard)
      (forces : ∀ x,(raw guard).eval x = true → x v = false) : a v = false := by
    have core_label : v ∈ (plan.2 ++ g).vars := CNF.mem_vars.mpr
      ⟨[(v,false),(w,true)],List.mem_append_left _ (List.mem_append_left _ used),false,by simp⟩
    have known : (⟨[v],false⟩ : AffineEquation Nat) ∈ AffineFrameConsequences.hull (plan.2 ++ g) := by
      apply (AffineFrameConsequences.hull_iff narrow _).mpr
      refine ⟨by simp,by simpa using core_label,?_⟩
      intro x sat
      have rawTrue := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp sat r (List.mem_append_left _ (List.mem_append_left _ hr))
      simpa [AffineEquation.Holds] using forces x rawTrue
    simpa [AffineEquation.Holds] using derived _ known
  have t := unit 8 11 (by decide +kernel) (fun x model => (boolCore x model).2.2.1)
  have u := unit 12 13 (by decide +kernel) (fun x model => (boolCore x model).2.2.2)
  have e1 := even _ gates_offered.1
  have e2 := even _ gates_offered.2
  simp only [AffineCertificate.equation,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,t,u]
    at e1 e2
  cases x : a 5 <;> cases y : a 6 <;> cases z : a 7 <;> simp [x,y,z,Bool.add_eq_xor] at e1 e2 ⊢

theorem second_round_rejects : [] ∈ rounds plan 2 := by
  have covers := prepare_covered equations candidates
  have small : ∀ r ∈ candidates,r.length ≤ 2 := by
    intro r hr
    unfold candidates at hr
    rw [pool_exact] at hr
    exact (tests_exact.mp hr).1
  have first (r : Clause Nat) (used : r ∈ candidates) (law : ∀ a, (board plan []).Holds a → r.eval a = true) :
      r ∈ rounds plan 1 := (step_characterization covers).mpr ⟨used,Or.inr law⟩
  have inputWidth := width_board small [] (List.nil_sublist _)
  have xy : [(5,true),(6,false)] ∈ rounds plan 1 := by
    apply first _ (by decide +kernel)
    intro a sat
    have equal := (board_equalities inputWidth sat).1
    cases x : a 5 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← equal,x]
  have xz : [(5,false),(7,true)] ∈ rounds plan 1 := by
    apply first _ (by decide +kernel)
    intro a sat
    have equal := (board_equalities inputWidth sat).2
    cases x : a 5 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← equal,x]
  have inconsistent : ¬ (plan.2 ++ rounds plan 1).Satisfiable := by
    rintro ⟨a,yes⟩
    have holds := (CNF.eval_eq_true_iff ..).mp yes
    have rawTrue := (CNF.eval_eq_true_iff ..).mpr fun r hr => holds r (List.mem_append_left _ (List.mem_append_left _ hr))
    have check1 := holds _ (List.mem_append_right _ xy)
    have check2 := holds _ (List.mem_append_right _ xz)
    obtain ⟨clause1,clause2,_⟩ := boolCore a rawTrue
    cases x : a 5 <;> cases y : a 6 <;> cases z : a 7 <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z] at check1 check2 clause1 clause2
  have narrow := width_board small (rounds plan 1) (rounds_bounded plan 1)
  have void : (⟨[],true⟩ : AffineEquation Nat) ∈ AffineFrameConsequences.hull (plan.2 ++ rounds plan 1) :=
    (AffineFrameConsequences.hull_iff narrow _).mpr ⟨by decide,by simp,fun a live => (inconsistent ⟨a,live⟩).elim⟩
  change [] ∈ (step plan)^[1+1] []
  rw [Function.iterate_succ_apply']
  refine (step_characterization covers).mpr ⟨by decide +kernel,Or.inr ?_⟩
  intro a model
  have impossible := ((holds_append ..).mp model).2 _ void
  simp [AffineEquation.Holds,Bool.zero_eq_false] at impossible

private theorem new_rejection : refutes plan = true := by
  have enough : 2 ≤ candidates.length := by decide +kernel
  exact List.contains_iff_mem.mpr ((rounds_grow plan enough).subset second_round_rejects)

theorem reverse_learns_guard : guard ∈ frame (book fixture.1) fixture.2 := frame_learns (by decide +kernel) new_rejection

private theorem new_bank_empty (a : Nat → Bool) : ¬ Models (ownBanks fixture) a := by
  intro model
  obtain ⟨learned,localModel⟩ := (TernaryTriples.withFrame_model ..).mp model
  obtain ⟨ha,hb⟩ := (local_units a).mp localModel
  have yes := (CNF.eval_eq_true_iff ..).mp learned _ reverse_learns_guard
  simp [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,ha,hb] at yes

theorem fixture_unsat : ¬ fixture.1.Satisfiable := by
  intro original
  obtain ⟨a,model⟩ := (PairProjection.project_sat fixture).mpr original
  rw [PairProjection.project,CNF.eval_append,Bool.and_eq_true] at model
  exact new_bank_empty a ((TernaryTriples.withFrame_model ..).mpr ⟨frame_sound model.1,model.2⟩)

theorem reverse_pair_decides : decideWith (book fixture.1) fixture = some false := by
  have recognized : exactCheck (ownBanks fixture) = true :=
    (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width fixture_width)).mpr
      fun a _ _ model _ _ => (new_bank_empty a model).elim
  let g := compact (hull (ownBanks fixture))
  have ready : summary (ownBanks fixture) = some g := by simp [g,summary,recognized]
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width fixture_width) ready
  have outsideEmpty : kept fixture g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r _
    have yes : JointPivot.implies (g,[r]) = true := (JointPivot.implies_spec g [r] thin).mpr fun a live =>
      (new_bank_empty a ((meaning a).mp live)).elim
    simp [yes]
  have hit : projectWith (book fixture.1) fixture = some g.dedup := by
    unfold projectWith
    rw [ready,Option.map_some,finish,outsideEmpty,List.append_nil]
  have available : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next bad => exact (bad (List.all_eq_true.mpr fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))).elim
  have planned : decideWith (book fixture.1) fixture = some (TwoSAT.solve g.dedup) := by
    rw [decideWith,hit,Option.bind_some,available]
  have no : TwoSAT.solve g.dedup = false := Bool.eq_false_iff.mpr fun yes =>
    fixture_unsat ((decideWith_sound fixture_width planned).mp yes)
  simpa [no] using planned

theorem reverse_probe_decides : probe fixture.1 = some false := by
  have shape := (EUThreeSAT.syntaxCheck_iff _).mpr fixture_shape
  unfold probe
  rw [ite_eq_left shape]
  exact scan_reaches fixture_width (show fixture.2 ∈ PairUniversalErase.pairs fixture.1 by decide +kernel) reverse_pair_decides

private def rawCase (q : Clause Nat) : Prop := q = guard ∨ q = guard.reverse

private def a₀ (v : Nat) : Bool := v == 6 || v == 9
private def a₁ (v : Nat) : Bool := v == 5 || v == 10
private def a₂ (v : Nat) : Bool := v == 5 || v == 6 || v == 10

private def coreModels : List (Nat → Bool) := [a₀,a₁,a₂]

private theorem raw_core_model {q : Clause Nat} {a : Nat → Bool} (only : rawCase q) (used : a ∈ coreModels) :
    (raw q).eval a = true := by
  simp only [coreModels,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases only with rfl | rfl <;> rcases used with rfl | rfl | rfl <;> decide +kernel

private def mixedVector (v : Nat) := a₀ v + a₁ v + a₂ v

private theorem mixedVector_holds : equations.Holds mixedVector := by
  have certificate : equations.all (fun e => decide ((e.vars.map mixedVector).sum = e.rhs)) = true := by decide +kernel
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp certificate e he)

private theorem forward_guard_lives {q : Clause Nat} (only : rawCase q) : mixedDenied equations (q,raw q) = false := by
  have thin : ∀ r ∈ raw q,r.length ≤ 2 := by
    intro r hr
    exact (List.mem_append.mp hr).elim (directCore_width q fixture r) (Feedback.denialPins_width q r)
  have h₀ : (raw q).eval a₀ = true := by rcases only with rfl | rfl <;> decide +kernel
  have h₁ : (raw q).eval a₁ = true := by rcases only with rfl | rfl <;> decide +kernel
  have h₂ : (raw q).eval a₂ = true := by rcases only with rfl | rfl <;> decide +kernel
  have lift := PhaseJoin.AffineWidthTwo.mix3 (AffineFrameConsequences.hull_holds thin h₀)
    (AffineFrameConsequences.hull_holds thin h₁) (AffineFrameConsequences.hull_holds thin h₂)
  have sat : XORSAT.Satisfiable (mixedSystem equations (q,raw q)) :=
    ⟨mixedVector,(holds_append ..).mpr ⟨mixedVector_holds,lift⟩⟩
  exact Bool.eq_false_iff.mpr fun rejected => (mixedDenied_exact ..).mp rejected sat

private def mentions (q : Clause Nat) (v : Nat) : Bool := q.any fun l => l.1 == v

private def witness (a : Nat → Bool) (q : Clause Nat) (bits : Bool × Bool × Bool) (v : Nat) : Bool :=
  match v with
  | 2 | 3 => !mentions q v
  | 5 => bits.1
  | 6 => xor bits.1 bits.2.1
  | 7 => xor bits.1 bits.2.2
  | 8 => bits.2.1
  | 12 => bits.2.2
  | 9 | 10 | 11 | 13 => if mentions q v then a v else mentions q 2
  | _ => a v

private def inputs : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private theorem witness_table : coreModels.all (fun a => (tests fixture.1).all (fun q =>
    q.eval a || ((q == guard || q == guard.reverse) ||
      inputs.any fun b => (outsideRows fixture).eval (witness a q b) && !(q.eval (witness a q b))))) = true := by
  decide +kernel

private theorem miss_alternative {a : Nat → Bool} {q : Clause Nat}
    (core : a ∈ coreModels) (used : q ∈ tests fixture.1) (wrong : q.eval a = false) :
    rawCase q ∨ ∃ a,(outsideRows fixture).eval a = true ∧ q.eval a = false := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp witness_table a core) q used
  simp only [wrong,Bool.false_or,Bool.or_eq_true_iff,beq_iff_eq] at found
  rcases found with represented | extension
  · exact Or.inl represented
  · obtain ⟨b,_,yes⟩ := List.any_eq_true.mp extension
    exact Or.inr ⟨witness a q b,(Bool.and_eq_true_iff.mp yes).1,by simpa using (Bool.and_eq_true_iff.mp yes).2⟩

private theorem old_seeds {q : Clause Nat} (used : q ∈ Feedback.facts
    (Affine.seed (cache fixture.1) (AffineCertificate.extract fixture.1) fixture.2)) :
    q ∈ tests fixture.1 ∧ mixedDenied equations (q,raw q) = true := by
  obtain ⟨c,seen⟩ := Feedback.facts_exact.mp used
  obtain ⟨⟨key,on⟩,data,eq⟩ := List.mem_map.mp seen
  obtain ⟨same,marked⟩ := Prod.mk.inj eq
  change key = (q,c) at same
  subst key
  have noPrior : on = false := by
    obtain ⟨e,_,equal⟩ := List.mem_map.mp data
    exact (congrArg Prod.snd equal).symm
  have key := List.mem_map_of_mem (f := Prod.fst) data
  obtain ⟨tested,body⟩ := Feedback.prepared_exact (p := fixture) |>.mp key
  change c = raw q at body
  subst c
  exact ⟨tested,by simpa [noPrior] using marked⟩

private theorem old_round_model {a : Nat → Bool} (core : a ∈ coreModels) (n : Nat) :
    (Feedback.facts (Feedback.step^[n] (Affine.seed (cache fixture.1) (AffineCertificate.extract fixture.1) fixture.2))
      ).eval a = true := by
  induction n with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    obtain ⟨tested,mark⟩ := old_seeds used
    cases wrong : q.eval a
    · rcases miss_alternative core tested wrong with only | ⟨b,outer,no⟩
      · rw [forward_guard_lives only] at mark
        contradiction
      · have saved := (CNF.eval_eq_true_iff ..).mp (Affine.seed_sound outer) q used
        rw [no] at saved
        contradiction
    · rfl
  | succ n ih =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    cases wrong : q.eval a
    · have before := used
      rw [Function.iterate_succ_apply'] at before
      rcases Feedback.facts_step.mp before with retained | ⟨c,listed,failed⟩
      · have yes := (CNF.eval_eq_true_iff ..).mp ih q retained
        rw [wrong] at yes
        contradiction
      · rw [Feedback.round_keys,Affine.seed_keys] at listed
        obtain ⟨tested,body⟩ := Feedback.prepared_exact (p := fixture) |>.mp listed
        change c = raw q at body
        subst c
        rcases miss_alternative core tested wrong with only | ⟨b,outer,no⟩
        · have width := Feedback.conditioned_width fixture q (Affine.round_width fixture n)
          have noModel := (Feedback.blocked_exact width).mp failed
          apply (noModel ⟨a,?_⟩).elim
          rw [CNF.eval_append,Bool.and_eq_true]
          exact ⟨raw_core_model only core,ih⟩
        · have yes := (CNF.eval_eq_true_iff ..).mp (Affine.round_sound outer (n+1)) q used
          rw [no] at yes
          contradiction
    · rfl

theorem first_board_satisfiable : XORSAT.Satisfiable (board plan []) := by
  have width : ∀ r ∈ plan.2 ++ [],r.length ≤ 2 := by
    rw [List.append_nil]
    exact Feedback.conditioned_width fixture guard (Affine.frame_width fixture)
  have model {a : Nat → Bool} (core : a ∈ coreModels) : (plan.2 ++ []).eval a = true := by
    have h : prior.eval a = true := old_round_model core _
    have first := raw_core_model (q := guard) (Or.inl rfl) core
    rw [List.append_nil,CNF.eval_append,Bool.and_eq_true]
    exact ⟨first,h⟩
  have learned := PhaseJoin.AffineWidthTwo.mix3
    (AffineFrameConsequences.hull_holds width (model (a := a₀) (by simp [coreModels])))
    (AffineFrameConsequences.hull_holds width (model (a := a₁) (by simp [coreModels])))
    (AffineFrameConsequences.hull_holds width (model (a := a₂) (by simp [coreModels])))
  exact ⟨mixedVector,(holds_append ..).mpr ⟨(prepare_holds ..).mpr mixedVector_holds,learned⟩⟩

theorem reverse_needs_feedback : [] ∉ rounds plan 1 ∧ refutes plan = true := by
  refine ⟨?_,new_rejection⟩
  intro missed
  have no := ((step_characterization (prepare_covered equations candidates)).mp missed).2
  obtain ⟨a,yes⟩ := first_board_satisfiable
  rcases no with empty | holds
  · simp at empty
  · have impossible := holds a yes
    simp at impossible

theorem forward_pair_declines : Affine.decideWith (book fixture.1) fixture = none := by
  have old : Models (Affine.ownBanks fixture) a₀ := (TernaryTriples.withFrame_model ..).mpr
    ⟨old_round_model (by simp [coreModels]) _,(local_units _).mpr ⟨rfl,rfl⟩⟩
  cases answer : Affine.decideWith (book fixture.1) fixture with
  | none => rfl
  | some b =>
    obtain ⟨out,projected,terminal⟩ := Option.bind_eq_some_iff.mp answer
    have preserve := Affine.project_sat fixture_width projected
    obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp projected
    have binary := (TernaryPairs.finishBinary_available (finish fixture g)).mp (by rw [terminal]; rfl)
    have empty : kept fixture g = [] := by
      by_contra remains
      obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ remains
      have was : r ∈ fixture.1 := (List.mem_filter.mp (List.mem_filter.mp used).1).1
      have limit := binary r (List.mem_dedup.mpr (List.mem_append_right _ used))
      have length := (fixture_shape r was).1
      omega
    have yes := (summary_exact (Affine.ownBanks_size fixture) (Affine.ownBanks_width fixture_width) chosen).2.1 a₀ |>.mpr old
    apply (fixture_unsat (preserve.mp ⟨a₀,?_⟩)).elim
    unfold finish
    rw [empty,List.append_nil]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_dedup.mp hr)

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.Controls
