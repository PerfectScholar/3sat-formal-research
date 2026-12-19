import ResidualBinaryBankDemandRadiusFrame
import ResidualBinaryBankScopedExchangeBarrier

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open PairProjection (Input outsideRows)
open AffineHallDemands (positiveDemand)

set_option maxHeartbeats 2200000
set_option maxRecDepth 15500

theorem rejects_odd_pair {job : Job} {e g : AffineEquation Nat} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    (first : e ∈ job.1) (second : g ∈ job.1) (oddE : e.rhs = true) (oddG : g.rhs = true)
    (wideE : 2 < e.vars.length) (wideG : 2 < g.vars.length)
    (blocked : ¬ ∃ a,job.2.eval a = true ∧ (positiveDemand e).eval a = true ∧ (positiveDemand g).eval a = true) :
    probe job = some false := by
  let summary := BinaryAffine.summary job.2 (names job)
  let compiled := rows job summary
  let binary := job.2 ++ BinaryAffine.binaryCore compiled
  let wide := ChoicePath.remaining compiled
  have remains {d : AffineEquation Nat} (inside : d ∈ job.1) (odd : d.rhs = true) (large : 2 < d.vars.length) :
      positiveDemand d ∈ wide := by
    have offered : positiveDemand d ∈ compileRow summary d := by
      by_cases pass : ready summary d = true <;> simp [compileRow,pass,exactRows,odd]
    have contained : positiveDemand d ∈ compiled := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨d,inside,offered⟩)
    exact List.mem_filter.mpr ⟨contained,by simpa [positiveDemand] using large⟩
  have hr := remains first oddE wideE
  have hs := remains second oddG wideG
  have small_ : ∀ r ∈ binary,r.length ≤ 2 := fun r used =>
    (List.mem_append.mp used).elim (thin r) (BinaryAffine.binaryCore_width compiled r)
  have scope : ChoiceLeaf.Scoped (names job) wide := fun r h l hl => rows_scoped job summary r (List.mem_filter.mp h).1 l hl
  have cannot := (noPair_exact small_ (scope _ hr) (scope _ hs)).mpr (by
    rintro ⟨a,baseModel,rModel,sModel⟩
    have joined : (job.2.eval a && (BinaryAffine.binaryCore compiled).eval a) = true := by
      simpa only [binary,CNF.eval_append] using baseModel
    exact blocked ⟨a,(Bool.and_eq_true_iff.mp joined).1,rModel,sModel⟩)
  have stop : pairStops (BinaryAffine.summary binary (names job)) wide = true :=
    List.any_eq_true.mpr ⟨_,hr,List.any_eq_true.mpr ⟨_,hs,cannot⟩⟩
  have shape : job.2.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  unfold probe
  rw [ite_eq_left shape]
  change reply job summary = some false
  unfold reply residualReply
  change (match (if pairStops (BinaryAffine.summary binary (names job)) wide then some true else
      ChoiceLeaf.run (BinaryAffine.summary binary (names job)) wide) with
    | some true => some false
    | some false => if job.1.all (ready summary) then some true else none
    | none => none) = some false
  rw [ite_eq_left stop]

namespace Controls

private def left : List Nat := [0,1,2]
private def right : List Nat := [3,4,5]
private def oddLeft : AffineEquation Nat := ⟨left,true⟩
private def oddRight : AffineEquation Nat := ⟨right,true⟩
private def cross : CNF Nat := left.flatMap fun x => right.map fun y => [(x,false),(y,false)]
private abbrev obstruction : Job := ([oddLeft,oddRight],cross)

private theorem cross_width : ∀ r ∈ cross,r.length ≤ 2 := by
  intro r used
  obtain ⟨x,_,hy⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  simp

private theorem cross_excludes {f : CNF Nat} (included : cross ⊆ f) :
    ¬ ∃ a, f.eval a = true ∧ (positiveDemand oddLeft).eval a = true ∧ (positiveDemand oddRight).eval a = true := by
  rintro ⟨a,base,modelsL,modelsR⟩
  obtain ⟨l,hl,atL⟩ := (Clause.eval_eq_true_iff ..).mp modelsL
  obtain ⟨r,hr,atR⟩ := (Clause.eval_eq_true_iff ..).mp modelsR
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  have used : [(v,false),(w,false)] ∈ cross := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hw⟩
  have yes := (CNF.eval_eq_true_iff ..).mp base _ (included used)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,atL,atR] at yes

theorem demand_rejects_exchange_fixed_point :
    Exchange.refutes (Exchange.prepare obstruction.1 (BinaryCoreSummary.catalog (left ++ right)),cross) = false ∧
    probe obstruction = some false := by
  refine ⟨Exchange.Barrier.unsatisfiable_exchange_fixed_point.2.2,?_⟩
  exact rejects_odd_pair cross_width (e := oddLeft) (g := oddRight) (by simp) (by simp) rfl rfl
    (by decide +kernel) (by decide +kernel) (cross_excludes (fun _ h => h))

private def four : List Nat := [0,1,2,3]
private def sparseBase : CNF Nat := [[(0,false),(1,false)],[(2,false),(3,false)]]
private def sparseJob (charge : Bool) : Job := ([⟨four,charge⟩],sparseBase)
private def twoOn (v : Nat) := v == 0 || v == 2

theorem radius_two_long_row_is_exact :
    sparseBase.eval twoOn = true ∧ (four.filter twoOn).length = 2 ∧
    (compileRow (BinaryAffine.summary sparseBase (names (sparseJob false))) ⟨four,false⟩).eval twoOn = true ∧
    (compileRow (BinaryAffine.summary sparseBase (names (sparseJob true))) ⟨four,true⟩).eval twoOn = false ∧
    probe (sparseJob true) = some true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem unbounded_row_declines : probe ([⟨four,true⟩],[]) = none := by
  decide +kernel

private def padded (x y : Nat) : CNF Nat := [[(x,false),(y,false),(6,true)],[(x,false),(y,false),(6,false)]]
private def ternaryCross : CNF Nat := left.flatMap fun x => right.flatMap (padded x)
private def gates : CNF Nat := AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (3,4,5,true)
private def localRows : CNF Nat := [[(8,true),(9,true),(7,true)]]

def fixture : Input := (localRows ++ ternaryCross ++ gates,(8,9))

theorem fixture_shape : fixture.1.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem fixture_width : ∀ r ∈ fixture.1,r.length ≤ 3 := fun r hr => (fixture_shape r hr).1.le

private theorem fixture_outside : outsideRows fixture = ternaryCross ++ gates := by decide +kernel

private theorem padded_implies (x y : Nat) (a : Nat → Bool) (model : (padded x y).eval a = true) :
    Clause.eval a [(x,false),(y,false)] = true := by
  cases ax : a x <;> cases ay : a y <;> cases flag : a 6 <;>
    simp [padded,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,ax,ay,flag] at model ⊢

private theorem cross_in_prior : cross ⊆ Exchange.frame (book fixture.1) fixture.2 := by
  intro q hq
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
  apply Exchange.frame_covers
  apply Affine.frame_covers
  apply Feedback.learned_covers
  have group : padded x y ⊆ outsideRows fixture := fun _ used => by
    rw [fixture_outside]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,used⟩⟩)
  apply ScopedDenial.covers (group := padded x y) (p := fixture) (q := [(x,false),(y,false)])
  · apply tests_exact.mpr
    refine ⟨by simp,?_⟩
    let origin := [(x,false),(y,false),(6,true)]
    have has : origin ∈ outsideRows fixture := group (by simp [origin,padded])
    intro l used
    exact CNF.mem_vars.mpr ⟨origin,(List.mem_filter.mp has).1,l.2,
      List.mem_append_left [(6,true)] used⟩
  · exact group
  · intro r used
    have freshX : 6 ≠ x := by simp [left] at hx; omega
    have freshY : 6 ≠ y := by simp [right] at hy; omega
    simp only [padded,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp [TernaryTriples.remaining,freshX,freshY]
  · exact padded_implies x y
  · exact ⟨fun _ => true,by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval]⟩

private abbrev fixtureEquations := exteriorSystem (AffineCertificate.extract fixture.1) fixture.2

theorem scoped_empty_denial_learned : [] ∈ frame (book fixture.1) fixture.2 := by
  apply frame_learns (p := fixture) (tests_exact.mpr (by simp))
  let base := (directCore [] fixture ++ Feedback.denialPins []) ++ Exchange.frame (book fixture.1) fixture.2
  have thin : ∀ r ∈ base,r.length ≤ 2 := Feedback.conditioned_width fixture [] (Exchange.frame_width fixture)
  have g₁ : oddLeft ∈ fixtureEquations := by
    unfold fixtureEquations
    rw [exterior_extract fixture,fixture_outside]
    exact AffineCertificate.offered_of_rows (g := (0,1,2,true)) (by decide +kernel)
  have g₂ : oddRight ∈ fixtureEquations := by
    unfold fixtureEquations
    rw [exterior_extract fixture,fixture_outside]
    exact AffineCertificate.offered_of_rows (g := (3,4,5,true)) (by decide +kernel)
  have part : cross ⊆ base := fun _ hr => List.mem_append_right _ (cross_in_prior hr)
  have answer := rejects_odd_pair (job := (fixtureEquations,base)) thin g₁ g₂ rfl rfl
    (by decide +kernel) (by decide +kernel) (cross_excludes part)
  exact beq_iff_eq.mpr answer

theorem scoped_fixture_unsat : ¬ fixture.1.Satisfiable := by
  intro native
  obtain ⟨a,model⟩ := (PairProjection.project_sat fixture).mpr native
  rw [PairProjection.project,CNF.eval_append,Bool.and_eq_true] at model
  exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp (frame_sound model.1) [] scoped_empty_denial_learned)

theorem scoped_fixture_decides : decideWith (book fixture.1) fixture = some false := by
  have absent (a : Nat → Bool) : ¬ Models (ownBanks fixture) a := by
    intro live
    have base := ((TernaryTriples.withFrame_model ..).mp live).1
    exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp base [] scoped_empty_denial_learned)
  have yes : exactCheck (ownBanks fixture) = true :=
    (exactCheck_iff_majority (ownBanks_size _) (ownBanks_width fixture_width)).mpr
      fun a _ _ live _ _ => (absent a live).elim
  let g := compact (hull (ownBanks fixture))
  have chosen : summary (ownBanks fixture) = some g := by simp [summary,yes,g]
  obtain ⟨thin,models,_⟩ := summary_exact (ownBanks_size _) (ownBanks_width fixture_width) chosen
  have empty : kept fixture g = [] := List.filter_eq_nil_iff.mpr (fun r _ => by
    have yes := (JointPivot.implies_spec g [r] thin).mpr fun a live => (absent a ((models a).mp live)).elim
    simp [yes])
  have projected : projectWith (book fixture.1) fixture = some g.dedup := by
    unfold projectWith
    rw [chosen,Option.map_some,finish,empty,List.append_nil]
  have terminal : TwoTerminal.finishBinary g.dedup = some (TwoSAT.solve g.dedup) := by
    unfold TwoTerminal.finishBinary
    split
    · rfl
    · next bad => exact (bad (List.all_eq_true.mpr fun r hr => decide_eq_true (thin r (List.mem_dedup.mp hr)))).elim
  have planned : decideWith (book fixture.1) fixture = some (TwoSAT.solve g.dedup) := by
    rw [decideWith,projected,Option.bind_some,terminal]
  have off := Bool.eq_false_iff.mpr (fun hit => scoped_fixture_unsat ((decideWith_sound fixture_width planned).mp hit))
  simpa [off] using planned

end Controls
end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius
