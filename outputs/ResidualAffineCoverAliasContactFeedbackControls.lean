import ResidualAffineCoverAliasContactFeedbackShort
import ResidualAffineCoverAliasContactProjectionControls
import ResidualProbeTrace

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits (base)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private abbrev old := Projection.Controls.fixture
def fixture : CNF Nat := old ++ [[(7,true),(8,true),(0,false)],[(8,true),(9,true),(1,false)]]

private def seed : Clause Nat := [(0,false),(1,false)]
private def watch : Clause Nat := [(7,false),(8,false),(9,false)]
private def target : Clause Nat := [(7,true),(8,true),(9,true)]
private def request : SignedTriple := ((7,false),(8,false),(9,false))
private def bridge : Clause Nat := [(0,true),(1,true)]
private def core : CNF Nat := old.restrictList seed

private theorem source_name {f g : CNF Nat} (sub : f ⊆ g) {v : Nat} (seen : v ∈ f.distinctVars) :
    v ∈ g.distinctVars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩)

theorem bridge_in_first_round : bridge ∈ fresh fixture := by
  have before : Projection.denial ((0,false),(1,false)) ∈ Projection.project old :=
    Projection.Controls.learns_strict_pair
  obtain ⟨w,used,distinct,left,right⟩ := (Projection.project_exact old _).mp before
  have keep : old ⊆ fixture := fun _ h => List.mem_append_left _ h
  have same : fixture.restrictList seed = old.restrictList seed := by decide +kernel
  have track (b : Bool) : trial (query (fixture,Projection.withPivot ((0,false),(1,false)) w b)) =
      trial (query (old,Projection.withPivot ((0,false),(1,false)) w b)) := by
    unfold trial
    change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close ((fixture.restrictList seed).restrict w b)))) =
      (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close ((old.restrictList seed).restrict w b))))
    rw [same]
  have found : bridge ∈ Projection.project fixture :=
    (Projection.project_exact fixture ((0,false),(1,false))).mpr
      ⟨w,⟨source_name keep used.1,source_name keep used.2.1,source_name keep used.2.2⟩,distinct,
       (track false).trans left,(track true).trans right⟩
  have missing : ¬ Covered fixture bridge := by unfold Covered; decide +kernel
  exact mem_fresh.mpr ⟨Or.inr found,missing⟩

private theorem core_fixed : Fixed core := by
  have normal : Normalized core := by unfold Normalized; decide +kernel
  have ends : PrivateEnds core := by unfold PrivateEnds Own; decide +kernel
  apply fixed_of_identity_views normal
  rintro ⟨v,b⟩ _
  unfold Backbone.view
  rw [lookup_of_toggle (private_toggle ends v)]
  cases b <;> rfl

private theorem initial_probe_open : trial (fixture,watch) = false := by
  have one : quotient (fixture.restrictList watch) = core := by decide +kernel
  have stable : LinearFuel.close (fixture.restrictList watch) = core := by
    rw [LinearFuel.close,(rounds (fixture.restrictList watch) _).2,LinearFuel.quota,
      Function.iterate_succ_apply,one,iterate_of_fixed core_fixed]
  have yes : TwoSAT.solve (SourceTorso.binaryRows core) = true := by decide +kernel
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close (fixture.restrictList watch)))) = false
  rw [stable,yes]
  rfl

private theorem restrict_monotone {f g : CNF Nat} (keep : f ⊆ g) (ps : Clause Nat) :
    f.restrictList ps ⊆ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact keep
  | cons p tail ih => exact ih (CanonicalResidual.Probe.restrict_mono keep p.1 p.2)

private theorem after_probe_refuted : trial (advance fixture,watch) = true := by
  let g := (advance fixture).restrictList watch
  have oldRows : fixture ⊆ advance fixture := fun _ h => List.mem_append_left _ h
  have newRow : ([bridge] : CNF Nat) ⊆ advance fixture := by
    intro r hr
    obtain rfl : r = bridge := by simpa using hr
    exact List.mem_append_right _ bridge_in_first_round
  have left : ([(0,false)] : Clause Nat) ∈ g := restrict_monotone oldRows watch (by decide +kernel)
  have right : ([(1,false)] : Clause Nat) ∈ g := restrict_monotone oldRows watch (by decide +kernel)
  have both : bridge ∈ g := restrict_monotone newRow watch (by decide +kernel)
  apply trial_of_binary_unsat
  rintro ⟨a,model⟩
  have atRow (r : Clause Nat) (h : r ∈ g) (size : r.length ≤ 2) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp model r (SourceTorso.mem_binary.mpr ⟨h,size⟩)
  have no0 : a 0 = false := by simpa [Clause.eval_cons,Literal.eval] using atRow _ left (by decide)
  have no1 : a 1 = false := by simpa [Clause.eval_cons,Literal.eval] using atRow _ right (by decide)
  have clash := atRow _ both (by decide)
  simp [bridge,Clause.eval_cons,Literal.eval,no0,no1] at clash

private theorem permuted_restrict {ps qs : Clause Nat} (perm : ps.Perm qs)
    (distinct : (ps.map Prod.fst).Nodup) (f : CNF Nat) : f.restrictList ps = f.restrictList qs := by
  induction perm generalizing f with
  | nil => rfl
  | cons p _ ih =>
    simp only [CNF.restrictList_cons]
    exact ih (List.nodup_cons.mp distinct).2 _
  | swap p q tail =>
    have diff : q.1 ≠ p.1 := by
      have := (List.nodup_cons.mp distinct).1
      exact fun eq => this (List.mem_cons.mpr (Or.inl eq))
    simp only [CNF.restrictList_cons]
    rw [CanonicalResidual.Probe.restrict_comm _ diff]
  | trans p _ first second =>
    exact (first distinct f).trans (second ((p.map Prod.fst).nodup_iff.mp distinct) f)

private theorem no_earlier_triple {r : Clause Nat} (before : r ∈ learned fixture) (sub : r ⊆ target) : False := by
  have pn : r.Perm target := (List.subperm_of_subset
    (List.Nodup.of_map Prod.fst (Closure.learned_distinct before)) sub).perm_of_length_le
      (by rw [Closure.learned_width before]; decide)
  obtain ⟨t,found,shape⟩ := List.mem_map.mp before
  have perm : (pinsOf (fixture,t)).Perm watch := by
    have mapped := pn.map Std.Sat.Literal.negate
    rw [← shape] at mapped
    rcases t with ⟨⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩
    simpa [target,watch,pinsOf,Std.Sat.Literal.negate] using mapped
  have good : ((pinsOf (fixture,t)).map Prod.fst).Nodup :=
    (perm.map Prod.fst).nodup_iff.mpr (by decide)
  have yes := (refuted_exact.mp found).2.2
  change trial (fixture,pinsOf (fixture,t)) = true at yes
  have same : trial (fixture,pinsOf (fixture,t)) = trial (fixture,watch) := by
    unfold trial
    rw [permuted_restrict perm good fixture]
  exact Bool.false_ne_true ((same.trans initial_probe_open).symm.trans yes)

private theorem exact_target_models {l : Literal Nat} (seen : l ∈ target) :
    ∃ a : Nat → Bool,fixture.eval a = true ∧ ∀ m ∈ target,m.eval a = true → m = l := by
  simp only [target,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact ⟨fun v => [0,5,7].contains v,by decide +kernel⟩
  · exact ⟨fun v => [0,5,8].contains v,by decide +kernel⟩
  · exact ⟨fun v => [1,3,9].contains v,by decide +kernel⟩

private theorem no_short_cover {r : Clause Nat} (before : r ∈ Projection.project fixture)
    (sub : r ⊆ target) : False := by
  have missing : ∃ l ∈ target,l ∉ r := by
    by_contra! all
    have nd : target.Nodup := by decide
    have size := nd.length_le_of_subset all
    obtain ⟨p,rfl⟩ := Projection.project_rows before
    have impossible : ¬ target.length ≤ (Projection.denial p).length := by
      change ¬ 3 ≤ 2
      decide
    exact impossible size
  obtain ⟨l,hl,absent⟩ := missing
  obtain ⟨a,model,only⟩ := exact_target_models hl
  obtain ⟨p,rfl⟩ := Projection.project_rows before
  have satisfied := Projection.denial_sound before model
  obtain ⟨winner,onRow,yes⟩ := (Clause.eval_eq_true_iff ..).mp satisfied
  exact absent ((only winner (sub onRow) ((Literal.eval_eq_true_iff ..).mpr yes)) ▸ onRow)

theorem genuinely_new_second_round : target ∈ fresh (advance fixture) := by
  have names : Uses fixture (7,8,9) := by unfold Uses; decide +kernel
  have keep : fixture ⊆ advance fixture := fun _ h => List.mem_append_left _ h
  have retained : Uses (advance fixture) (7,8,9) :=
    ⟨source_name keep names.1,source_name keep names.2.1,source_name keep names.2.2⟩
  have found : request ∈ refuted (advance fixture) :=
    refuted_exact.mpr ⟨retained,by decide,after_probe_refuted⟩
  have learnedRow : target ∈ learned (advance fixture) :=
    List.mem_map.mpr ⟨request,found,rfl⟩
  refine mem_fresh.mpr ⟨Or.inl learnedRow,?_⟩
  rintro ⟨r,seen,len,sub⟩
  rcases List.mem_append.mp seen with source | earlier
  · have none : ¬ Covered fixture target := by unfold Covered; decide +kernel
    exact none ⟨r,source,len,sub⟩
  · exact ((mem_fresh.mp earlier).1).elim (fun h => no_earlier_triple h sub)
      (fun h => no_short_cover h sub)

theorem feedback_reaches_further :
    trial (fixture,watch) = false ∧ trial (advance fixture,watch) = true ∧
      target ∈ fresh (advance fixture) :=
  ⟨initial_probe_open,after_probe_refuted,genuinely_new_second_round⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback.Controls
