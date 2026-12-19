import ResidualConditionalHornGroupedAffineQuotientRecursionPureControls
import ResidualConditionalHornGroupedAffineQuotientResidualMassBound
import ResidualSeedAutarkyBinaryExposure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess.BalancedHub

open Cslib.Logic.PL Cslib.Complexity
open PureSweep (BothSigns)
open ResidualMass (allTrue toggled wire cube link linked GateModels)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)
open SemanticSupport.SignedSaturation (wideRows)
open AutarkyWidth (Autarky)

set_option maxRecDepth 35000
set_option maxHeartbeats 9500000

/-- The new variable and the hub imply each other. Neither is pure. -/
def twin : Rows := [[(0,false),(1,true)],[(1,false),(0,true)]]

def balanced (names : List Nat) : Rows := linked names ++ twin

def hubs : Finset Nat := {0,1}

private theorem twin_eval {a : Nat → Bool} (zero : a 0 = true) (one : a 1 = true) :
    twin.eval a = true := by
  simp [twin,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,zero,one]

private theorem wire_above_hubs {j : Nat} (apart : j ≠ 0) (p : Fin 3) : 1 < wire j p := by
  unfold wire
  omega

private theorem twin_rows {r : Row} (used : r ∈ twin) : r.length = 2 := by
  simp only [twin,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> rfl

theorem balanced_width (names : List Nat) : WidthThree (balanced names) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact ResidualMass.linked_width names r h
  · rw [twin_rows h]; decide

theorem balanced_rank (names : List Nat) : rank (balanced names) = 4*names.length := by
  have few : wideRows twin = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr h
    have long := of_decide_eq_true h
    rw [twin_rows hr] at long
    omega
  change (wideRows (linked names ++ twin)).length = _
  rw [show wideRows (linked names ++ twin) = wideRows (linked names) ++ wideRows twin
    from List.filter_append _ _,few,List.append_nil]
  exact ResidualMass.linked_rank names

theorem balanced_models {names : List Nat} (away : 0 ∉ names) {j : Nat} (listed : j ∈ names) :
    GateModels (balanced names) j := by
  have apart : j ≠ 0 := fun h => away (h ▸ listed)
  have extend {a : Nat → Bool} (m : (linked names).eval a = true) (h0 : a 0 = true)
      (h1 : a 1 = true) : (balanced names).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact (CNF.eval_eq_true_iff ..).mp m r old
    · exact (CNF.eval_eq_true_iff ..).mp (twin_eval h0 h1) r new
  refine ⟨extend (ResidualMass.all_true_model names) rfl rfl,?_⟩
  intro s t separate
  have largeS := wire_above_hubs apart s
  have largeT := wire_above_hubs apart t
  exact extend (ResidualMass.toggle_model names j separate)
    (decide_eq_true (by omega)) (decide_eq_true (by omega))

private theorem gate_names_both (names : List Nat) : BothSigns (names.flatMap cube) := by
  rw [← ResidualMass.Controls.hub_restrict names,← Controls.linked_normalize names]
  exact PureSweep.normalize_both _

theorem balanced_both (names : List Nat) : BothSigns (balanced names) := by
  intro v live b
  have twinP (r : Row) (seen : r ∈ twin) : r ∈ balanced names := List.mem_append_right _ seen
  by_cases zero : v = 0
  · subst v
    cases b
    · exact ⟨[(0,false),(1,true)],twinP _ (by simp [twin]),by simp⟩
    · exact ⟨[(1,false),(0,true)],twinP _ (by simp [twin]),by simp⟩
  by_cases one : v = 1
  · subst v
    cases b
    · exact ⟨[(1,false),(0,true)],twinP _ (by simp [twin]),by simp⟩
    · exact ⟨[(0,false),(1,true)],twinP _ (by simp [twin]),by simp⟩
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp live
  have onGate : v ∈ CNF.vars (names.flatMap cube) := by
    rcases List.mem_append.mp hr with old | bridge
    · rcases List.mem_append.mp old with original | tie
      · exact CNF.mem_vars.mpr ⟨r,original,s,hl⟩
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tie
        simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with hub | gateway
        · exact (zero (congrArg Prod.fst hub)).elim
        · have eq : v = wire j 0 := congrArg Prod.fst gateway
          let q : Row := [(wire j 0,true),(wire j 1,true),(wire j 2,true)]
          have hq : q ∈ cube j := by simp [q,cube,AffineCertificate.rows]
          exact CNF.mem_vars.mpr ⟨q,List.mem_flatMap.mpr ⟨j,hj,hq⟩,true,by simp [q,eq]⟩
    · simp only [twin,List.mem_cons,List.not_mem_nil,or_false] at bridge
      rcases bridge with rfl | rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
        rcases hl with atLeft | atRight
      · exact (zero (congrArg Prod.fst atLeft)).elim
      · exact (one (congrArg Prod.fst atRight)).elim
      · exact (one (congrArg Prod.fst atLeft)).elim
      · exact (zero (congrArg Prod.fst atRight)).elim
  obtain ⟨q,hq,sign⟩ := gate_names_both names v onGate b
  exact ⟨q,List.mem_append_left _ (List.mem_append_left _ hq),sign⟩

theorem pure_fixed (names : List Nat) : PureSweep.normalize (balanced names) = balanced names := by
  rw [PureSweep.normalize_eq_prepare]
  exact PureSweep.prepare_of_both (balanced_both names)

theorem pure_mass_lower {names : List Nat} (away : 0 ∉ names) (distinct : names.Nodup)
    (enough : 2 ≤ names.length) :
    names.length*(4*(names.length-1)) ≤ ResidualMass.mass (requests (balanced names)) := by
  rw [requests,pure_fixed]
  exact ResidualMass.mass_lower_of_models (fun _ h => List.mem_append_left _ h)
    (fun _ h => balanced_models away h) (balanced_width names) (balanced_rank names).le distinct enough

private theorem gate_avoids_hubs {names : List Nat} (away : 0 ∉ names) {r : Row}
    (gate : r ∈ names.flatMap cube) {l : Lit} (used : l ∈ r) : l.1 ∉ hubs := by
  obtain ⟨j,hj,where_⟩ := List.mem_flatMap.mp gate
  obtain ⟨p,eq⟩ := ResidualMass.cube_name where_ used
  have bigger := wire_above_hubs (fun h => away (h ▸ hj)) p
  simp only [hubs,Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem bridge_hits {r : Row} (used : r ∈ twin) : ∃ l ∈ r, l.1 ∈ hubs ∧ l.2 = true := by
  simp only [twin,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨(1,true),by simp,by simp [hubs],rfl⟩
  · exact ⟨(0,true),by simp,by simp [hubs],rfl⟩

theorem hubs_autarky {names : List Nat} (away : 0 ∉ names) : Autarky (balanced names) hubs allTrue := by
  intro r hr touched
  rcases List.mem_append.mp hr with original | bridge
  · rcases List.mem_append.mp original with gate | tie
    · obtain ⟨l,hl,h⟩ := touched
      exact (gate_avoids_hubs away gate hl h).elim
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tie
      exact ⟨(0,true),by simp [link],by simp [hubs],rfl⟩
  · obtain ⟨l,hl,on,sgn⟩ := bridge_hits bridge
    exact ⟨l,hl,on,sgn.symm⟩

theorem hubs_exposure {names : List Nat} (away : 0 ∉ names) :
    SeedAutarky.BinaryExposure (balanced names) hubs := by
  intro r hr touched
  rcases List.mem_append.mp hr with original | bridge
  · rcases List.mem_append.mp original with gate | tie
    · obtain ⟨l,hl,h⟩ := touched
      exact (gate_avoids_hubs away gate hl h).elim
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tie
      exact le_rfl
  · rw [twin_rows bridge]

theorem erase_removes_connections {names : List Nat} (away : 0 ∉ names) :
    SeedAutarky.step (balanced names) ⊆ names.flatMap cube := by
  have live : hubs ⊆ (balanced names).vars.toFinset := by
    intro v hv
    have eq : v = 0 ∨ v = 1 := by simpa [hubs] using hv
    have row : ([(0,false),(1,true)] : Row) ∈ balanced names :=
      List.mem_append_right _ (by simp [twin])
    apply List.mem_toFinset.mpr
    rcases eq with rfl | rfl
    · exact CNF.mem_vars.mpr ⟨_,row,false,by simp⟩
    · exact CNF.mem_vars.mpr ⟨_,row,true,by simp⟩
  intro r retained
  have avoid {l : Lit} (inside : l ∈ r) : l.1 ∉ hubs :=
    SeedAutarky.step_avoids_binaryExposure (hubs_exposure away) live
      (hubs_autarky away) retained inside
  have source := (SeedAutarky.step_sublist (balanced names)).subset retained
  rcases List.mem_append.mp source with original | bridge
  · rcases List.mem_append.mp original with gate | tie
    · exact gate
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tie
      exact (avoid (l := (0,true)) (by simp [link]) (by simp [hubs])).elim
  · obtain ⟨l,hl,on,_⟩ := bridge_hits bridge
    exact (avoid hl on).elim

def exampleInput : Rows := balanced [1,2,3]

theorem example_before :
    PureSweep.normalize exampleInput = exampleInput ∧ (parts exampleInput).length = 1 ∧
    rank exampleInput = 12 ∧ 24 ≤ ResidualMass.mass (requests exampleInput) := by
  exact ⟨pure_fixed _,by decide +kernel,balanced_rank _,
    pure_mass_lower (names := [1,2,3]) (by decide) (by decide) (by decide)⟩

#print axioms balanced_models
#print axioms balanced_both
#print axioms pure_mass_lower
#print axioms hubs_autarky
#print axioms hubs_exposure
#print axioms erase_removes_connections
#print axioms example_before

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess.BalancedHub
