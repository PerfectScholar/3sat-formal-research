import ResidualCoverageJoin

/-! Binary-name polynomial reduction to connected inputs with no coverage probes. -/
namespace CanonicalResidual.CoverageJoin

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime Phase

private def linkRow : Clause Nat := [(0,true),(1,true),(3,true)]

def native (f : CNF Nat) : CNF Nat :=
  let base := SplitSigns.query f
  base.relabel even ++ (base.relabel odd ++ [linkRow])

theorem native_poly : ComputableInPolyTime native encCNF encCNF := by
  have doubled : ComputableInPolyTime (fun v : Nat => 2*v) encNat encNat :=
    binary_mul.comp ((const (2 : Nat)).prod id')
  have ev : ComputableInPolyTime (fun v => even v) encNat encNat := doubled
  have od : ComputableInPolyTime (fun v => odd v) encNat encNat := binary_add' doubled (const 1)
  exact listAppend' ((CNF.computableInPolyTime_relabel ev).comp SplitSigns.query_poly)
    (listAppend' ((CNF.computableInPolyTime_relabel od).comp SplitSigns.query_poly)
      (const ([linkRow] : CNF Nat)))

theorem native_encode (f : CNF Nat) :
    encode (native f) = joined (SplitSigns.split (encode (SupportBlindReduction.reduceThreeSAT f))) := by
  unfold native joined
  rw [encode_append,encode_append,encode_rename,encode_rename,SplitSigns.query_encode]
  have constant : encode ([linkRow] : CNF Nat) = {bridge} := by decide
  rw [constant]

theorem native_sat (f : CNF Nat) : (native f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,native_encode,joined_split_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

private theorem native_width (f : CNF Nat) : ∀ c ∈ native f, c.length ≤ 3 := by
  have origin : ∀ c ∈ SplitSigns.query f, c.length ≤ 3 := (SplitSigns.query_fixed 8 (by decide) f).1.1.1.1
  intro c hc
  rcases List.mem_append.mp hc with left | rest
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
    simpa only [Clause.length_relabel] using origin r hr
  rcases List.mem_append.mp rest with right | marker
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
    simpa only [Clause.length_relabel] using origin r hr
  · obtain rfl := List.mem_singleton.mp marker
    exact le_rfl

private theorem split_anchor (f : Key) {v : Nat} (small : v < 18) : v ∈ vars (SplitSigns.split f) := by
  rw [SplitSigns.same_names]
  exact Separator.range_in_base f (Finset.mem_range.mpr small)

def ConnectedSkip (f : CNF Nat) : Prop :=
  let k := encode f
  (∀ c ∈ f, c.length ≤ 3) ∧ Components.blocks k = {vars k} ∧
    (∀ p ∈ TailCoverage.pairs k, TailCoverage.query (TailCoverage.cap k) k p = none) ∧
    ∀ s, SignedPlan.edges k s = ∅

theorem native_skip (f : CNF Nat) : ConnectedSkip (native f) := by
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  let g := SplitSigns.split seed
  have zero : 0 ∈ vars g := split_anchor seed (by decide)
  have one : 1 ∈ vars g := split_anchor seed (by decide)
  have size : 18 ≤ (vars g).card := SplitSigns.large seed
  refine ⟨native_width f,?_,?_,?_⟩
  · rw [native_encode]
    exact joined_component g zero one (by omega) (SplitSigns.has_broadcast seed true 0)
  · rw [native_encode]
    intro p present
    have live := (Finset.mem_product.mp (Finset.mem_filter.mp present).1).1
    exact queries_skip g zero one size p live
  · rw [native_encode]
    exact no_signed_edges g zero one size

theorem connectedSkip_npHard : NPHard encCNF {f | ConnectedSkip f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨native,native_poly,fun f =>
    ⟨fun yes => ⟨native_skip f,(native_sat f).mpr yes⟩,
      fun yes => (native_sat f).mp yes.2⟩⟩

theorem P_eq_NP_if_connectedSkip_solver (solver : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, ConnectedSkip f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ native)
    (runtime.comp native_poly) (fun f => (correct (native f) (native_skip f)).trans (native_sat f)) enc

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.connectedSkip_npHard
