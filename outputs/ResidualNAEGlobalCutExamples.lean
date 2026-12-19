import ResidualNAEGlobalCutNative

/-! Finite cut certificates and a pair-multiplicity-preserving trade. -/
namespace CanonicalResidual.NAE.GlobalCut

open Cslib.Logic.PL

private theorem fano_rows : recover NAE.fano = fanoTriples := by decide +kernel

theorem fano_global_improvement :
    ProjectionWidth.AffinePairSaturation.reject NAE.fano = false ∧ reject NAE.fano = true := by
  refine ⟨ProjectionWidth.AffinePairSaturation.NAEBarrier.fano_rejects_neither.1,?_⟩
  rw [reject,fano_rows]
  decide +kernel

def dilute : CNF Nat := NAE.fano ++ NAE.encodeRows [[8,9,10]]

private def diluteRows : EdgeRows := fanoTriples ++ [[8,9,10]]

private def localScopes : CNF Nat := oneScope fanoTriples ++ oneScope [[8,9,10]]

private theorem dilute_rows : recover dilute = diluteRows := by decide +kernel

private def side (v : Nat) : Bool := decide (v ≤ 7)

private theorem no_crossing : ∀ e ∈ topology diluteRows, e.2.2 = false ∧ side e.1 = side e.2.1 := by
  decide +kernel

private theorem fills_cliques :
    ∀ v ∈ vertexNames diluteRows, ∀ w ∈ vertexNames diluteRows,
      side w = side v → w = v ∨ (v,w,false) ∈ topology diluteRows := by
  decide +kernel

private theorem scope_dilute (v : Nat) (live : v ∈ vertexNames diluteRows) :
    componentScope (vertexNames diluteRows) (topology diluteRows) v =
      ((vertexNames diluteRows).filter fun w => side w == side v).map (·,true) := by
  let m (w : Nat) : Bool := side w != side v
  have agrees : ParityReach.Solves (topology diluteRows,[(v,false)]) m := by
    constructor
    · intro e he
      obtain ⟨bit,same⟩ := no_crossing e he
      simp [m,same,bit]
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      simp [m]
  unfold componentScope
  dsimp only
  apply congrArg (List.map (·,true))
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,beq_iff_eq]
  constructor
  · intro member
    have b := ParityReach.anchored_forces agrees member
    change m w = false at b
    simpa [m] using b
  · intro same
    apply HornPair.relative_iff.mpr
    rcases fills_cliques v live w hw same with rfl | adjacent
    · exact .start List.mem_cons_self
    · exact .step (ParityReach.Reach.start (List.mem_cons_self : (v,false) ∈ [(v,false)]))
        ((ParityReach.adjacent_iff ..).mpr (Or.inl (by simpa using adjacent)))

private theorem factored_dilute : componentScopes diluteRows = localScopes := by
  unfold componentScopes
  dsimp only
  rw [List.map_congr_left (fun v hv => scope_dilute v hv)]
  decide +kernel

theorem separate_scopes_improve :
    reject dilute = false ∧ checkCNF dilute 1 localScopes = true ∧ rejectFactored dilute = true := by
  have low : check diluteRows 1 localScopes = true := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · have bound : decide
      (budget (oneScope diluteRows) < 2*(1*(4*diluteRows.length) +
        (negative (litPairs (oneScope diluteRows))).length)) = false := by decide +kernel
    rw [reject,dilute_rows]
    simp only [check,bound,Bool.and_false]
  · simpa only [checkCNF,dilute_rows] using low
  · simpa only [rejectFactored,dilute_rows,factored_dilute] using low

private def left : EdgeRows := [[1,2,3],[1,4,5],[2,4,6],[3,5,6]]
private def right : EdgeRows := [[1,2,4],[1,3,5],[2,3,6],[4,5,6]]

theorem distinct_equal_pair_formulas :
    left ≠ right ∧ (∀ a : Nat → Bool, (NAE.encodeRows left).eval a = (NAE.encodeRows right).eval a) := by
  have same : (pairTable left).Perm (pairTable right) := by decide +kernel
  refine ⟨by decide +kernel,fun a => Bool.eq_iff_iff.mpr ?_⟩
  rw [encodedRows_exact,encodedRows_exact]
  exact same_pair_counts (by unfold TripleRows; decide +kernel)
    (by unfold TripleRows; decide +kernel) (List.perm_iff_count.mp same) a

end CanonicalResidual.NAE.GlobalCut
