import ResidualHornSharedProductFactored
import ResidualAffineObservationRankConservation

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (select select_sublist)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (sums xorRow)
open AffineCoverGuard.Restriction (findUnion candidateRows)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Local)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000

private theorem sums_local {ns : Names} {rs : Equations} (scope : Local ns rs)
    {r : Eqn} (used : r ∈ sums rs) : r.vars ⊆ ns := by
  induction rs generalizing r with
  | nil =>
    obtain rfl := List.mem_singleton.mp used
    exact fun _ hv => False.elim (List.not_mem_nil hv)
  | cons e rs ih =>
    have tail : Local ns rs := fun x hx => scope x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp (show r ∈ sums rs ++ (sums rs).map (xorRow e) from used)
      with earlier | later
    · exact ih tail earlier
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp later
      intro v hv
      rcases List.mem_append.mp (show v ∈ e.vars ++ x.vars from hv) with h | h
      · exact scope e List.mem_cons_self h
      · exact ih tail hx h

private theorem step_local {ns : Names} {q : Query}
    (board : Local ns q.1) (pending : ∀ d ∈ q.2, Local ns d) :
    Local ns (AffineCoverPairClosure.step q).1 := by
  intro r used
  cases first : AffineCoverClosure.pick q with
  | some p =>
    have prior : r ∈ (AffineCoverClosure.advance q).1 := by
      simpa only [AffineCoverPairClosure.step,first,Option.isSome_some,ite_true] using used
    rcases List.mem_append.mp (AffineCoverClosure.advance_scope r prior) with h | h
    · exact board r h
    · rcases List.mem_append.mp h with h | h
      · have bot : r = (⟨[],true⟩ : Eqn) := by simpa [AffineCoverLeaf.bottom] using h
        subst r
        exact fun _ hv => False.elim (List.not_mem_nil hv)
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        obtain ⟨d,hd,rx⟩ := List.mem_flatten.mp hx
        exact pending d hd x rx
  | none =>
    cases second : AffineCoverPairClosure.pickPair q with
    | none => exact board r (by simpa [AffineCoverPairClosure.step,first,second] using used)
    | some p =>
      have prior : r ∈ q.1 ++ [AffineWidthTwo.negate p.2.2] := by
        simpa [AffineCoverPairClosure.step,first,second,AffineCoverPairClosure.applyPair] using used
      rcases List.mem_append.mp prior with h | h
      · exact board r h
      · obtain rfl := List.mem_singleton.mp h
        obtain ⟨present,_,hit⟩ := AffineCoverPairClosure.pickPair_spec second
        have listed : p.2.2 ∈ candidateRows (q.1,(p.1,p.2.1)) := by
          unfold findUnion at hit
          split at hit
          · exact List.mem_of_find?_eq_some hit
          · contradiction
        have selected : Local ns ((select q.1 p.1).take 2) := fun x hx =>
          pending p.1 present x
            (List.mem_reverse.mp ((select_sublist ..).subset (List.mem_of_mem_take hx)))
        exact sums_local selected (r := p.2.2) listed

private theorem rounds_local {ns : Names} {q : Query} (board : Local ns q.1)
    (pending : ∀ d ∈ q.2, Local ns d) (n : Nat) :
    Local ns (AffineCoverPairClosure.step^[n] q).1 := by
  induction n with
  | zero => exact board
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_local ih (fun d hd => pending d ((AffineCoverPairClosure.rounds_geometry q n).2.subset hd))

theorem learned_scope (p : Frames) : Local (coordinateNames p) (reduce p).2 := by
  let q := source p
  change Local (coordinateNames p) (AffineCoverPairClosure.step^[q.2.length] q).1
  refine rounds_local ?_ ?_ _
  · intro e he v hv
    apply List.mem_dedup.mpr
    apply List.mem_append_right
    exact XORSAT.mem_labels.mpr ⟨e,he,hv⟩
  · intro d hd e he v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨x,b⟩,hl,rfl⟩ := List.mem_map.mp he
    have h : v = x := by
      simpa only [AffineClauseVolume.opposite,AffineClauseLearning.pin,List.mem_singleton] using hv
    subst v
    exact List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩))

theorem reduced_scope (p : Frames) : coordinateNames (reduce p) ⊆ coordinateNames p := by
  intro v hv
  rcases List.mem_append.mp (List.mem_dedup.mp hv) with h | h
  · obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp h
    exact List.mem_dedup.mpr (List.mem_append_left _
      (CNF.mem_vars.mpr ⟨r,(retained_sublist p).subset hr,b,hb⟩))
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
    exact learned_scope p e he hv

theorem rank_nonincrease {p : Frames} (live : XORSAT.Satisfiable (reduce p).2) :
    (Coordinates.prepare (reduce p)).2.length ≤ (Coordinates.prepare p).2.length := by
  refine Conditioned.free_length_le_rank (Conditioned.cutBasis_nodup ..)
    (fun _ hv => reduced_scope p (Coordinates.free_inside (reduce p) hv)) ?_
  intro wanted
  obtain ⟨a,ha,reads⟩ := Conditioned.cutBasis_realizes live (coordinateNames (reduce p)) wanted
  exact ⟨a,learned_inherits p a ha,reads⟩

theorem kernel_names_nonincrease (p : Frames) :
    (makeKernel p).1.length ≤ (Coordinates.makeKernel p).1.length := by
  by_cases live : XORSAT.solve (reduce p).2 = true
  · have possible := (XORSAT.solve_eq_true_iff _).mp live
    have old : XORSAT.solve p.2 = true := by
      obtain ⟨a,ha⟩ := possible
      exact (XORSAT.solve_eq_true_iff p.2).mpr ⟨a,learned_inherits p a ha⟩
    simpa only [makeKernel,Coordinates.makeKernel,live,old,ite_true] using rank_nonincrease possible
  · simp [makeKernel,Coordinates.makeKernel,live]

theorem kernel_pair_budget (p : Frames) :
    (Coordinates.job (makeKernel p)).2.1.length ≤ (Coordinates.makeKernel p).1.length ^ 2 :=
  (Coordinates.job_pair_bound _).trans (Nat.pow_le_pow_left (kernel_names_nonincrease p) _)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored
