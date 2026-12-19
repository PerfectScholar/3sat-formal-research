import ResidualAffineCoverGrouped
import ResidualAffineCoverGuardScopePairShared

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverGuard.Restriction (rank)
open AffineRelativeBasis (holds_append select select_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (sums sums_represent value_zero)
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good encode_sat)

set_option maxRecDepth 13500
set_option maxHeartbeats 3900000

def RawCover (q : Query) (e : Eqn) : Prop :=
  ∀ a : Assignment,q.1.Holds a → e.Holds a →
    ∃ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1) ∧ rank q.1 d = 2 ∧ Enclosed q.1 e d ∧ d.Holds a

theorem prepare_cover_exact (q : Query) (e : Eqn) : Cover (prepare q) e ↔ RawCover q e := by
  constructor
  · intro covered a on eOn
    obtain ⟨rows,used,inside,hit⟩ := covered a on eOn
    obtain ⟨d,hd,live,two,rfl⟩ := prepare_mem.mp used
    exact ⟨d,hd,live,two,fun t base dOn => inside t base ((select_exact q.1 d t base).mpr dOn),
      (select_exact q.1 d a on).mp hit⟩
  · intro covered a on eOn
    obtain ⟨d,hd,live,two,inside,hit⟩ := covered a on eOn
    exact ⟨select q.1 d,prepare_mem.mpr ⟨d,hd,live,two,rfl⟩,
      fun t base selected => inside t base ((select_exact q.1 d t base).mp selected),(select_exact q.1 d a on).mpr hit⟩

private theorem replace_side {s : Query} {e r : Eqn}
    (proper : ProperSide s.1 e) (covered : Cover s e)
    (same : ∀ a : Assignment,s.1.Holds a → (r.Holds a ↔ e.Holds a)) :
    ProperSide s.1 r ∧ Cover s r := by
  refine ⟨⟨?_,fun yes => proper.2 (fun a on => (same a on).mp (yes a on))⟩,?_⟩
  · obtain ⟨a,on⟩ := proper.1
    obtain ⟨eOn,base⟩ := (side_exact ..).mp on
    exact ⟨a,(side_exact ..).mpr ⟨(same a base).mpr eOn,base⟩⟩
  · intro a base rOn
    obtain ⟨d,used,inside,on⟩ := covered a base ((same a base).mp rOn)
    exact ⟨d,used,fun t b h => (same t b).mpr (inside t b h),on⟩

theorem candidates_complete {s : Query} {e : Eqn} (legal : WellPrepared s)
    (proper : ProperSide s.1 e) (covered : Cover s e) :
    ∃ r ∈ candidates s,∀ a : Assignment,s.1.Holds a → (r.Holds a ↔ e.Holds a) := by
  obtain ⟨a,on⟩ := proper.1
  obtain ⟨eOn,base⟩ := (side_exact ..).mp on
  obtain ⟨d,used,inside,_⟩ := covered a base eOn
  obtain ⟨live,_,two⟩ := legal d used
  obtain ⟨r,listed,same⟩ := sums_represent live inside
  refine ⟨r,?_ ,fun t board => ?_⟩
  · apply List.mem_dedup.mpr
    apply List.mem_flatMap.mpr
    exact ⟨d,used,by simpa only [List.take_of_length_le two.le] using listed⟩
  · rw [← value_zero r t,← value_zero e t,same t board]

theorem equations_complete {q : Query} {e : Eqn}
    (proper : ProperSide q.1 e) (cover : RawCover q e) :
    ∃ r ∈ equations q,∀ a : Assignment,q.1.Holds a → (r.Holds a ↔ ¬ e.Holds a) := by
  let s := prepare q
  have legal := prepare_valid q
  have full : Cover s e := (prepare_cover_exact q e).mpr cover
  obtain ⟨r,used,same⟩ := candidates_complete legal proper full
  have marked := (kills_exact legal r).mpr (replace_side proper full same)
  refine ⟨AffineWidthTwo.negate r,List.mem_map_of_mem (List.mem_filter.mpr ⟨used,marked⟩),?_⟩
  intro a on
  exact (AffineWidthTwo.negate_exact ..).trans (not_congr (same a on))

theorem equations_sound {q : Query} {a : Assignment} (model : AffineCoverClosure.Holds q a) :
    (equations q).Holds a := by
  intro r used
  obtain ⟨e,marked,rfl⟩ := List.mem_map.mp used
  have full := ((kills_exact (prepare_valid q) e).mp (List.mem_filter.mp marked).2).2
  apply (AffineWidthTwo.negate_exact ..).mpr
  intro eOn
  obtain ⟨d,used,_,_,_,denied⟩ := (prepare_cover_exact q e).mp full a model.1 eOn
  exact model.2 d used denied

theorem tighten_exact (q : Query) (a : Assignment) :
    AffineCoverClosure.Holds (tighten q) a ↔ AffineCoverClosure.Holds q a := by
  simp only [tighten,AffineCoverClosure.Holds,holds_append]
  exact ⟨fun ⟨⟨board,_⟩,denials⟩ => ⟨board,denials⟩,
    fun h => ⟨⟨h.1,equations_sound (q := q) h⟩,h.2⟩⟩

def run (q : Query) : Option Bool :=
  let r := AffineCoverPairClosure.close q
  if r.2.isEmpty then some (XORSAT.solve r.1) else AffineCoverPairClosure.run (tighten r)

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then
    run (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f))
  else none

theorem run_keeps_prior {q : Query} {bit : Bool} (old : AffineCoverPairClosure.run q = some bit) :
    run q = some bit := by
  by_cases done : (AffineCoverPairClosure.close q).2.isEmpty = true
  · simpa [run,done] using (show some (XORSAT.solve (AffineCoverPairClosure.close q).1) = some bit by
      simpa [AffineCoverPairClosure.run,AffineCoverPairClosure.finish,done] using old)
  · simp [AffineCoverPairClosure.run,AffineCoverPairClosure.finish,done] at old

theorem run_exact {q : Query} {bit : Bool} (hit : run q = some bit) :
    bit = true ↔ AffineCoverLeaf.SAT q := by
  by_cases done : (AffineCoverPairClosure.close q).2.isEmpty = true
  · apply AffineCoverPairClosure.run_exact
    simpa [run,AffineCoverPairClosure.run,AffineCoverPairClosure.finish,done] using hit
  · have found : AffineCoverPairClosure.run (tighten (AffineCoverPairClosure.close q)) = some bit := by
      simpa [run,done] using hit
    have solved := AffineCoverPairClosure.run_exact found
    exact solved.trans ((exists_congr (tighten_exact _)).trans (exists_congr (AffineCoverPairClosure.close_exact q)))

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) : bit = true ↔ f.Satisfiable := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp well
    have good := shift_good shape
    have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
      intro c hc zero
      obtain ⟨l,used,eq⟩ := support_mem.mp zero
      have check := List.all_eq_true.mp (good.2 c hc) l used
      simp [eq] at check
    have compiled := exists_congr (AffineCoverGuard.Restriction.ScopePair.Shared.compile_exact good.1 nz)
    have bridge : AffineCoverLeaf.SAT (AffineCoverGuard.Linear.query (shift f)) ↔ f.Satisfiable := by
      rw [← encode_sat shape]
      simp [AffineCoverGuard.Linear.query,AffineCoverLeaf.SAT,AffineSystem.Holds,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode]
    exact (run_exact hit).trans (compiled.trans bridge)
  · contradiction

theorem runCNF_keeps_prior {f : CNF Nat} {bit : Bool}
    (old : AffineCoverGuard.Restriction.ScopePair.Shared.run f = some bit) : runCNF f = some bit := by
  unfold AffineCoverGuard.Restriction.ScopePair.Shared.run at old
  split at old
  · rename_i well
    simpa [runCNF,well] using run_keeps_prior old
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverGrouped

