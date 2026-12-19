import ResidualHornMinimumSamplesNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

set_option maxHeartbeats 1900000
set_option maxRecDepth 19000

/-- Every old admissible orientation is also an orientation of the full
ordinary formula to Horn. Shared literals cannot add positive occurrences. -/
theorem old_admission_implies_renamable {q : Mixed} {mask : Assignment}
    (old : PositiveDefects.OrientedHorn.Admits q mask) :
    Cofactor.HornBlock.Orientation.Renamable q.2 := by
  refine ⟨mask,fun c hc => ?_⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have posOnly (l : Literal Nat) (hl : l ∈ PolarityChange.row mask r) (pos : l.2 = true) :
      (PositiveDefects.OrientedHorn.privateNames q).contains l.1 = true := by
    obtain ⟨oldLit,inside,rfl⟩ := List.mem_map.mp hl
    apply List.contains_iff_mem.mpr
    by_contra outside
    exact Bool.noConfusion (pos.symm.trans (old.2 r hr oldLit inside outside))
  have keep : ((Cofactor.HornBlock.localClause (PositiveDefects.OrientedHorn.privateNames q)
      (PolarityChange.row mask r)).filter Prod.snd) =
      (PolarityChange.row mask r).filter Prod.snd := by
    rw [Cofactor.HornBlock.localClause,List.filter_filter]
    apply List.filter_congr
    intro l hl
    cases h : l.2
    · simp
    · simp [List.contains_iff_mem.mp (posOnly l hl h)]
  change ((PolarityChange.row mask r).filter Prod.snd).length ≤ 1
  rw [← keep]
  exact old.1 r hr

theorem process_retains {cap : Nat} {q : Mixed} {b : Bool}
    (old : PositiveDefects.OrientedHorn.process cap q = some b) : process cap q = some b := by
  have ok : q.1.length ≤ cap ∧ TwoSAT.solve (PositiveDefects.OrientedHorn.orientation q) = true := by
    by_cases limit : q.1.length ≤ cap
    · by_cases orient : TwoSAT.solve (PositiveDefects.OrientedHorn.orientation q) = true
      · exact ⟨limit,orient⟩
      · simp [PositiveDefects.OrientedHorn.process,limit,orient] at old
    · simp [PositiveDefects.OrientedHorn.process,limit] at old
  obtain ⟨m,shape⟩ := (PositiveDefects.OrientedHorn.orientation_available q).mp ok.2
  obtain ⟨b',new⟩ := process_total (cap := cap) (q := q) ok.1 (old_admission_implies_renamable shape)
  have same : b' = b := Bool.eq_iff_iff.mpr
    ((process_exact new).trans (PositiveDefects.OrientedHorn.process_exact old).symm)
  exact same ▸ new

theorem runMixed_retains {cap : Nat} {q : Mixed} {b : Bool}
    (old : PositiveDefects.OrientedHorn.runMixed cap q = some b) : runMixed cap q = some b := by
  by_cases valid : XORSAT.solve q.1 = true
  · have choice : PositiveDefects.OrientedHorn.process cap (PositiveDefects.OrientedHorn.prepare q) = some b :=
      by simpa [PositiveDefects.OrientedHorn.runMixed,valid] using old
    simpa [runMixed,valid] using process_retains choice
  · simpa [PositiveDefects.OrientedHorn.runMixed,runMixed,valid] using old

theorem runCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : PositiveDefects.OrientedHorn.runCNF cap f = some b) : runCNF cap f = some b := by
  let q := PositiveDefects.OrientedHorn.extract f
  cases seen : runMixed cap q with
  | some value =>
    have got : runCNF cap f = some value := by simp [runCNF,q,seen]
    have same : value = b := Bool.eq_iff_iff.mpr
      ((runCNF_exact got).trans (PositiveDefects.OrientedHorn.runCNF_exact old).symm)
    exact same ▸ got
  | none =>
    have absent : PositiveDefects.OrientedHorn.runMixed cap q = none := by
      cases found : PositiveDefects.OrientedHorn.runMixed cap q with
      | none => rfl
      | some _ => rw [runMixed_retains found] at seen; contradiction
    have next : PositiveDefects.OrientedHorn.runMixed cap (PositiveDefects.OrientedHorn.extractFrom f f)
        = some b := by
      have absent' : PositiveDefects.OrientedHorn.runMixed cap (PositiveDefects.OrientedHorn.extract f) = none := absent
      simpa [PositiveDefects.OrientedHorn.runCNF,absent'] using old
    have seen' : runMixed cap (PositiveDefects.OrientedHorn.extract f) = none := seen
    simpa [runCNF,seen'] using runMixed_retains next

private def signConflict : CNF Nat :=
  AffineCertificate.rows (0,1,2,true) ++
    [[(0,true),(20,true)],[(0,false),(20,false)],[(1,true),(21,true)],[(2,true),(22,true)]]

theorem raw_signed_rescue :
    PositiveDefects.OrientedHorn.runCNF 1 signConflict = none ∧
    runCNF 0 signConflict = none ∧ runCNF 1 signConflict = some true := by
  decide +kernel

private def oddOnIdentifiedPair : Mixed :=
  ([⟨[0,1,2],true⟩], [[(0,false),(1,true)],[(1,false),(0,true)],[(2,false)]])

theorem mixed_odd_pair :
    PositiveDefects.OrientedHorn.runMixed 1 oddOnIdentifiedPair = none ∧
    runMixed 1 oddOnIdentifiedPair = some false := by
  decide +kernel

private def pairDemand : Mixed := ([⟨[0],true⟩,⟨[1],true⟩],[])

theorem one_seed_does_not_always_suffice :
    search 1 pairDemand = false ∧ search 2 pairDemand = true := by
  decide +kernel

private def gatedParity : Mixed :=
  ([⟨[0,1],true⟩], [[(0,false),(1,true)],[(1,false),(2,true)]])

theorem extension_can_change_unseeded_reads :
    candidate gatedParity [] = false ∧
    candidate gatedParity [0] = false ∧
    candidate gatedParity [1] = true ∧ least gatedParity.2 [1] 2 = true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples
