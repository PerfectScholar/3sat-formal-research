import ResidualNAEQuadraticTwoSumForestRecoverLayout
import ResidualNAEQuadraticTwoSumForestPeelOrder

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

set_option maxHeartbeats 850000

abbrev Recovered := Layout × List Key

def trial (es : List Coupling) (ps : List Key) (l : Layout) : Option Recovered :=
  (peelOrder (Sparse.adjacency es l) ps).map (l,·)

def first (es : List Coupling) (ps : List Key) (rs : List Rates) (ss : List (List Key)) : Option Recovered :=
  ss.findSome? fun side => rs.findSome? fun r => trial es ps (side,r)

def discover (es : List Coupling) (ps : List Key) : Option Recovered :=
  let rs := Sparse.rates (Sparse.rateBank es ps)
  let small := first es ps rs (Sparse.short 2 ps)
  if small.isSome then small else first es ps rs (largeSides es ps)

private theorem first_sound {es : List Coupling} {ps : List Key} {rs : List Rates} {ss : List (List Key)}
    {l : Layout} {order : List Key} (hit : first es ps rs ss = some (l,order)) :
    order.Perm ps ∧ Peels (Sparse.adjacency es l) order := by
  obtain ⟨s,_,h⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨r,_,ordered⟩ := List.exists_of_findSome?_eq_some h
  cases seen : peelOrder (Sparse.adjacency es (s,r)) ps with
  | none => simp [trial,seen] at ordered
  | some peeled =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa [trial,seen] using ordered : ((s,r),peeled) = (l,order))
    exact peel_sound seen

theorem discover_sound {es : List Coupling} {ps : List Key} {l : Layout} {order : List Key}
    (h : discover es ps = some (l,order)) : order.Perm ps ∧ Peels (Sparse.adjacency es l) order := by
  dsimp only [discover] at h
  split at h <;> exact first_sound h

private theorem first_complete {es : List Coupling} {ps : List Key} {rs : List Rates} {ss : List (List Key)}
    {s : List Key} {r : Rates} (hs : s ∈ ss) (hr : r ∈ rs) (nd : ps.Nodup) (fit : HasForest es ps (s,r)) :
    ∃ out, first es ps rs ss = some out := by
  cases h : first es ps rs ss with
  | some out => exact ⟨out,rfl⟩
  | none =>
    have row := List.findSome?_eq_none_iff.mp h s hs
    have blocked := List.findSome?_eq_none_iff.mp row r hr
    obtain ⟨order,seen⟩ := peel_complete nd fit
    simp [trial,seen] at blocked

theorem discover_complete {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (fit : HasForest es ps l) :
    ∃ out, discover es ps = some out := by
  obtain ⟨side,seen,r,good⟩ := sides_complete sym nd fit
  obtain ⟨r',listed,kept⟩ := rates_complete good
  cases early : first es ps (Sparse.rates (Sparse.rateBank es ps)) (Sparse.short 2 ps) with
  | some p => exact ⟨p,by simp [discover,early]⟩
  | none =>
    rcases List.mem_append.mp seen with small | wide
    · obtain ⟨p,hit⟩ := first_complete small listed nd kept
      rw [early] at hit
      cases hit
    · obtain ⟨p,hit⟩ := first_complete wide listed nd kept
      exact ⟨p,by simp [discover,early,hit]⟩

#print axioms discover_sound
#print axioms discover_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
