import ResidualNAEQuadraticSignedBalancePrivateSpectrumGlobal
import ResidualNAEQuadraticSignedBalancePrivateSpectrum

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models exterior_poly)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev MaskRow := Vertices×List Nat
abbrev MaskRows := List MaskRow
abbrev MaskState := Equations×MaskRows

def Holds (a : Nat→Bool) (r : MaskRow) : Prop := r.1.countP (Literal.eval a)∈r.2
def MaskModels (s : MaskState) (a : Nat→Bool) : Prop := s.1.Holds a ∧ ∀ r∈s.2,Holds a r

def project (s : State) (r : Vertices) : MaskRow :=
  (shared (outside s r) r,mask (outside s r) r)

def reduce (s : State) : MaskState := (s.1,s.2.map (project s))

theorem reduce_models (s : State) (a : Nat→Bool) : MaskModels (reduce s) a↔ProjectedModels s a := by
  constructor
  · rintro ⟨linear,rows⟩
    exact ⟨linear,fun r rm=>rows (project s r) (List.mem_map_of_mem rm)⟩
  · rintro ⟨linear,rows⟩
    refine ⟨linear,?_⟩
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    exact rows q qm

theorem reduce_exact (s : State) : (∃ a,MaskModels (reduce s) a)↔∃ a,Models s a :=
  (exists_congr (reduce_models s)).trans (projection_exact s)

theorem output_bound (s : State) (r : MaskRow) (rm : r∈(reduce s).2) :
    r.2.length≤r.1.length+1 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp rm
  exact mask_count _ _

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev G := XORSAT.encoding
private abbrev S := encPair G RS
abbrev encMaskRow := encPair R Ns
abbrev encMaskRows := encList encMaskRow
abbrev encMaskState := encPair G encMaskRows

theorem project_poly : ComputableInPolyTime (fun q : State×Vertices=>project q.1 q.2)
    (encPair S R) encMaskRow := by
  let parts := exterior_poly.prod (snd S R)
  exact (shared_poly.prod mask_poly).comp parts

theorem reduce_poly : ComputableInPolyTime reduce S encMaskState :=
  (fst G RS).prod (mapWithInput (f:=project) (snd G RS) project_poly)

#print axioms reduce_exact
#print axioms output_bound
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global
