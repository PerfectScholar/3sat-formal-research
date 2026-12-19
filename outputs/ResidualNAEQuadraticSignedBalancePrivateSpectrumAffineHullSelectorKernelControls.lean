import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelCache

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Controls

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def shared : System := [[(0,1),(1,-1)],[(1,1),(2,-1)]]
def nonunit : System := [[(0,1),(1,-2)]]
def zeroForced : System := [[(0,1),(1,1)],[(0,1),(1,-1)]]
def globalOpposites : System := [[(0,1),(1,1),(2,1),(3,1)],[(0,1),(1,1),(2,-1),(3,-1)]]
def odd : System := [[(0,1),(1,1),(2,1)]]

def reduce (vs : System) : System := compressedCached (names vs,basis vs) vs

theorem shared_cleared : bad (basis shared) (names shared).length=false ∧ reduce shared=[[],[]] := by decide +kernel

theorem nonunit_rejected : bad (basis nonunit) (names nonunit).length=true ∧
    ((List.range (names nonunit).length).any (zeroColumn (basis nonunit)))=false := by decide +kernel

theorem nonunit_dead : ¬∃ a,Satisfies nonunit a := bad_reject nonunit nonunit_rejected.1

theorem zero_rejected : bad (basis zeroForced) (names zeroForced).length=true := by decide +kernel

theorem global_cleared : bad (basis globalOpposites) (names globalOpposites).length=false ∧
    reduce globalOpposites=[[],[]] := by decide +kernel

theorem global_live : ∃ a,Satisfies globalOpposites a := by
  refine (compressed_exact globalOpposites).mp ⟨fun _=>false,?_⟩
  have eq := (compressed_cached_exact globalOpposites).symm.trans global_cleared.2
  rw [eq]
  intro v vm
  simp at vm
  subst v
  rfl

theorem odd_passes : bad (basis odd) (names odd).length=false ∧
    ((reduce odd).map List.length).sum=3 := by decide +kernel

theorem odd_dead : ¬∃ a,Satisfies odd a := by
  rintro ⟨a,fit⟩
  have read := fit [(0,1),(1,1),(2,1)] List.mem_cons_self
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [Gram.read,Gram.entryValue,Gram.spinVal,h0,h1,h2] at read

#print axioms shared_cleared
#print axioms nonunit_rejected
#print axioms nonunit_dead
#print axioms zero_rejected
#print axioms global_cleared
#print axioms global_live
#print axioms odd_passes
#print axioms odd_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Controls

