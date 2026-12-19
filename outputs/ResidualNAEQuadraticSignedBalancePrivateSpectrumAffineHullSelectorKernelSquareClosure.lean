import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquare

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 2200000

def linearReduce (vs : System) : Option System :=
  let ctx := Kernel.prepare vs
  if bad ctx.2 ctx.1.length then none else some (compressedCached ctx vs)

theorem reduce_none (vs : System) (hit : linearReduce vs=none) : ¬∃ a,Satisfies vs a := by
  by_cases h : bad (basis vs) (names vs).length=true
  · exact bad_reject vs h
  · simp [linearReduce,Kernel.prepare,h] at hit

theorem reduce_some (vs reduced : System) (hit : linearReduce vs=some reduced) :
    (∃ a,Satisfies reduced a)↔∃ a,Satisfies vs a := by
  by_cases h : bad (basis vs) (names vs).length=true
  · simp [linearReduce,Kernel.prepare,h] at hit
  · have eq : compressedCached (names vs,basis vs) vs=reduced := by
      simpa [linearReduce,Kernel.prepare,h] using hit
    rw [←eq,compressed_cached_exact]
    exact compressed_exact vs

def closeWith (next : System→Option Bool) (vs : System) : Option Bool :=
  match linearReduce vs with
  | none=>some false
  | some reduced=>if Kernel.emptySystem reduced then some true else next reduced

theorem close_exact (next : System→Option Bool)
    (nextSound : ∀ vs b,next vs=some b→(b=true↔∃ a,Satisfies vs a))
    (vs : System) (b : Bool) (hit : closeWith next vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  cases h : linearReduce vs with
  | none =>
    have eq : b=false := by simpa [closeWith,h] using hit.symm
    subst b
    exact iff_of_false (by decide) (reduce_none vs h)
  | some reduced =>
    by_cases empty : Kernel.emptySystem reduced=true
    · have eq : b=true := by simpa [closeWith,h,empty] using hit.symm
      exact iff_of_true eq ((reduce_some vs reduced h).mp (Kernel.empty_sat reduced empty))
    · exact (nextSound reduced b (by simpa [closeWith,h,empty] using hit)).trans (reduce_some vs reduced h)

def search : Nat→System→Option Bool
  | 0,vs=>closeWith (fun _=>none) vs
  | d+1,vs=>closeWith (fun reduced=>search d (liftSystem reduced)) vs

theorem search_exact (d : Nat) (vs : System) (b : Bool) (hit : search d vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  induction d generalizing vs b with
  | zero =>
    exact close_exact (fun _=>none) (fun _ _ h=>by contradiction) vs b hit
  | succ d ih =>
    apply close_exact (fun reduced=>search d (liftSystem reduced)) _ vs b hit
    intro reduced ans h
    exact (ih (liftSystem reduced) ans h).trans (lift_exact reduced)

theorem close_monotone (old new : System→Option Bool)
    (extendsNext : ∀ vs b,old vs=some b→new vs=some b) (vs : System) (b : Bool)
    (h : closeWith old vs=some b) : closeWith new vs=some b := by
  cases hr : linearReduce vs with
  | none => simpa [closeWith,hr] using h
  | some reduced =>
    by_cases empty : Kernel.emptySystem reduced=true
    · simpa [closeWith,hr,empty] using h
    · simpa [closeWith,hr,empty] using extendsNext reduced b (by simpa [closeWith,hr,empty] using h)

theorem search_stable (d : Nat) (vs : System) (b : Bool) (hit : search d vs=some b) :
    search (d+1) vs=some b := by
  induction d generalizing vs b with
  | zero =>
    exact close_monotone (fun _=>none) (fun reduced=>search 0 (liftSystem reduced))
      (fun _ _ h=>by contradiction) vs b hit
  | succ d ih =>
    exact close_monotone (fun reduced=>search d (liftSystem reduced))
      (fun reduced=>search (d+1) (liftSystem reduced))
      (fun reduced ans h=>ih (liftSystem reduced) ans h) vs b hit

theorem search_later (d extra : Nat) (vs : System) (b : Bool) (hit : search d vs=some b) :
    search (d+extra) vs=some b := by
  induction extra with
  | zero => exact hit
  | succ extra ih => exact search_stable (d+extra) vs b ih

#print axioms reduce_none
#print axioms reduce_some
#print axioms close_exact
#print axioms search_exact
#print axioms search_stable
#print axioms search_later

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

