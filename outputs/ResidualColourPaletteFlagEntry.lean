import ResidualColourPaletteFlagsNative
import ResidualColourPaletteLocality
import ResidualColourSequentialPeelNative

namespace CanonicalResidual.ColourApexFold.SignedPairs.PaletteFlags

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin

def residual (cap : Nat) (q : Problem) : Option Graph :=
  (reduce q).bind (SequentialPeel.run cap)

theorem residual_exact (cap : Nat) (q : Problem) :
    PairQuotient.Feasible (residual cap q) ↔ ∃ m o,Matches q m ∧ Fits q.1 m o := by
  have source := reduce_exact q
  cases output : reduce q with
  | none => simpa only [residual,output,Option.bind_none] using source
  | some g =>
    have rest := SequentialPeel.run_exact cap g
    rw [output] at source
    simpa only [residual,output,Option.bind_some] using rest.trans source

def solve (cap : Nat) (q : Problem) : Option Bool :=
  SequentialPeel.classify (residual cap q)

theorem solve_exact {cap : Nat} {q : Problem} {b : Bool} (out : solve cap q = some b) :
    b = true ↔ ∃ m o,Matches q m ∧ Fits q.1 m o :=
  (SequentialPeel.classify_exact out).trans (residual_exact cap q)

private abbrev Q := encPair encCover encOrientations
private abbrev H := TileKeys.encNetwork
private abbrev O := encOption H

attribute [local irreducible] reduce SequentialPeel.run in
theorem residual_poly (cap : Nat) : ComputableInPolyTime (residual cap) Q O :=
  (optionElimWithInput (body := fun (_ : Problem) g => SequentialPeel.run cap g)
    reduce_poly (const (encOut := O) none) ((SequentialPeel.run_poly cap).comp (snd Q H))).of_enc_eq (fun q => by
      cases h : reduce q <;> simp [residual,h])

attribute [local irreducible] residual SequentialPeel.classify in
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption encBool) :=
  SequentialPeel.classify_poly.comp (residual_poly cap)

theorem zero_flags_are_base_colours (g : Graph) (m : Palette) :
    Matches (uniform false g,[]) m ↔ Proper g m := by
  constructor
  · intro fit
    have directed (x y : Nat) (a : x ∈ g.1) (b : y ∈ g.1) (edge : (x,y) ∈ g.2) : m x ≠ m y := by
      have used : (x,y,false) ∈ openLinks (uniform false g) :=
        open_link.mpr ⟨List.mem_map_of_mem (f := fun e : Edge => (e.1,e.2,false)) edge,a,b⟩
      have test : (m x == m y) = false := fit _ used
      exact fun eq => (Bool.eq_false_iff.mp test) (beq_iff_eq.mpr eq)
    intro x a y b edge
    exact (adjacent_iff.mp edge).elim (directed x y a b) (fun reverse => (directed y x b a reverse).symm)
  · intro proper e used
    have ⟨live,a,b⟩ := open_link.mp used
    obtain ⟨edge,listed,rfl⟩ := List.mem_map.mp live
    have apart := proper _ a _ b (adjacent_iff.mpr (.inl listed))
    exact Bool.eq_false_iff.mpr (fun eq => apart (beq_iff_eq.mp eq))

theorem zero_flags_preserve_base (g : Graph) :
    PairQuotient.Feasible (reduce (uniform false g,[])) ↔ Colourable g 3 := by
  let q : Problem := (uniform false g,[])
  rw [reduce_exact]
  constructor
  · rintro ⟨m,_,matched,_⟩
    exact ⟨m,(zero_flags_are_base_colours g m).mp matched⟩
  · rintro ⟨m,proper⟩
    have matched := (zero_flags_are_base_colours g m).mpr proper
    have checked : affineCheck q = true :=
      (AffineRows.test_exact ..).mpr (PaletteLocality.all_parallel_zero g)
    obtain ⟨o,fit⟩ := (affine_exact matched).mp checked
    exact ⟨m,o,matched,fit⟩

def fromCNFWithZeroFlags (f : CNF Nat) : Problem := (fromCNF f,[])

theorem from_cnf_zero_flags_exact (f : CNF Nat) :
    PairQuotient.Feasible (reduce (fromCNFWithZeroFlags f)) ↔ f.Satisfiable :=
  (zero_flags_preserve_base _).trans (OrientationFeedback.compile_exact f)

theorem from_cnf_zero_flags_poly :
    ComputableInPolyTime (reduce ∘ fromCNFWithZeroFlags) encCNF O :=
  reduce_poly.comp (from_cnf_poly.prod (const (encOut := encOrientations) []))

private def closedChain : Problem :=
  let p := PaletteLocality.closingInequality 3
  (p,[(query (stride p) 0 1,true),(query (stride p) 1 2,true),(query (stride p) 2 3,true)])

theorem affine_accepts_chain_but_solver_rejects :
    affineCheck closedChain = true ∧ solve 3 closedChain = some false := by decide +kernel

private def smallContraction : Problem :=
  let p : Cover := ([0,1,2],[(0,1,true),(1,2,false),(0,2,false)])
  (p,[(query (stride p) 0 1,true)])

theorem contraction_solves_small_instance :
    solve 3 smallContraction = some true := by decide +kernel

end CanonicalResidual.ColourApexFold.SignedPairs.PaletteFlags
