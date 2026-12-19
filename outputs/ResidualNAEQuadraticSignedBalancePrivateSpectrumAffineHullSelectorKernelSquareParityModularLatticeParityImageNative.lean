import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImagePins

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

attribute [local irreducible] integerSolve Precision.completeBoard in
theorem integer_board_poly : ComputableInPolyTime (fun p : Query=>integerBoard p.1 p.2) Src G :=
  integer_solve_poly.ite Precision.complete_board_poly (const (encOut:=G) [⟨[],true⟩])

def integerRejectsOne (vs : System) : Bool :=
  let n := (names vs).length
  let rs := Precision.compile vs
  !(integerSolve n rs) || (List.range n).any (fun i=> !(integerProbe n rs i 0))

theorem one_pin_probe_same (vs : System) (i : Nat) (hi : i<(names vs).length) :
    bothImpossible (names vs).length (Precision.compile vs) i=
      !(integerProbe (names vs).length (Precision.compile vs) i 0) := by
  rw [both_impossible_exact,←compiled_pin_symmetry vs i hi]
  cases integerProbe (names vs).length (Precision.compile vs) i 0 <;> rfl

theorem integer_rejects_one_eq (vs : System) : integerRejectsOne vs=integerRejects vs := by
  let n := (names vs).length
  let rs := Precision.compile vs
  have same : (List.range n).any (fun i=> !(integerProbe n rs i 0))=
      (List.range n).any (fun i=>bothImpossible n rs i) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨i,im,h⟩
      exact ⟨i,im,(one_pin_probe_same vs i (List.mem_range.mp im)).trans h⟩
    · rintro ⟨i,im,h⟩
      exact ⟨i,im,(one_pin_probe_same vs i (List.mem_range.mp im)).symm.trans h⟩
  change (!(integerSolve n rs) || (List.range n).any (fun i=> !(integerProbe n rs i 0)))=
    (!(integerSolve n rs) || (List.range n).any (fun i=>bothImpossible n rs i))
  rw [same]

theorem integer_rejects_one_sound (vs : System) (reject : integerRejectsOne vs=true) : ¬∃ a,Satisfies vs a :=
  integer_rejects_sound vs ((integer_rejects_one_eq vs).symm.trans reject)

theorem surviving_integer_pins (vs : System) (live : integerRejectsOne vs=false) :
    integerSolve (names vs).length (Precision.compile vs)=true∧
      ∀ i<(names vs).length,integerProbe (names vs).length (Precision.compile vs) i 0=true := by
  change (!(integerSolve (names vs).length (Precision.compile vs)) ||
      (List.range (names vs).length).any (fun i=> !(integerProbe (names vs).length (Precision.compile vs) i 0)))=false at live
  have both := Bool.or_eq_false_iff.mp live
  refine ⟨by simpa using both.1,fun i hi=>?_⟩
  have h := (List.any_eq_false.mp both.2) i (List.mem_range.mpr hi)
  simpa using h

private abbrev Vs := encList Direction.encVector

attribute [local irreducible] integerProbe integerSolve Precision.compile names in
theorem integer_rejects_one_poly : ComputableInPolyTime integerRejectsOne Vs encBool := by
  let n := (length_list N).comp names_poly
  let rs := Precision.compile_poly
  let q := fst Src U
  let i := snd Src U
  let test := bool_not.comp (integer_probe_poly.comp (q.prod (i.prod (const (0:Int)))))
  let scan := anyWithInput (test:=fun (p : Query) i=> !(integerProbe p.1 p.2 i 0))
    (unary_range' (fst U Rs)) test
  let entry := n.prod rs
  exact bool_or' (bool_not.comp (integer_solve_poly.comp entry)) (scan.comp entry)

theorem surviving_parity_lift (vs : System) (g : Equations)
    (closed : ProductFeedback.fastClose vs=some g) (a : Nat→Bool) (base : g.Holds a)
    (live : integerRejectsOne (Saturation.quotient vs g)=false) :
    let q := Saturation.quotient vs g
    liftParity (names q).length (Precision.compile q) (fun i=>productPaint a ((names q).getD i 0)) := by
  let q := Saturation.quotient vs g
  let pattern := fun i=>productPaint a ((names q).getD i 0)
  have fit := (integer_solve_exact _ _).mp (surviving_integer_pins q live).1
  have close : ProductFeedback.close vs=some g := by simpa [ProductFeedback.fast_close_eq] using closed
  have dyadic := ProductFeedback.closed_dyadic vs g close a base
  exact (parity_image_exact _ _ pattern).mpr ⟨fit,(Precision.full_dyadic_projection _ _ pattern).mpr dyadic⟩

theorem surviving_single_pin_lift (vs : System) (g : Equations)
    (closed : ProductFeedback.fastClose vs=some g) (a : Nat→Bool) (base : g.Holds a)
    (live : integerRejectsOne (Saturation.quotient vs g)=false) :
    let q := Saturation.quotient vs g
    let pattern := fun i=>productPaint a ((names q).getD i 0)
    ∀ i<(names q).length,∃ z : Nat→Int,Dyadic.Matches z pattern∧
      z i=PrimitiveModFour.truth (pattern i)∧∀ r∈Precision.compile q,value (names q).length r z=r.2 := by
  dsimp only
  let q := Saturation.quotient vs g
  let pattern := fun i=>productPaint a ((names q).getD i 0)
  intro i hi
  have h0 := (surviving_integer_pins q live).2 i hi
  have h1 := (compiled_pin_symmetry q i hi).symm.trans h0
  exact exact_pin_adjust _ _ _ _ pattern h0 h1 hi (surviving_parity_lift vs g closed a base live) Int.ModEq.rfl

#print axioms integer_board_poly
#print axioms one_pin_probe_same
#print axioms integer_rejects_one_eq
#print axioms integer_rejects_one_sound
#print axioms surviving_integer_pins
#print axioms integer_rejects_one_poly
#print axioms surviving_parity_lift
#print axioms surviving_single_pin_lift

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

