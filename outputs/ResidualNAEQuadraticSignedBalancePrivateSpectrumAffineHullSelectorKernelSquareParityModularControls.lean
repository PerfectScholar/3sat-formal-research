import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularSolver
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackRemainingGap

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

def coordinateRow (n i : Nat) (b : Int) : Row :=
  ((List.range n).map (fun j=>if j=i then 1 else 0),b)

theorem coordinate_value (n i : Nat) (b : Int) (z : Nat→Int) (hi : i<n) :
    value n (coordinateRow n i b) z=z i := by
  unfold value
  have h (j : Nat) (jm : j∈Finset.range n) : coeff (coordinateRow n i b) j=(if j=i then 1 else 0) :=
    List.getD_map_range _ 0 (Finset.mem_range.mp jm)
  calc
    _ = ∑ j∈Finset.range n, (if j=i then 1 else 0)*z j := by
      apply Finset.sum_congr rfl
      intro j jm
      rw [h j jm]
    _ = z i := by simp [ite_mul,Finset.sum_ite_eq',hi]

def probe (n : Nat) (m : Int) (rs : Rows) (i : Nat) (b : Int) : Bool :=
  solve n m (coordinateRow n i b::rs)

theorem probe_sound (n : Nat) (m : Int) (rs : Rows) (i : Nat) (b : Int) (z : Nat→Int)
    (hi : i<n) (pos : 0<m) (fit : ∀ r∈rs,Holds n m r z) (eq : z i=b) :
    probe n m rs i b=true := by
  apply (solve_exact _ _ _ pos).mpr
  refine ⟨z,?_⟩
  intro r rm
  rcases List.mem_cons.mp rm with h|h
  · subst r
    change Int.ModEq m (value n (coordinateRow n i b) z) b
    rw [coordinate_value n i b z hi,eq]
  · exact fit r h

def rejects (m : Int) (vs : System) : Bool :=
  let n := (names vs).length
  let rs := Precision.compile vs
  (List.range n).any (fun i=> !(probe n m rs i 0) && !(probe n m rs i 1))

theorem rejects_sound (m : Int) (vs : System) (pos : 0<m) (reject : rejects m vs=true) :
    ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  let n := (names vs).length
  let rs := Precision.compile vs
  let z := Precision.bits (names vs) a
  have feasible : ∀ r∈rs,Holds n m r z := by
    intro r rm
    rw [Holds,Precision.compile_sound vs a fit r rm]
  simp only [rejects,List.any_eq_true,List.mem_range,Bool.and_eq_true] at reject
  obtain ⟨i,hi,h0,h1⟩ := reject
  cases h : a ((names vs).getD i 0)
  · have eq : z i=0 := by
      change PrimitiveModFour.truth (a ((names vs).getD i 0))=0
      rw [h]
      rfl
    rw [probe_sound n m rs i 0 z hi pos feasible eq] at h0
    contradiction
  · have eq : z i=1 := by
      change PrimitiveModFour.truth (a ((names vs).getD i 0))=1
      rw [h]
      rfl
    rw [probe_sound n m rs i 1 z hi pos feasible eq] at h1
    contradiction

abbrev CCoord := encPair U (encPair U I)

theorem coordinate_poly : ComputableInPolyTime (fun p : Nat×Nat×Int=>coordinateRow p.1 p.2.1 p.2.2) CCoord R := by
  let q := fst CCoord U
  let j := snd CCoord U
  let cell := (beq j q.snd'.fst').ite (const (encOut:=I) (1:Int)) (const (0:Int))
  let cells := mapWithInput (f:=fun (p : Nat×Nat×Int) j=>if j=p.2.1 then (1:Int) else 0)
    (unary_range' (fst U (encPair U I))) (cell.of_enc_eq (encD:=I) (fun p=>by simp))
  exact cells.prod (snd U (encPair U I)).snd'

abbrev PInput := (Nat×Int×Rows)×Nat×Int
abbrev PI := encPair QI (encPair U I)

attribute [local irreducible] coordinateRow solve in
theorem probe_poly : ComputableInPolyTime (fun p : PInput=>probe p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) PI encBool := by
  let p := fst QI (encPair U I)
  let i := snd QI (encPair U I)
  let row := coordinate_poly.comp (p.fst'.prod i)
  exact solve_poly.comp (p.fst'.prod (p.snd'.fst'.prod (cons' row p.snd'.snd')))

private abbrev Vs := encList Direction.encVector
private abbrev MV := encPair I Vs

attribute [local irreducible] probe Precision.compile names in
theorem rejects_poly : ComputableInPolyTime (fun p : Int×System=>rejects p.1 p.2) MV encBool := by
  let vs := snd I Vs
  let n := (length_list N).comp (names_poly.comp vs)
  let rs := Precision.compile_poly.comp vs
  let input := n.prod ((fst I Vs).prod rs)
  let q := fst QI U
  let i := snd QI U
  let p0 := probe_poly.comp (q.prod (i.prod (const (0:Int))))
  let p1 := probe_poly.comp (q.prod (i.prod (const (1:Int))))
  let test := bool_and' (bool_not.comp p0) (bool_not.comp p1)
  let scan := anyWithInput (test:=fun (p : Input) i=> !(probe p.1 p.2.1 p.2.2 i 0) && !(probe p.1 p.2.1 p.2.2 i 1))
    (unary_range' (fst U (encPair I Rs))) test
  exact scan.comp input

theorem nonunit_dead : solve 1 6 [([4],3)]=false := by decide +kernel

theorem nonunit_live : solve 1 6 [([4],2)]=true := by decide +kernel

theorem prior_gap_rejects : rejects 6 ProductFeedback.Controls.oddGap=true := by decide +kernel

theorem prior_gap_unrestricted :
    solve (names ProductFeedback.Controls.oddGap).length 6 (Precision.compile ProductFeedback.Controls.oddGap)=true := by
  decide +kernel

theorem live_source : rejects 6 [[(0,1),(1,1)]]=false := by decide +kernel

#print axioms coordinate_value
#print axioms probe_sound
#print axioms rejects_sound
#print axioms probe_poly
#print axioms rejects_poly
#print axioms nonunit_dead
#print axioms nonunit_live
#print axioms prior_gap_rejects
#print axioms prior_gap_unrestricted
#print axioms live_source

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

