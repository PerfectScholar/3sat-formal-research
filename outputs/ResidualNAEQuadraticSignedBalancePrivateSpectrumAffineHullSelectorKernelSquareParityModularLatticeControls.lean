import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 7500000
set_option maxRecDepth 25000
attribute [local irreducible] ComputableInPolyTime

def integerProbe (n : Nat) (rs : Rows) (i : Nat) (b : Int) : Bool :=
  integerSolve n (coordinateRow n i b::rs)

theorem integer_probe_exact (n : Nat) (rs : Rows) (i : Nat) (b : Int) (hi : i<n) :
    integerProbe n rs i b=true↔∃ z : Nat→Int,z i=b∧∀ r∈rs,value n r z=r.2 := by
  rw [integerProbe,integer_solve_exact]
  constructor
  · rintro ⟨z,fit⟩
    have h := fit _ List.mem_cons_self
    rw [coordinate_value n i b z hi] at h
    exact ⟨z,h,fun r rm=>fit r (List.mem_cons_of_mem _ rm)⟩
  · rintro ⟨z,eq,fit⟩
    refine ⟨z,fun r rm=>?_⟩
    rcases List.mem_cons.mp rm with h|h
    · subst r
      rw [coordinate_value n i b z hi]
      exact eq
    · exact fit r h

theorem pin_divisor_same (n : Nat) (rs : Rows) (i : Nat) :
    divisor n (coordinateRow n i 0::rs)=divisor n (coordinateRow n i 1::rs) := by
  rfl

theorem integer_solve_body (n : Nat) (rs : Rows) :
    integerSolve n rs=(rationalCheck n rs && solve n (divisor n rs) rs) := by
  simp [integerSolve,restrictedSolve,joinRows]

def withDivisor (n : Nat) (d : Int) (rs : Rows) : Bool :=
  rationalCheck n rs && solve n d rs

def bothImpossible (n : Nat) (rs : Rows) (i : Nat) : Bool :=
  let r0 := coordinateRow n i 0::rs
  let r1 := coordinateRow n i 1::rs
  let d := divisor n r0
  !(withDivisor n d r0) && !(withDivisor n d r1)

theorem both_impossible_exact (n : Nat) (rs : Rows) (i : Nat) :
    bothImpossible n rs i=(!(integerProbe n rs i 0) && !(integerProbe n rs i 1)) := by
  simp only [bothImpossible,withDivisor,integerProbe,integer_solve_body,←pin_divisor_same n rs i]

def integerRejects (vs : System) : Bool :=
  let n := (names vs).length
  let rs := Precision.compile vs
  !(integerSolve n rs) ||
    (List.range n).any (fun i=>bothImpossible n rs i)

theorem integer_rejects_sound (vs : System) (reject : integerRejects vs=true) :
    ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  let n := (names vs).length
  let rs := Precision.compile vs
  let z := Precision.bits (names vs) a
  have feasible : ∀ r∈rs,value n r z=r.2 := Precision.compile_sound vs a fit
  have first := (integer_solve_exact n rs).mpr ⟨z,feasible⟩
  change (!(integerSolve n rs) || (List.range n).any _)=true at reject
  rw [first] at reject
  simp only [Bool.not_true,Bool.false_or,List.any_eq_true,List.mem_range,both_impossible_exact,Bool.and_eq_true] at reject
  obtain ⟨i,hi,h0,h1⟩ := reject
  cases he : a ((names vs).getD i 0)
  · have eq : z i=0 := by
      change PrimitiveModFour.truth (a ((names vs).getD i 0))=0
      rw [he]
      rfl
    rw [(integer_probe_exact n rs i 0 hi).mpr ⟨z,eq,feasible⟩] at h0
    contradiction
  · have eq : z i=1 := by
      change PrimitiveModFour.truth (a ((names vs).getD i 0))=1
      rw [he]
      rfl
    rw [(integer_probe_exact n rs i 1 hi).mpr ⟨z,eq,feasible⟩] at h1
    contradiction

abbrev IP := encPair Src (encPair U I)

attribute [local irreducible] coordinateRow integerSolve in
theorem integer_probe_poly : ComputableInPolyTime (fun p : Query×Nat×Int=>integerProbe p.1.1 p.1.2 p.2.1 p.2.2) IP encBool := by
  let q := fst Src (encPair U I)
  let i := snd Src (encPair U I)
  let row := coordinate_poly.comp (q.fst'.prod i)
  exact integer_solve_poly.comp (q.fst'.prod (cons' row q.snd'))

attribute [local irreducible] rationalCheck solve in
theorem with_divisor_poly : ComputableInPolyTime (fun p : Nat×Int×Rows=>withDivisor p.1 p.2.1 p.2.2) QI encBool :=
  bool_and' (rational_check_poly.comp ((fst U (encPair I Rs)).prod (snd U (encPair I Rs)).snd')) solve_poly

attribute [local irreducible] coordinateRow divisor withDivisor in
theorem both_impossible_poly : ComputableInPolyTime (fun p : Query×Nat=>bothImpossible p.1.1 p.1.2 p.2) (encPair Src U) encBool := by
  let q := fst Src U
  let i := snd Src U
  let r0 := cons' (coordinate_poly.comp (q.fst'.prod (i.prod (const (0:Int))))) q.snd'
  let r1 := cons' (coordinate_poly.comp (q.fst'.prod (i.prod (const (1:Int))))) q.snd'
  let stage := (q.fst'.prod r0).prod r1
  let base := fst Src Rs
  let next := (base.fst'.prod (divisor_poly.comp base)).prod (base.snd'.prod (snd Src Rs))
  let C := encPair U I
  let p := fst C (encPair Rs Rs)
  let rows := snd C (encPair Rs Rs)
  let a := with_divisor_poly.comp (p.fst'.prod (p.snd'.prod rows.fst'))
  let b := with_divisor_poly.comp (p.fst'.prod (p.snd'.prod rows.snd'))
  exact (bool_and' (bool_not.comp a) (bool_not.comp b)).comp (next.comp stage)

private abbrev Vs := encList Direction.encVector

attribute [local irreducible] bothImpossible integerSolve Precision.compile names in
theorem integer_rejects_poly : ComputableInPolyTime integerRejects Vs encBool := by
  let n := (length_list N).comp names_poly
  let rs := Precision.compile_poly
  let scan := anyWithInput (test:=fun (p : Query) i=>bothImpossible p.1 p.2 i)
    (unary_range' (fst U Rs)) both_impossible_poly
  let entry := n.prod rs
  exact bool_or' (bool_not.comp (integer_solve_poly.comp entry)) (scan.comp entry)

theorem odd_divisor_gap : integerSolve 2 [([6,9],2)]=false := by decide +kernel

theorem odd_divisor_mod2 : solve 2 2 [([6,9],2)]=true := by decide +kernel

theorem rational_only_gap : rationalCheck 2 [([6,9],2)]=true := by decide +kernel

theorem inconsistent_rational : integerSolve 1 [([1],0),([1],1)]=false := by decide +kernel

theorem inconsistent_modular_accepts :
    solve 1 (divisor 1 [([1],0),([1],1)]) [([1],0),([1],1)]=true := by decide +kernel

theorem compatible_parity : restrictedSolve 1 [([2],2)] [([1],1)] 2=true := by decide +kernel

theorem incompatible_parity : restrictedSolve 1 [([2],2)] [([1],0)] 2=false := by decide +kernel

theorem prior_gap_automatic : integerRejects ProductFeedback.Controls.oddGap=true := by decide +kernel

def jointGap : System := [[(0,2),(1,3),(2,7)]]

theorem joint_gap_survives : integerRejects jointGap=false := by decide +kernel

theorem joint_gap_unsat : ¬∃ a,Satisfies jointGap a := by
  rintro ⟨a,fit⟩
  have h := fit [(0,2),(1,3),(2,7)] List.mem_cons_self
  simp [Gram.read,Gram.entryValue] at h
  cases b0 : a 0 <;> cases b1 : a 1 <;> cases b2 : a 2 <;>
    simp [Gram.spinVal,b0,b1,b2] at h

#print axioms integer_probe_exact
#print axioms pin_divisor_same
#print axioms both_impossible_exact
#print axioms integer_rejects_sound
#print axioms integer_probe_poly
#print axioms both_impossible_poly
#print axioms integer_rejects_poly
#print axioms odd_divisor_gap
#print axioms odd_divisor_mod2
#print axioms rational_only_gap
#print axioms inconsistent_rational
#print axioms inconsistent_modular_accepts
#print axioms compatible_parity
#print axioms incompatible_parity
#print axioms prior_gap_automatic
#print axioms joint_gap_survives
#print axioms joint_gap_unsat

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

