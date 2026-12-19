import ResidualNAEQuadraticCliqueFourClosureMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Iteration (evalInteger)
open scoped BigOperators

set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

abbrev Port := Fin 5
abbrev Input := Fin 4 → Bool
abbrev Output := Fin 2 → Bool

private def pattern (a b c d : Bool) : Input := ![a,b,c,d]

private def index (x : Input) : Nat :=
  (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat

private def decode (n : Nat) : Input := fun j => n.testBit j.val

def contract (x : Input) : Output :=
  fun j => ([0,1,1,0,1,0,3,1,2,0,3,2,3,2,2,3][index x]!).testBit j.val

def unitScore {n : Nat} (a b : Fin n → Bool) : Int :=
  ∑ i, intSpin (a i == b i) 1

def contrast (x y : Input) : Int := unitScore (contract x) (contract y) - unitScore x y

private def fastContrast (x y : Input) : Int :=
  (intSpin (contract x 0 == contract y 0) 1 + intSpin (contract x 1 == contract y 1) 1) -
    (intSpin (x 0 == y 0) 1 + intSpin (x 1 == y 1) 1 + intSpin (x 2 == y 2) 1 + intSpin (x 3 == y 3) 1)

private theorem contrast_eq (x y : Input) : contrast x y = fastContrast x y := by
  simp [contrast,fastContrast,unitScore,Fin.sum_univ_succ,add_assoc]

private theorem input_eta (x : Input) : x = pattern (x 0) (x 1) (x 2) (x 3) := by
  funext i
  fin_cases i <;> rfl

private theorem contrast_patterns :
    ∀ a b c d e f g h : Bool, |fastContrast (pattern a b c d) (pattern e f g h)| ≤ 2 := by
  decide +kernel

theorem contrast_bound (x y : Input) : |contrast x y| ≤ 2 := by
  rw [contrast_eq,input_eta x,input_eta y]
  exact contrast_patterns ..

private theorem inverse_contract_patterns :
    ∀ a b c d : Bool,
      contract (pattern (!a) (!b) (!c) (!d)) 0 = !(contract (pattern a b c d) 0) ∧
      contract (pattern (!a) (!b) (!c) (!d)) 1 = !(contract (pattern a b c d) 1) := by
  decide +kernel

theorem contract_complement (x : Input) (i : Fin 2) :
    contract (fun j => !x j) i = !(contract x i) := by
  have t := inverse_contract_patterns (x 0) (x 1) (x 2) (x 3)
  have left : (fun j => !x j) = pattern (!(x 0)) (!(x 1)) (!(x 2)) (!(x 3)) := input_eta _
  rw [left,input_eta x]
  fin_cases i
  · exact t.1
  · exact t.2

private def flip (b : Bool) (x : Input) : Input :=
  if b then x else fun i => !x i

private theorem contrast_flip (b c : Bool) (x y : Input) :
    contrast (flip b x) (flip c y) = intSpin (b == c) (contrast x y) := by
  have left {n : Nat} (a b : Fin n → Bool) :
      unitScore (fun i => !a i) b = -unitScore a b := by
    rw [unitScore,unitScore,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> cases b i <;> rfl
  have right {n : Nat} (a b : Fin n → Bool) :
      unitScore a (fun i => !b i) = -unitScore a b := by
    rw [unitScore,unitScore,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> cases b i <;> rfl
  have out (a : Input) : contract (fun i => !a i) = fun j => !contract a j :=
    funext (contract_complement a)
  cases b <;> cases c <;> simp [flip,contrast,out,left,right,intSpin] <;> omega

private abbrev LabelTuple := Nat × Nat × Nat × Nat

-- Column codes for the six signs among the four ports distinct from port zero.
private def columns : List LabelTuple :=
  [(3,3,3,3),(7,7,3,5),(7,3,7,5),(7,3,3,5),(7,3,5,7),(7,3,5,3),(7,3,5,5),(7,3,5,14),
   (3,7,7,5),(3,7,3,5),(3,3,7,5),(3,3,3,5),(7,11,13,9),(7,11,5,9),(7,3,13,9),(7,3,5,9),
   (3,7,5,7),(3,7,5,3),(7,11,9,13),(7,11,9,5),(3,3,5,7),(3,3,5,3),(7,3,9,13),(7,3,9,5),
   (3,7,5,5),(3,7,5,14),(3,7,13,9),(3,7,5,9),(3,7,9,13),(3,7,9,5),(3,3,5,5),(3,3,5,9),
   (3,5,7,7),(7,9,11,13),(3,5,7,3),(7,9,11,5),(3,5,3,7),(7,9,3,13),(3,5,3,3),(7,9,3,5),
   (3,5,7,5),(3,9,11,13),(3,5,7,14),(3,5,7,9),(3,9,7,13),(3,5,3,5),(3,5,11,9),(3,5,3,9),
   (3,5,5,7),(3,9,13,11),(3,9,13,7),(3,5,5,3),(3,5,9,15),(3,5,9,7),(3,5,9,11),(3,5,9,3),
   (3,5,5,5),(3,13,5,9),(3,5,13,9),(3,5,5,9),(3,5,9,13),(3,5,9,5),(3,5,9,9),(3,5,9,14)]

private def requested (a b c d e f : Bool) : Nat :=
  32*a.toNat + 16*b.toNat + 8*c.toNat + 4*d.toNat + 2*e.toNat + f.toNat

private def chosenColumns (a b c d e f : Bool) : Port → Input :=
  let r := columns[requested a b c d e f]!
  ![decode 0,decode r.1,decode r.2.1,decode r.2.2.1,decode r.2.2.2]

private theorem column_check : ∀ a b c d e f : Bool,
    let col := chosenColumns a b c d e f
    fastContrast (col 0) (col 1) = 2 ∧ fastContrast (col 0) (col 2) = 2 ∧
    fastContrast (col 0) (col 3) = 2 ∧ fastContrast (col 0) (col 4) = 2 ∧
    fastContrast (col 1) (col 2) = intSpin a 2 ∧ fastContrast (col 1) (col 3) = intSpin b 2 ∧
    fastContrast (col 1) (col 4) = intSpin c 2 ∧ fastContrast (col 2) (col 3) = intSpin d 2 ∧
    fastContrast (col 2) (col 4) = intSpin e 2 ∧ fastContrast (col 3) (col 4) = intSpin f 2 := by
  decide +kernel

private theorem signs_of_checks {col : Port → Input} {s : Port → Port → Bool}
    (root : ∀ j, j ≠ 0 → s 0 j = true)
    (a : contrast (col 0) (col 1) = 2) (b : contrast (col 0) (col 2) = 2)
    (c : contrast (col 0) (col 3) = 2) (d : contrast (col 0) (col 4) = 2)
    (e : contrast (col 1) (col 2) = intSpin (s 1 2) 2) (f : contrast (col 1) (col 3) = intSpin (s 1 3) 2)
    (g : contrast (col 1) (col 4) = intSpin (s 1 4) 2) (h : contrast (col 2) (col 3) = intSpin (s 2 3) 2)
    (k : contrast (col 2) (col 4) = intSpin (s 2 4) 2) (l : contrast (col 3) (col 4) = intSpin (s 3 4) 2)
    (i j : Port) (ordered : i < j) : contrast (col i) (col j) = intSpin (s i j) 2 := by
  have a' : contrast (col 0) (col 1) = intSpin (s 0 1) 2 := by rw [root 1 (by decide)]; exact a
  have b' : contrast (col 0) (col 2) = intSpin (s 0 2) 2 := by rw [root 2 (by decide)]; exact b
  have c' : contrast (col 0) (col 3) = intSpin (s 0 3) 2 := by rw [root 3 (by decide)]; exact c
  have d' : contrast (col 0) (col 4) = intSpin (s 0 4) 2 := by rw [root 4 (by decide)]; exact d
  fin_cases i <;> fin_cases j <;>
    first
    | exact a'
    | exact b'
    | exact c'
    | exact d'
    | exact e
    | exact f
    | exact g
    | exact h
    | exact k
    | exact l
    | exfalso; revert ordered; decide

theorem contrast_realizes_signs (sign : Port → Port → Bool) :
    ∃ col : Port → Input, ∀ i j, i < j → contrast (col i) (col j) = intSpin (sign i j) 2 := by
  let flipBit (i : Port) := if i = 0 then true else sign 0 i
  let reduced (i j : Port) := sign i j == (flipBit i == flipBit j)
  let col := chosenColumns (reduced 1 2) (reduced 1 3) (reduced 1 4)
    (reduced 2 3) (reduced 2 4) (reduced 3 4)
  have table := column_check (reduced 1 2) (reduced 1 3) (reduced 1 4)
    (reduced 2 3) (reduced 2 4) (reduced 3 4)
  have check : fastContrast (col 0) (col 1) = 2 ∧ fastContrast (col 0) (col 2) = 2 ∧
      fastContrast (col 0) (col 3) = 2 ∧ fastContrast (col 0) (col 4) = 2 ∧
      fastContrast (col 1) (col 2) = intSpin (reduced 1 2) 2 ∧
      fastContrast (col 1) (col 3) = intSpin (reduced 1 3) 2 ∧
      fastContrast (col 1) (col 4) = intSpin (reduced 1 4) 2 ∧
      fastContrast (col 2) (col 3) = intSpin (reduced 2 3) 2 ∧
      fastContrast (col 2) (col 4) = intSpin (reduced 2 4) 2 ∧
      fastContrast (col 3) (col 4) = intSpin (reduced 3 4) 2 := table
  have root (j : Port) (h : j ≠ 0) : reduced 0 j = true := by
    simp [reduced,flipBit,h]
  simp only [← contrast_eq] at check
  rcases check with ⟨a,b,c,d,e,f,g,h,k,l⟩
  refine ⟨fun i => flip (flipBit i) (col i),?_⟩
  intro i j ordered
  have hit := signs_of_checks (col := col) (s := reduced) root a b c d e f g h k l i j ordered
  rw [contrast_flip,hit]
  have cancel (x y : Bool) : intSpin x (intSpin (y == x) 2) = intSpin y 2 := by cases x <;> cases y <;> rfl
  exact cancel ..

def recode (a : Fin 4 → Nat → Bool) (i : Fin 2) (v : Nat) : Bool :=
  contract (fun j => a j v) i

theorem score_contraction (xs : List Coupling) (a : Fin 4 → Nat → Bool) :
    (∑ i, evalInteger xs (recode a i)) - (∑ j, evalInteger xs (a j)) ≤ 2*(Budget.edgeMass xs : Int) := by
  have scaled {n : Nat} (x y : Fin n → Bool) (w : Int) :
      (∑ i, intSpin (x i == y i) w) = unitScore x y * w := by
    rw [unitScore,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases x i == y i <;> simp [intSpin]
  induction xs with
  | nil => simp [evalInteger,Budget.edgeMass]
  | cons r xs ih =>
    let unit := contrast (fun j => a j r.1.1) (fun j => a j r.1.2)
    have absH := contrast_bound (fun j => a j r.1.1) (fun j => a j r.1.2)
    have top : unit * r.2 ≤ 2*(r.2.natAbs : Int) := by
      calc
        unit * r.2 ≤ |unit * r.2| := le_abs_self _
        _ = |unit| * |r.2| := abs_mul _ _
        _ ≤ 2 * |r.2| := mul_le_mul_of_nonneg_right absH (abs_nonneg _)
        _ = _ := by rw [Int.natCast_natAbs]
    have cons (x : Nat → Bool) : evalInteger (r::xs) x =
        intSpin (x r.1.1 == x r.1.2) r.2 + evalInteger xs x := rfl
    simp only [cons,Finset.sum_add_distrib,scaled,Budget.edgeMass,List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
    dsimp only [unit,contrast] at top
    rw [sub_mul] at top
    change unitScore (fun i => recode a i r.1.1) (fun i => recode a i r.1.2) * r.2 -
      unitScore (fun j => a j r.1.1) (fun j => a j r.1.2) * r.2 ≤ _ at top
    omega

#print axioms contrast_bound
#print axioms contract_complement
#print axioms contrast_realizes_signs
#print axioms score_contraction

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
