import ResidualAuxiliarySharingMinimal
import ResidualWideAuxiliaryChain

/-! Two overlapping six-literal boundaries can share a prefix variable and its clause. -/
namespace CanonicalResidual.WideAuxiliary.SharedPrefix

open Cslib.Logic.PL
open ComplementaryTriple (getLit)

def left : Clause Nat := [(0,true),(1,true),(2,true),(3,true),(4,true),(5,true)]
def right : Clause Nat := [(0,true),(1,true),(6,true),(7,true),(8,true),(9,true)]

def leftRows : CNF Nat := chainSix left (10,11,12)
def rightRows : CNF Nat := chainSix right (10,13,14)

def encoded : CNF Nat := leftRows ++ rightRows.drop 1
def auxiliary : Finset Nat := {10,11,12,13,14}

theorem shared_prefix_shape : auxiliary.card = 5 ∧ encoded.length = 7 ∧
    (∀ r ∈ encoded, r.length = 3) := by decide

private theorem duplicate_head (a : Nat → Bool) (head : Clause Nat) (l r : CNF Nat) :
    CNF.eval a ((head :: l) ++ r) = true ↔
      CNF.eval a (head :: l) = true ∧ CNF.eval a (head :: r) = true := by
  rw [CNF.eval_append]
  simp only [CNF.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨on,leftOn⟩,rightOn⟩
    exact ⟨⟨on,leftOn⟩,on,rightOn⟩
  · rintro ⟨leftOn,_,rightOn⟩
    exact ⟨leftOn,rightOn⟩

private theorem encoded_eval (a : Nat → Bool) :
    encoded.eval a = true ↔ leftRows.eval a = true ∧ rightRows.eval a = true :=
  duplicate_head a [(0,true),(1,true),(10,true)] (leftRows.drop 1) (rightRows.drop 1)

private theorem chain_of_or (p q r s t u : Bool)
    (yes : (p || q || r || s || t || u) = true) :
    let x := !(p || q)
    let y := x && !r
    let z := y && !s
    ((p || q || x) && (!x || r || y) && (!y || s || z) && (!z || t || u)) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;> simp_all

theorem shared_prefix_exact : RepresentsPair encoded auxiliary left right := by
  intro a
  constructor
  · rintro ⟨b,agrees,model⟩
    have on := (encoded_eval b).mp model
    have correctLeft := chainSix_exact left (by decide) (10,11,12) (by decide) (by decide)
    have correctRight := chainSix_exact right (by decide) (10,13,14) (by decide) (by decide)
    have leftOn := (correctLeft b).mp ⟨b,fun _ _ => rfl,on.1⟩
    have rightOn := (correctRight b).mp ⟨b,fun _ _ => rfl,on.2⟩
    have keeps (v : Nat) (small : v < 10) : b v = a v := by
      apply agrees
      simp [auxiliary]
      omega
    have leftSame : Clause.eval b left = Clause.eval a left := by
      simp [left,Clause.eval_cons,Literal.eval,keeps _ (by decide : 0 < 10),keeps 1 (by decide),
        keeps 2 (by decide),keeps 3 (by decide),keeps 4 (by decide),keeps 5 (by decide)]
    have rightSame : Clause.eval b right = Clause.eval a right := by
      simp [right,Clause.eval_cons,Literal.eval,keeps _ (by decide : 0 < 10),keeps 1 (by decide),
        keeps 6 (by decide),keeps 7 (by decide),keeps 8 (by decide),keeps 9 (by decide)]
    exact ⟨leftSame.symm.trans leftOn,rightSame.symm.trans rightOn⟩
  · rintro ⟨leftOn,rightOn⟩
    let x := !(a 0 || a 1)
    let y := x && !(a 2)
    let z := y && !(a 3)
    let w := x && !(a 6)
    let h := w && !(a 7)
    let b (v : Nat) := if v = 10 then x else if v = 11 then y else if v = 12 then z
      else if v = 13 then w else if v = 14 then h else a v
    refine ⟨b,fun v outside => ?_,(encoded_eval b).mpr ⟨?_,?_⟩⟩
    · have no : v ≠ 10 ∧ v ≠ 11 ∧ v ≠ 12 ∧ v ≠ 13 ∧ v ≠ 14 := by simpa [auxiliary] using outside
      simp [b,no.1,no.2.1,no.2.2.1,no.2.2.2.1,no.2.2.2.2]
    · have on := chain_of_or (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
        (by simpa [left,Clause.eval_cons,Literal.eval,Bool.or_assoc] using leftOn)
      simpa [leftRows,chainSix,left,getLit,CNF.eval_cons,Clause.eval_cons,Literal.eval,b,
        x,y,z,Bool.or_assoc,Bool.and_assoc] using on
    · have on := chain_of_or (a 0) (a 1) (a 6) (a 7) (a 8) (a 9)
        (by simpa [right,Clause.eval_cons,Literal.eval,Bool.or_assoc] using rightOn)
      simpa [rightRows,chainSix,right,getLit,CNF.eval_cons,Clause.eval_cons,Literal.eval,b,
        x,w,h,Bool.or_assoc,Bool.and_assoc] using on

end CanonicalResidual.WideAuxiliary.SharedPrefix

#print axioms CanonicalResidual.WideAuxiliary.SharedPrefix.shared_prefix_exact
