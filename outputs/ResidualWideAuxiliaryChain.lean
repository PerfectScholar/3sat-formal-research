import ResidualWideAuxiliaryMinimum
import ResidualComplementaryTripleReadNative

/-! Three fresh variables suffice for an arbitrary six-literal boundary clause. -/
namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ComplementaryTriple (getLit getLit_poly encRow encLit)
open ComplementaryTriple.Boundary (wideClause wideRaw)

abbrev ChainNames := Nat × Nat × Nat

def auxSet (ns : ChainNames) : Finset Nat := {ns.1,ns.2.1,ns.2.2}

def chainSix (r : Clause Nat) (ns : ChainNames) : CNF Nat :=
  [[getLit r 0,getLit r 1,(ns.1,true)],[(ns.1,false),getLit r 2,(ns.2.1,true)],
   [(ns.2.1,false),getLit r 3,(ns.2.2,true)],[(ns.2.2,false),getLit r 4,getLit r 5]]

theorem chainSix_shape (r : Clause Nat) (ns : ChainNames) : (chainSix r ns).length = 4 ∧
    ∀ c ∈ chainSix r ns, c.length = 3 := by
  refine ⟨rfl,?_⟩
  intro c used
  simp only [chainSix,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> rfl

private def chainEval (p q r s t u x y z : Bool) : Bool :=
  (p || q || x) && (!x || r || y) && (!y || s || z) && (!z || t || u)

private theorem chain_forces (p q r s t u x y z : Bool) (yes : chainEval p q r s t u x y z = true) :
    (p || q || r || s || t || u) = true := by
  simp only [chainEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq] at yes
  simp only [Bool.or_eq_true]
  tauto

private theorem chain_fills (p q r s t u : Bool) :
    let x := !p && !q
    let y := x && !r
    let z := y && !s
    chainEval p q r s t u x y z = (p || q || r || s || t || u) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;> decide

private theorem read_eval (r : Clause Nat) (size : r.length = 6) (a : Nat → Bool) :
    Clause.eval a r = ((getLit r 0).eval a || (getLit r 1).eval a || (getLit r 2).eval a ||
      (getLit r 3).eval a || (getLit r 4).eval a || (getLit r 5).eval a) := by
  rcases r with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,_ | ⟨w,rest⟩⟩⟩⟩⟩⟩⟩ <;> simp at size
  simp [getLit,Clause.eval_cons,Bool.or_assoc]

private theorem read_member {r : Clause Nat} (size : r.length = 6) {i : Nat} (inside : i < 6) : getLit r i ∈ r := by
  have lt : i < r.length := by omega
  rw [getLit,List.getElem?_eq_getElem lt,Option.getD_some]
  exact List.getElem_mem lt

private theorem chain_eval_eq (r : Clause Nat) (ns : ChainNames) (a : Nat → Bool) :
    (chainSix r ns).eval a = chainEval ((getLit r 0).eval a) ((getLit r 1).eval a) ((getLit r 2).eval a)
      ((getLit r 3).eval a) ((getLit r 4).eval a) ((getLit r 5).eval a) (a ns.1) (a ns.2.1) (a ns.2.2) := by
  simp [chainSix,chainEval,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_assoc,Bool.and_assoc]

theorem chainSix_exact (r : Clause Nat) (size : r.length = 6) (ns : ChainNames)
    (distinct : ns.1 ≠ ns.2.1 ∧ ns.1 ≠ ns.2.2 ∧ ns.2.1 ≠ ns.2.2)
    (fresh : ∀ l ∈ r, l.1 ∉ auxSet ns) : Represents (chainSix r ns) (auxSet ns) r := by
  intro a
  have keeps (b : Nat → Bool) (outside : ∀ v ∉ auxSet ns, b v = a v) (j : Nat) (inside : j < 6) :
      (getLit r j).eval b = (getLit r j).eval a := by
    have used := fresh _ (read_member size inside)
    simp only [Literal.eval,outside _ used]
  constructor
  · rintro ⟨b,agrees,yes⟩
    rw [chain_eval_eq] at yes
    have sat := chain_forces _ _ _ _ _ _ _ _ _ yes
    rw [read_eval r size a]
    simpa only [keeps b agrees 0 (by decide),keeps b agrees 1 (by decide),keeps b agrees 2 (by decide),
      keeps b agrees 3 (by decide),keeps b agrees 4 (by decide),keeps b agrees 5 (by decide)] using sat
  · intro yes
    let x := !(getLit r 0).eval a && !(getLit r 1).eval a
    let y := x && !(getLit r 2).eval a
    let z := y && !(getLit r 3).eval a
    let b (v : Nat) := if v = ns.1 then x else if v = ns.2.1 then y else if v = ns.2.2 then z else a v
    have agrees (v : Nat) (free : v ∉ auxSet ns) : b v = a v := by
      have aside : v ≠ ns.1 ∧ v ≠ ns.2.1 ∧ v ≠ ns.2.2 := by simpa [auxSet] using free
      simp [b,aside.1,aside.2.1,aside.2.2]
    refine ⟨b,agrees,?_⟩
    rw [chain_eval_eq,keeps b agrees 0 (by decide),keeps b agrees 1 (by decide),keeps b agrees 2 (by decide),
      keeps b agrees 3 (by decide),keeps b agrees 4 (by decide),keeps b agrees 5 (by decide)]
    have bx : b ns.1 = x := by simp [b]
    have by' : b ns.2.1 = y := by simp [b,Ne.symm distinct.1]
    have bz : b ns.2.2 = z := by simp [b,Ne.symm distinct.2.1,Ne.symm distinct.2.2]
    rw [bx,by',bz]
    have filled := chain_fills ((getLit r 0).eval a) ((getLit r 1).eval a) ((getLit r 2).eval a)
      ((getLit r 3).eval a) ((getLit r 4).eval a) ((getLit r 5).eval a)
    rw [← read_eval r size a] at filled
    exact filled.trans yes

theorem chainSix_poly : ComputableInPolyTime (fun p : Clause Nat × ChainNames => chainSix p.1 p.2)
    (encPair encRow (encPair encNat (encPair encNat encNat))) encCNF := by
  let encNames := encPair encNat (encPair encNat encNat)
  let names := snd encRow encNames
  let row := fst encRow encNames
  have lit (i : Nat) := (getLit_poly i).comp row
  have left (s : Bool) := names.fst'.prod (const (encOut := encBool) s)
  have mid (s : Bool) := names.snd'.fst'.prod (const (encOut := encBool) s)
  have last (s : Bool) := names.snd'.snd'.prod (const (encOut := encBool) s)
  have row₁ := cons' (lit 0) (cons' (lit 1) (cons' (left true) (const [])))
  have row₂ := cons' (left false) (cons' (lit 2) (cons' (mid true) (const [])))
  have row₃ := cons' (mid false) (cons' (lit 3) (cons' (last true) (const [])))
  have row₄ := cons' (last false) (cons' (lit 4) (cons' (lit 5) (const [])))
  have result := cons' row₁ (cons' row₂ (cons' row₃ (cons' row₄ (const []))))
  exact result.of_enc_eq (fun _ => rfl)

theorem wide_three_suffice : ∃ f : CNF Nat, ∃ aux : Finset Nat, aux.card = 3 ∧
    f.length = 4 ∧ (∀ r ∈ f, r.length = 3) ∧ Represents f aux wideClause := by
  let ns : ChainNames := (0,1,2)
  obtain ⟨len,width⟩ := chainSix_shape wideClause ns
  exact ⟨chainSix wideClause ns,auxSet ns,by decide,len,width,chainSix_exact wideClause (by decide) ns (by decide) (by decide)⟩

def fiveClause : Clause Nat := [(3,true),(4,true),(5,true),(6,true),(7,true)]

def fiveRaw : CNF Nat := [[(0,true),(3,true),(4,true)],[(1,true),(5,true),(6,true)],[(0,false),(1,false),(7,true)]]

theorem five_two_suffice : Represents fiveRaw ({0,1} : Finset Nat) fiveClause := by
  intro a
  have project := PairProjection.TwoCover.projectFive_exact (fiveRaw,(0,1)) (by decide) (by decide) a
  have every : ∀ r ∈ PairProjection.TwoCover.projectFive (fiveRaw,(0,1)),
      ComplementaryTriple.sameRow r fiveClause = true := by decide
  have existsRow : ∃ r ∈ PairProjection.TwoCover.projectFive (fiveRaw,(0,1)),
      ComplementaryTriple.sameRow r fiveClause = true := by decide
  have eq : (PairProjection.TwoCover.projectFive (fiveRaw,(0,1))).eval a = true ↔ Clause.eval a fiveClause = true := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro model
      obtain ⟨r,used,matchRow⟩ := existsRow
      exact (ComplementaryTriple.sameRow_eval matchRow a).symm.trans (model r used)
    · intro yes r used
      exact (ComplementaryTriple.sameRow_eval (every r used) a).trans yes
  constructor
  · rintro ⟨b,agree,sat⟩
    exact eq.mp (project.mpr ⟨b,fun v lo hi => agree v (by simp [lo,hi]),sat⟩)
  · intro ok
    obtain ⟨b,agrees,sat⟩ := project.mp (eq.mpr ok)
    exact ⟨b,fun v out => agrees v (fun h => out (by simp [h])) (fun h => out (by simp [h])),sat⟩

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.chainSix_exact
#print axioms CanonicalResidual.WideAuxiliary.chainSix_poly
#print axioms CanonicalResidual.WideAuxiliary.wide_three_suffice
#print axioms CanonicalResidual.WideAuxiliary.five_two_suffice
