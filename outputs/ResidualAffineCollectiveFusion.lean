import ResidualAffineDenialFusion

/-! The denial of a candidate can turn an unbounded family of clauses into one affine system. -/
namespace CanonicalResidual.PhaseJoin.AffineCollectiveFusion

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseVolume (deny deny_exact opposite literal_false pin_holds)
open AffineClauseLearning (pin pin_exact)
open AffineDenialFusion (Query containsDenial containsDenial_exact pool)

abbrev Test := Query × Clause Nat

def active (p : Equations × Clause Nat) : Clause Nat :=
  p.2.filter fun l => !AffineWidthTwo.implies (p.1,pin (opposite l))

theorem active_exact {F : Equations} {c : Clause Nat} {a : Assignment} (ha : F.Holds a) :
    (active (F,c)).eval a = c.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,hit⟩
    exact ⟨l,(List.mem_filter.mp hl).1,hit⟩
  · rintro ⟨l,hl,hit⟩
    refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,hit⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro yes
    have implied := (AffineWidthTwo.implies_exact _ _).mp yes a ha
    have no := (literal_false l a).mpr ((pin_holds _ _).mp implied)
    exact Bool.noConfusion (no.symm.trans ((Literal.eval_eq_true_iff ..).mpr hit))

def asEquation (c : Clause Nat) : Eqn := ⟨c.map Prod.fst,(c.headD (0,true)).2⟩

theorem asEquation_exact {c : Clause Nat} {a : Assignment} (short : c.length ≤ 1) :
    (asEquation c).Holds a ↔ c.eval a = true := by
  rcases c with _ | ⟨l,_ | ⟨x,xs⟩⟩
  · simp [asEquation,AffineEquation.Holds,Bool.zero_eq_false]
  · change (pin l).Holds a ↔ _
    simpa [Clause.eval_cons] using pin_exact l a
  · simp at short

def small (q : Query) : Bool := q.2.all fun c => decide ((active (q.1,c)).length ≤ 1)

def units (q : Query) : Equations := q.2.map fun c => asEquation (active (q.1,c))

theorem units_exact {q : Query} {a : Assignment} (s : small q = true) (ha : q.1.Holds a) :
    (units q).Holds a ↔ q.2.eval a = true := by
  simp only [small,List.all_eq_true,decide_eq_true_eq] at s
  simp only [units,AffineSystem.Holds,List.forall_mem_map,CNF.eval_eq_true_iff]
  exact forall_congr' fun c => forall_congr' fun hc => by rw [asEquation_exact (s c hc),active_exact ha]

def restricted (p : Test) : Query := (deny p.2 ++ p.1.1,p.1.2)

def containment (p : Test) : Bool := p.1.2.all fun c => containsDenial (p.1.1,(c,p.2))

def fuses (p : Test) : Bool :=
  let q := restricted p
  (containment p && small q) && !XORSAT.solve (units q ++ q.1)

theorem fusion_iff {p : Test} :
    (containment p = true ∧ ¬ AffineClauseVolume.Satisfiable (restricted p)) ↔
      ∀ a : Assignment, p.1.1.Holds a → p.2.eval a = p.1.2.eval a := by
  have base {a : Assignment} : (restricted p).1.Holds a ↔ p.2.eval a = false ∧ p.1.1.Holds a := by
    simp only [restricted,AffineSystem.Holds,List.forall_mem_append,← deny_exact]
  simp only [AffineClauseVolume.Satisfiable,containment,List.all_eq_true,containsDenial_exact]
  constructor
  · rintro ⟨contain,unsat⟩ a ha
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ht
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      by_contra fails
      exact Bool.noConfusion ((contain c hc a ha (Bool.eq_false_iff.mpr fails)).symm.trans ht)
    · intro h
      by_contra fails
      exact unsat ⟨a,base.mpr ⟨Bool.eq_false_iff.mpr fails,ha⟩,h⟩
  · intro same
    constructor
    · intro c hc a ha noC
      have notAll : p.1.2.eval a = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        exact Bool.noConfusion (noC.symm.trans ((CNF.eval_eq_true_iff ..).mp yes c hc))
      exact (same a ha).trans notAll
    · rintro ⟨a,ha,yes⟩
      obtain ⟨ht,hf⟩ := base.mp ha
      exact Bool.noConfusion (ht.symm.trans ((same a hf).trans yes))

theorem fuses_exact_on_small {p : Test} (s : small (restricted p) = true) :
    fuses p = true ↔ ∀ a : Assignment, p.1.1.Holds a → p.2.eval a = p.1.2.eval a := by
  have no : (!XORSAT.solve (units (restricted p) ++ (restricted p).1)) = true ↔
      ¬ AffineClauseVolume.Satisfiable (restricted p) := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    refine not_congr ((XORSAT.solve_eq_true_iff _).trans ?_)
    apply exists_congr
    intro a
    simp only [AffineSystem.Holds,List.forall_mem_append]
    exact ⟨fun h => ⟨h.2,(units_exact s h.2).mp h.1⟩,fun h => ⟨(units_exact s h.1).mpr h.2,h.1⟩⟩
  simpa only [fuses,Bool.and_eq_true,s,and_true,no] using (fusion_iff (p := p))

theorem fuses_sound {p : Test} (ok : fuses p = true) :
    ∀ a : Assignment, p.1.1.Holds a → p.2.eval a = p.1.2.eval a := by
  have smallHere : small (restricted p) = true := ((Bool.and_eq_true_iff.mp ok).1 |> Bool.and_eq_true_iff.mp).2
  exact (fuses_exact_on_small smallHere).mp ok

def findTarget (q : Query) : Option (Clause Nat) := (q.2 ++ pool q).find? fun t => fuses (q,t)

def clauseSAT (p : Equations × Clause Nat) : Bool := p.2.any fun l => XORSAT.solve (pin l :: p.1)

theorem clauseSAT_exact (p : Equations × Clause Nat) :
    clauseSAT p = true ↔ ∃ a : Assignment, p.1.Holds a ∧ p.2.eval a = true := by
  simp only [clauseSAT,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons,
    pin_exact,Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,hl,a,hit,model⟩ => ⟨a,model,l,hl,(Literal.eval_eq_true_iff ..).mp hit⟩,
    fun ⟨a,model,l,hl,hit⟩ => ⟨l,hl,a,(Literal.eval_eq_true_iff ..).mpr hit,model⟩⟩

def solve (q : Query) : Option Bool := (findTarget q).map fun t => clauseSAT (q.1,t)

theorem solve_exact {q : Query} {b : Bool} (result : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  unfold solve at result
  cases ht : findTarget q with
  | none => simp [ht] at result
  | some t =>
    have eq : clauseSAT (q.1,t) = b := by simpa [ht] using result
    have accepted := List.find?_some (p := fun t => fuses (q,t)) ht
    rw [← eq,clauseSAT_exact]
    apply exists_congr
    intro a
    exact and_congr_right fun h => by rw [fuses_sound accepted a h]

end CanonicalResidual.PhaseJoin.AffineCollectiveFusion

#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.fuses_exact_on_small
#print axioms CanonicalResidual.PhaseJoin.AffineCollectiveFusion.solve_exact
