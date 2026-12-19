import ResidualGuardedLayerCut
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.GuardedLayerCut

open Cslib.Logic.PL

def pairRow (i : Nat) : Clause Nat := [(2*i,true),(2*i+1,true)]

def pairs (n : Nat) : Plan := (List.range n).map pairRow

theorem pairs_cut (n : Nat) (a : Assignment) :
    Cut (pairs n) a ↔ ∃ i < n, a (2*i) = true ∧ a (2*i+1) = true := by
  constructor
  · rintro ⟨r,used,pass⟩
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp used
    exact ⟨i,List.mem_range.mp inside,by simpa [Literal.eval] using pass _ List.mem_cons_self,
      by simpa [Literal.eval] using pass _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨i,inside,left,right⟩
    refine ⟨pairRow i,List.mem_map_of_mem (List.mem_range.mpr inside),?_⟩
    intro l used
    simp only [pairRow,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · simpa [Literal.eval] using left
    · simpa [Literal.eval] using right

theorem paired_frame_size (n : Nat) : (frame (pairs n)).length = 2*n+2 := by
  have len (xs : List (Clause Nat × Nat)) (two : ∀ p ∈ xs, p.1.length = 2) :
      (xs.flatMap (fun q => q.1.map (arm q.2))).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,two q List.mem_cons_self,
        ih (fun p hp => two p (List.mem_cons_of_mem _ hp)),List.length_cons]
      omega
  have two : ∀ q ∈ (pairs n).zipIdx, q.1.length = 2 := by
    intro q used
    obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx used : q.1 ∈ pairs n)
    rw [← eq]
    rfl
  have count := len (pairs n).zipIdx two
  simp only [List.length_zipIdx,pairs,List.length_map,List.length_range] at count
  change (arms (pairs n)).length = 2*n at count
  rw [frame,List.length_append,count]
  simp only [List.length_cons,List.length_nil]
  omega

def test {n : Nat} (word : Fin n → Bool) (v : Nat) : Bool :=
  if h : v/2 < n then if v%2 = 0 then word ⟨v/2,h⟩ else !word ⟨v/2,h⟩ else false

private theorem test_even {n : Nat} (word : Fin n → Bool) (i : Fin n) : test word (2*i.val) = word i := by
  have half : (2*i.val)/2 = i.val := by omega
  have even : (2*i.val)%2 = 0 := by omega
  simp [test,half,even,i.isLt]

private theorem test_odd {n : Nat} (word : Fin n → Bool) (i : Fin n) : test word (2*i.val+1) = !word i := by
  have half : (2*i.val+1)/2 = i.val := by omega
  simp [test,half,i.isLt]

theorem rejected_test {n : Nat} (word : Fin n → Bool) : ¬ Cut (pairs n) (test word) := by
  rintro ⟨r,used,pass⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  let k : Fin n := ⟨i,List.mem_range.mp hi⟩
  have a : word k = true := by
    simpa [Literal.eval,test_even word k] using pass (2*k.val,true) List.mem_cons_self
  have b : (!word k) = true := by
    simpa [Literal.eval,test_odd word k] using pass (2*k.val+1,true) (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [a] at b

def join (a b : Assignment) : Assignment := fun v => a v || b v

theorem join_opens {n : Nat} {a b : Fin n → Bool} (different : a ≠ b) : Cut (pairs n) (join (test a) (test b)) := by
  classical
  have differ : ∃ i, a i ≠ b i := by
    by_contra! same
    exact different (funext same)
  obtain ⟨i,apart⟩ := differ
  apply (pairs_cut ..).mpr
  refine ⟨i.val,i.isLt,?_⟩
  simp only [join,test_even,test_odd]
  cases ai : a i <;> cases bi : b i <;> simp_all

private theorem row_join_false (r : Clause Nat) {a b : Assignment} (first : r.eval a = false) (second : r.eval b = false) :
    r.eval (join a b) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨⟨v,sign⟩,present,lit⟩ := (Clause.eval_eq_true_iff ..).mp hit
  have offA : Literal.eval a (v,sign) = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (first.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨_,present,by simpa [Literal.eval] using h⟩))
  have offB : Literal.eval b (v,sign) = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (second.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨_,present,by simpa [Literal.eval] using h⟩))
  cases sign <;> cases va : a v <;> cases vb : b v <;> simp [Literal.eval,join,va,vb] at offA offB lit

theorem cnf_lower (n : Nat) (g : CNF Nat) (exact' : ∀ a, g.eval a = true ↔ Cut (pairs n) a) :
    2^n ≤ g.length := by
  classical
  let Word := Fin n → Bool
  have rejects (word : Word) : ∃ i : Fin g.length, g[i.val].eval (test word) = false := by
    by_contra! has
    apply rejected_test word
    apply (exact' (test word)).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp used
    obtain ⟨bounded,stored⟩ := List.getElem?_eq_some_iff.mp found
    have live : g[i].eval (test word) ≠ false := has ⟨i,bounded⟩
    have active : g[i].eval (test word) = true := by cases value : g[i].eval (test word) <;> simp_all
    exact stored ▸ active
  let choose (word : Word) := (rejects word).choose
  have off (a : Word) : g[(choose a).val].eval (test a) = false := (rejects a).choose_spec
  have distinct : Function.Injective choose := by
    intro a b same
    by_contra different
    have sat := (exact' (join (test a) (test b))).mpr (join_opens different)
    have sameRow := congrArg (fun i : Fin g.length => g[i.val]'i.isLt) same
    have fails := row_join_false (a := test a) (b := test b) g[(choose a).val] (off a) (sameRow.symm ▸ off b)
    exact Bool.false_ne_true (fails.symm.trans ((CNF.eval_eq_true_iff ..).mp sat _ (List.getElem_mem _)))
  have bound := Fintype.card_le_of_injective choose distinct
  simpa [Word,Fintype.card_fun] using bound

def flatCNF : Nat → CNF Nat
  | 0 => [[]]
  | n+1 => (flatCNF n).map ((2*n,true) :: ·) ++ (flatCNF n).map ((2*n+1,true) :: ·)

theorem flat_size (n : Nat) : (flatCNF n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [flatCNF,List.length_append,List.length_map,ih,pow_succ]; omega

private theorem prepend_eval (g : CNF Nat) (l : Literal Nat) (a : Assignment) :
    CNF.eval a (g.map (l :: ·)) = (l.eval a || g.eval a) := by
  induction g with
  | nil => cases h : l.eval a <;> rfl
  | cons r rest ih =>
    simp only [List.map_cons,CNF.eval_cons,Clause.eval_cons,ih]
    cases h : l.eval a <;> rfl

theorem flat_exact (n : Nat) (a : Assignment) : (flatCNF n).eval a = true ↔ Cut (pairs n) a := by
  rw [pairs_cut]
  induction n with
  | zero => simp [flatCNF,CNF.eval_cons,Clause.eval]
  | succ n ih =>
    have step : (∃ i < n+1,a (2*i) = true ∧ a (2*i+1) = true) ↔
        (∃ i < n,a (2*i) = true ∧ a (2*i+1) = true) ∨ (a (2*n) = true ∧ a (2*n+1) = true) := by
      constructor
      · rintro ⟨i,inside,hit⟩
        by_cases eq : i=n
        · subst i; exact .inr hit
        · exact .inl ⟨i,by omega,hit⟩
      · rintro (⟨i,bounded,hit⟩ | last)
        · exact ⟨i,by omega,hit⟩
        · exact ⟨n,by omega,last⟩
    rw [step,← ih]
    simp only [flatCNF,CNF.eval_append,prepend_eval,Literal.eval]
    cases a (2*n) <;> cases a (2*n+1) <;> cases (flatCNF n).eval a <;> decide

theorem sharp_size (n : Nat) : IsLeast {k : Nat | ∃ g : CNF Nat, g.length = k ∧
    ∀ a, g.eval a = true ↔ Cut (pairs n) a} (2^n) := by
  refine ⟨⟨flatCNF n,flat_size n,flat_exact n⟩,?_⟩
  rintro k ⟨g,rows,exact'⟩
  rw [← rows]
  exact cnf_lower n g exact'

end CanonicalResidual.GuardedLayerCut
