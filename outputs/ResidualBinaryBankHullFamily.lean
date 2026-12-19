import ResidualBinaryBankHullPair

/-! A ternary family escaping every fixed summary-clause budget. -/
namespace CanonicalResidual.BinaryBankHull.Family

open Cslib.Logic.PL
open PairProjection (phase localRows touches)
open GuardedCoreProjection (Projects)

def packet (i : Nat) : CNF Nat :=
  [[(0,false),(1,false),(i+2,true)],[(0,false),(1,true),(i+2,true)],
   [(0,true),(1,false),(i+2,true)],[(0,true),(1,true),(i+2,true)]]

def source (n : Nat) : CNF Nat := (List.range n).flatMap packet

def units (n : Nat) : CNF Nat := (List.range n).map fun i => [(i+2,true)]

def query (n : Nat) : PairProjection.Input := (source n,(0,1))

theorem source_width (n : Nat) : ∀ r ∈ source n,r.length ≤ 3 := by
  intro r used
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp used
  simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl <;> exact le_rfl

private theorem packet_phase (i : Nat) (x y : Bool) : phase (packet i,(0,1)) x y = [[(i+2,true)]] := by
  have right : i+2 ≠ 1 := by omega
  cases x <;> cases y <;>
    simp [phase,localRows,touches,CNF.restrict,packet,right]

private theorem phase_append (f g : CNF Nat) (x y : Bool) :
    phase (f++g,(0,1)) x y = phase (f,(0,1)) x y ++ phase (g,(0,1)) x y := by
  simp [phase,localRows,CNF.restrict,List.filter_append,List.map_append]

theorem source_phase (n : Nat) (x y : Bool) : phase (query n) x y = units n := by
  change phase ((List.range n).flatMap packet,(0,1)) x y = (List.range n).map fun i => [(i+2,true)]
  generalize List.range n = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [phase_append,packet_phase,ih]

theorem bank_models (n : Nat) (a : Nat → Bool) :
    Models (JointPivot.pool (query n)) a ↔ (units n).eval a = true := by
  simp [Models,JointPivot.pool,source_phase]

theorem units_eval (n : Nat) (a : Nat → Bool) :
    (units n).eval a = true ↔ ∀ i < n,a (i+2) = true := by
  simp [units,CNF.eval_eq_true_iff,List.mem_range,Clause.eval_cons,
    Clause.eval_nil,Literal.eval]

theorem family_accepted (n : Nat) : exactCheck (JointPivot.pool (query n)) = true := by
  apply (exactCheck_iff_majority (by rfl) (fun _ h => localBank_width (source_width n) h)).mpr
  intro a b c ha hb hc
  have width : ∀ r ∈ units n,r.length ≤ 2 := by
    intro r used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    simp
  exact (bank_models n _).mpr (BinaryCoreSummary.widthTwo_majority _ width _ _ _
    ((bank_models n _).mp ha) ((bank_models n _).mp hb) ((bank_models n _).mp hc))

theorem visible_name {n i : Nat} (hi : i < n) :
    i+2 ∈ names (JointPivot.pool (query n)) := by
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  refine ⟨[(i+2,true)],List.mem_flatten.mpr ⟨units n,?_,?_⟩,true,by simp⟩
  · simp [JointPivot.pool,source_phase]
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem necessary_clause_count {n : Nat} {g : CNF Nat}
    (rep : ∀ a : Nat → Bool, Projects g (names (JointPivot.pool (query n))) a ↔
      Models (JointPivot.pool (query n)) a) : n ≤ g.length := by
  classical
  obtain ⟨b,model,_⟩ := (rep (fun _ => true)).mpr ((bank_models n _).mpr ((units_eval n _).mpr (by simp)))
  let off (i : Fin n) := Function.update b (i.val+2) false
  have fails (i : Fin n) : (g.eval (off i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bad := (units_eval n _).mp ((bank_models n _).mp ((rep (off i)).mp ⟨off i,yes,fun _ _ => rfl⟩))
      i.val i.isLt
    simp [off] at bad
  have backed (i : Fin n) : ∃ r ∈ g,r.eval (off i) = false := by
    have no : ¬ ∀ r ∈ g,r.eval (off i) = true := fun h =>
      Bool.false_ne_true ((fails i).symm.trans ((CNF.eval_eq_true_iff ..).mpr h))
    obtain ⟨r,hr⟩ := not_forall.mp no
    obtain ⟨used,bad⟩ := not_imp.mp hr
    exact ⟨r,used,Bool.eq_false_iff.mpr bad⟩
  choose picked used bad using backed
  let key (i : Fin n) : ↥g.toFinset := ⟨picked i,List.mem_toFinset.mpr (used i)⟩
  have distinct : Function.Injective key := by
    intro i j same
    apply Fin.ext
    by_contra ne
    have clauses : picked i = picked j := congrArg Subtype.val same
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ (used i))
    have atI : l.1 = i.val+2 := by
      by_contra away
      have oldValue := (Clause.eval_eq_false_iff ..).mp (bad i) l hl
      change Function.update b (i.val+2) false l.1 = !l.2 at oldValue
      rw [Function.update_of_ne away,on] at oldValue
      exact (show l.2 ≠ !l.2 by cases l.2 <;> decide) oldValue
    have awayJ : l.1 ≠ j.val+2 := by rw [atI]; omega
    have literalModel : (off j) l.1 = l.2 := by simpa [off,Function.update_of_ne awayJ] using on
    have hits : (picked j).eval (off j) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,clauses ▸ hl,literalModel⟩
    exact Bool.false_ne_true ((bad j).symm.trans hits)
  have count := Fintype.card_le_of_injective key distinct
  rw [Fintype.card_fin,Fintype.card_coe] at count
  exact count.trans (List.toFinset_card_le _)

theorem exceeds_any_fixed_budget (k : Nat) :
    exactCheck (JointPivot.pool (query (k+1))) = true ∧
      ¬ ∃ g : CNF Nat,g.length ≤ k ∧ ∀ a : Nat → Bool,
        Projects g (names (JointPivot.pool (query (k+1)))) a ↔
          Models (JointPivot.pool (query (k+1))) a := by
  exact ⟨family_accepted _,fun ⟨g,few,rep⟩ => (Nat.not_succ_le_self k) ((necessary_clause_count rep).trans few)⟩

end CanonicalResidual.BinaryBankHull.Family
