import ResidualPhaseGuardCoverSymbolic
import ResidualJointPivotImplication

namespace CanonicalResidual.ProjectionWidth.GuardCover.Symbolic

open Cslib.Logic.PL Cslib.Complexity
open WideAuxiliary.JointBoundary.GuardTable (active rowGuard)
open AffineCertificate (assumptions assumptions_false)

private theorem assumptions_exact (c : Clause Nat) (a : Nat → Bool) :
    (assumptions c).eval a = true ↔ c.eval a = false := by
  refine ⟨fun pinned => Bool.eq_false_of_not_eq_true ?_,assumptions_false⟩
  intro hit
  obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp hit
  have row : [(l.1,!l.2)] ∈ assumptions c := List.mem_map_of_mem hl
  have good := (CNF.eval_eq_true_iff ..).mp pinned _ row
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,sign] at good

def codes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (codes n).flatMap fun bs => [false :: bs,true :: bs]

def side (p : Unate.Phases) (b : Bool) : CNF Nat := if b then p.2 else p.1

def repairFormula (cut : Cut) (p : Unate.Phases) (r todo : Clause Nat) (bits : List Bool) : CNF Nat :=
  (todo.zip bits).flatMap fun (l,b) => selected cut (removeLiteral r l) (side p b)

private theorem repair_cons (cut : Cut) (p : Unate.Phases) (r todo : Clause Nat)
    (l : Literal Nat) (b : Bool) (bs : List Bool) (a : Nat → Bool) :
    (repairFormula cut p r (l :: todo) (b :: bs)).eval a = true ↔
      (selected cut (removeLiteral r l) (side p b)).eval a = true ∧
      (repairFormula cut p r todo bs).eval a = true := by
  simp only [repairFormula,List.zip_cons_cons,List.flatMap_cons,CNF.eval_append,Bool.and_eq_true]

private theorem falseCode_mem (n : Nat) : List.replicate n false ∈ codes n := by
  induction n with
  | zero => simp [codes]
  | succ n ih => exact List.mem_flatMap.mpr ⟨_,ih,List.mem_cons_self⟩

private theorem repair_exists (cut : Cut) (p : Unate.Phases) (r todo : Clause Nat) (a : Nat → Bool)
    (n : Nat) (enough : todo.length ≤ n) :
    (∃ bs ∈ codes n, (repairFormula cut p r todo bs).eval a = true) ↔
      ∀ l ∈ todo, (selected cut (removeLiteral r l) p.1).eval a = true ∨
        (selected cut (removeLiteral r l) p.2).eval a = true := by
  induction todo generalizing n with
  | nil =>
    refine ⟨fun _ => by simp,fun _ => ⟨List.replicate n false,falseCode_mem _,rfl⟩⟩
  | cons l todo ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have tailBound : todo.length ≤ n := Nat.le_of_succ_le_succ enough
      rw [List.forall_mem_cons]
      constructor
      · rintro ⟨bs,hbs,good⟩
        obtain ⟨tail,ht,options⟩ := List.mem_flatMap.mp hbs
        rcases List.mem_cons.mp options with rfl | other
        · have result := (repair_cons ..).mp good
          exact ⟨Or.inl result.1,(ih n tailBound).mp ⟨tail,ht,result.2⟩⟩
        · obtain rfl := List.mem_singleton.mp other
          have result := (repair_cons ..).mp good
          exact ⟨Or.inr result.1,(ih n tailBound).mp ⟨tail,ht,result.2⟩⟩
      · rintro ⟨head,tail⟩
        obtain ⟨bs,hbs,good⟩ := (ih n tailBound).mpr tail
        rcases head with first | second
        · exact ⟨false :: bs,List.mem_flatMap.mpr ⟨bs,hbs,List.mem_cons_self⟩,
            (repair_cons ..).mpr ⟨first,good⟩⟩
        · exact ⟨true :: bs,List.mem_flatMap.mpr ⟨bs,hbs,List.mem_cons_of_mem _ (by simp)⟩,
            (repair_cons ..).mpr ⟨second,good⟩⟩

def repairOptions (cut : Cut) (p : Unate.Phases) (r : Clause Nat) : List (CNF Nat) :=
  (codes 4).map (repairFormula cut p r r)

def queries (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (guards : CNF Nat) : List (CNF Nat) :=
  (selected cut r p.1).flatMap fun u =>
    (selected cut r p.2).flatMap fun v =>
      (repairOptions cut p r).map fun repairs => assumptions u ++ assumptions v ++ repairs ++ guards

theorem query_eval_iff (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (guards : CNF Nat)
    (small : r.length ≤ 4) (a : Nat → Bool) :
    (∃ q ∈ queries cut p r guards, q.eval a = true) ↔
      r.toFinset ∈ minimal (faces cut p (phaseOf cut.toFinset a)) ∧ guards.eval a = true := by
  rw [demand_iff]
  constructor
  · rintro ⟨q,hq,model⟩
    obtain ⟨u,hu,rem⟩ := List.mem_flatMap.mp hq
    obtain ⟨v,hv,rem⟩ := List.mem_flatMap.mp rem
    obtain ⟨rep,hr,rfl⟩ := List.mem_map.mp rem
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hr
    simp only [CNF.eval_append,Bool.and_eq_true,assumptions_exact] at model
    obtain ⟨⟨⟨missU,missV⟩,repair⟩,shield⟩ := model
    exact ⟨⟨clause_false_iff.mpr ⟨u,hu,missU⟩,clause_false_iff.mpr ⟨v,hv,missV⟩,
      (repair_exists cut p r r a 4 small).mp ⟨bs,hbs,repair⟩⟩,shield⟩
  · rintro ⟨⟨left,right,repair⟩,shield⟩
    obtain ⟨u,hu,missU⟩ := clause_false_iff.mp left
    obtain ⟨v,hv,missV⟩ := clause_false_iff.mp right
    obtain ⟨bs,hbs,good⟩ := (repair_exists cut p r r a 4 small).mpr repair
    refine ⟨_,List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,
      List.mem_map_of_mem (List.mem_map_of_mem hbs)⟩⟩,?_⟩
    simp only [CNF.eval_append,Bool.and_eq_true,assumptions_exact]
    exact ⟨⟨⟨missU,missV⟩,good⟩,shield⟩

abbrev Binary (f : CNF Nat) := ∀ c ∈ f, c.length ≤ 2

theorem selected_binary (cut : Cut) (r : Clause Nat) {f : CNF Nat} (wide : Binary f) :
    Binary (selected cut r f) := by
  intro c hc
  obtain ⟨src,hsrc,rfl⟩ := List.mem_map.mp hc
  exact (List.length_filter_le _ _).trans (wide src (List.mem_filter.mp hsrc).1)

private theorem binary_append {f g : CNF Nat} (left : Binary f) (right : Binary g) : Binary (f ++ g) :=
  fun c hc => (List.mem_append.mp hc).elim (left c) (right c)

theorem queries_binary {cut : Cut} {p : Unate.Phases} {r : Clause Nat} {guards : CNF Nat}
    (first : Binary p.1) (second : Binary p.2) (wide : Binary guards) :
    ∀ q ∈ queries cut p r guards, Binary q := by
  have pins (c : Clause Nat) : Binary (assumptions c) := by
    intro row h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp
  intro q hq
  obtain ⟨u,_,rem⟩ := List.mem_flatMap.mp hq
  obtain ⟨v,_,rem⟩ := List.mem_flatMap.mp rem
  obtain ⟨rep,hr,rfl⟩ := List.mem_map.mp rem
  obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hr
  apply binary_append _ wide
  apply binary_append (binary_append (pins u) (pins v))
  intro c hc
  obtain ⟨⟨l,b⟩,_,inside⟩ := List.mem_flatMap.mp hc
  have w : Binary (side p b) := by cases b <;> assumption
  exact selected_binary _ _ w _ inside

private theorem flatMap_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (width : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,width x List.mem_cons_self,
      ih (fun y hy => width y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem queries_count (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (guards : CNF Nat) :
    (queries cut p r guards).length ≤ 16 * (p.1.length * p.2.length) := by
  have size (f : CNF Nat) : (selected cut r f).length ≤ f.length := by simp [selected,List.length_filter_le]
  have codeCount : (codes 4).length = 16 := by decide
  have count (rs : CNF Nat) (u : Clause Nat) :
      (rs.flatMap fun v => (repairOptions cut p r).map fun rep => assumptions u ++ assumptions v ++ rep ++ guards).length =
        rs.length * 16 :=
    flatMap_length _ _ _ (fun _ _ => by simp [repairOptions,codeCount])
  unfold queries
  rw [flatMap_length _ _ _ (fun u _ => count (selected cut r p.2) u)]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul (size p.1) (Nat.mul_le_mul_right 16 (size p.2))

def legalCheck (cut : Cut) (p : Unate.Phases) (r g : Clause Nat) : Bool :=
  JointPivot.implies (selected cut r p.1,[g]) && JointPivot.implies (selected cut r p.2,[g])

theorem legalCheck_exact {cut : Cut} {p : Unate.Phases} {r g : Clause Nat}
    (first : Binary p.1) (second : Binary p.2) (scope : ∀ l ∈ g, l.1 ∈ cut) :
    legalCheck cut p r g = true ↔ Legal (faces cut p) ⟨r.toFinset,rowGuard cut.toFinset g⟩ := by
  rw [legalCheck,Bool.and_eq_true,JointPivot.implies_spec _ _ (selected_binary cut r first),
    JointPivot.implies_spec _ _ (selected_binary cut r second),legal_iff_implications _ _ _ _ scope]
  simp

def hasMiss (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (guards : CNF Nat) : Bool :=
  (queries cut p r guards).any TwoSAT.solve

theorem hasMiss_exact {cut : Cut} {p : Unate.Phases} {r : Clause Nat} {guards : CNF Nat}
    (first : Binary p.1) (second : Binary p.2) (wide : Binary guards) (small : r.length ≤ 4) :
    hasMiss cut p r guards = true ↔
      ∃ a : Nat → Bool, r.toFinset ∈ minimal (faces cut p (phaseOf cut.toFinset a)) ∧ guards.eval a = true := by
  simp only [hasMiss,List.any_eq_true,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  constructor
  · rintro ⟨q,hq,_,a,ha⟩
    exact ⟨a,(query_eval_iff cut p r guards small a).mp ⟨q,hq,ha⟩⟩
  · rintro ⟨a,exactϕ⟩
    obtain ⟨q,hq,yes⟩ := (query_eval_iff cut p r guards small a).mpr exactϕ
    exact ⟨q,hq,queries_binary first second wide q hq,a,yes⟩

theorem hasMiss_phase {cut : Cut} {p : Unate.Phases} {r : Clause Nat} {guards : CNF Nat}
    (first : Binary p.1) (second : Binary p.2) (wide : Binary guards) (small : r.length ≤ 4)
    (scope : ∀ g ∈ guards, ∀ l ∈ g, l.1 ∈ cut) :
    hasMiss cut p r guards = true ↔
      ∃ b, r.toFinset ∈ minimal (faces cut p b) ∧
        ∀ g ∈ guards, ¬ active (rowGuard cut.toFinset g) b := by
  rw [hasMiss_exact first second wide small]
  constructor
  · rintro ⟨a,need,yes⟩
    refine ⟨phaseOf cut.toFinset a,need,fun g hg on => ?_⟩
    have no := (active_clause (scope g hg) a).mp on
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp yes g hg))
  · rintro ⟨b,need,cover⟩
    let a := paste b (fun _ => false)
    have h : phaseOf cut.toFinset a = b := phaseOf_paste ..
    refine ⟨a,h.symm ▸ need,(CNF.eval_eq_true_iff ..).mpr fun g hg => Bool.eq_true_of_not_eq_false ?_⟩
    exact fun bad => cover g hg (h ▸ (active_clause (scope g hg) a).mpr bad)

end CanonicalResidual.ProjectionWidth.GuardCover.Symbolic
