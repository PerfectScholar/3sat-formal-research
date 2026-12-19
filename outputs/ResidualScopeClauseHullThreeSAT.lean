import ResidualScopeClauseHull

/-! The first-moment obstruction can be witnessed by two short raw binary 3-CNFs. -/
namespace CanonicalResidual.PinSummary.ClauseHull

open Cslib.Logic.PL
open Partial (HasHit)

def condition {n : Nat} (key : Nat) (required : Clause (Fin n)) : CNF Nat :=
  required.map (fun l => [(key,false),(2*l.1.val,l.2)])

def opposite {n : Nat} (r : Clause (Fin n)) : Clause (Fin n) := r.map (fun l => (l.1,!l.2))

def encodeRow {n : Nat} (a : Row n) : Clause (Fin n) := (List.finRange n).map (fun i => (i,a i))

def counterBody {n : Nat} (r s : Clause (Fin n)) (a : Row n) : CNF Nat :=
  [[(2*n+1,true),(2*n+2,true),(2*n+3,true)],[(2*n,true),(2*n+3,false)]] ++
    condition (2*n+1) (opposite r) ++ condition (2*n+2) (opposite s) ++
    condition (2*n+3) (encodeRow a)

def counterFormula {n : Nat} (r s : Clause (Fin n)) (a : Row n) (allow : Bool) : CNF Nat :=
  [(2*n,allow)] :: counterBody r s a

theorem condition_exact {n : Nat} (key : Nat) (required : Clause (Fin n)) (u : Nat → Bool) :
    (condition key required).eval u = true ↔
      u key = true → ∀ l ∈ required, u (2*l.1.val) = l.2 := by
  rw [condition,CNF.eval_map_eq_true_iff]
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,Literal.eval_eq_true_iff]
  cases u key <;> simp

private theorem condition_bad {n : Nat} (key : Nat) (r : Clause (Fin n)) (u : Nat → Bool) :
    (condition key (opposite r)).eval u = true ↔
      u key = true → (fun i : Fin n => u (2*i.val)) ∈ bad r := by
  rw [condition_exact,bad_iff]
  constructor
  · intro h yes l used
    exact h yes (l.1,!l.2) (List.mem_map.mpr ⟨l,used,rfl⟩)
  · intro h yes l used
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp used
    exact h yes p seen

private theorem condition_row {n : Nat} (key : Nat) (a : Row n) (u : Nat → Bool) :
    (condition key (encodeRow a)).eval u = true ↔
      u key = true → (fun i : Fin n => u (2*i.val)) = a := by
  rw [condition_exact]
  constructor
  · intro h yes
    funext i
    exact h yes (i,a i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  · intro h yes l used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact congrFun (h yes) i

theorem counter_eval {n : Nat} (r s : Clause (Fin n)) (a : Row n) (allow : Bool) (u : Nat → Bool) :
    (counterFormula r s a allow).eval u = true ↔
      u (2*n) = allow ∧
      (u (2*n+1) = true ∨ u (2*n+2) = true ∨ u (2*n+3) = true) ∧
      (u (2*n+3) = true → allow = true) ∧
      (u (2*n+1) = true → (fun i : Fin n => u (2*i.val)) ∈ bad r) ∧
      (u (2*n+2) = true → (fun i : Fin n => u (2*i.val)) ∈ bad s) ∧
      (u (2*n+3) = true → (fun i : Fin n => u (2*i.val)) = a) := by
  simp only [counterFormula,counterBody,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    Bool.and_eq_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,
    Literal.eval_eq_true_iff,condition_bad,condition_row]
  by_cases guard : u (2*n) = allow
  · cases u (2*n+3) <;> simp [guard] <;> tauto
  · simp [guard]

theorem counter_visible {n : Nat} (r s : Clause (Fin n)) (a row : Row n) (allow : Bool) :
    row ∈ visible (counterFormula r s a allow) ↔
      row ∈ bad r ∨ row ∈ bad s ∨ (allow = true ∧ row = a) := by
  constructor
  · rintro ⟨u,holds,agrees⟩
    obtain ⟨_,someChoice,allowed,left,right,last⟩ := (counter_eval r s a allow u).mp holds
    have same : (fun i : Fin n => u (2*i.val)) = row := funext agrees
    rcases someChoice with yes | yes | yes
    · exact Or.inl (same ▸ left yes)
    · exact Or.inr (Or.inl (same ▸ right yes))
    · exact Or.inr (Or.inr ⟨allowed yes,same.symm.trans (last yes)⟩)
  · intro side
    have extend (p q w : Bool) (someChoice : p = true ∨ q = true ∨ w = true)
        (allowed : w = true → allow = true) (left : p = true → row ∈ bad r)
        (right : q = true → row ∈ bad s) (last : w = true → row = a) :
        row ∈ visible (counterFormula r s a allow) := by
      let u : Nat → Bool := fun j => if h : j/2 < n then row ⟨j/2,h⟩
        else if j = 2*n then allow else if j = 2*n+1 then p else if j = 2*n+2 then q else w
      have outside (d : Nat) : ¬ (2*n+d)/2 < n := by omega
      have guard : u (2*n) = allow := by simp [u]
      have g1 : u (2*n+1) = p := by simp [u,outside]
      have g2 : u (2*n+2) = q := by simp [u]
      have g3 : u (2*n+3) = w := by simp [u,outside]
      have reads (i : Fin n) : u (2*i.val) = row i := by
        have half : (2*i.val)/2 = i.val := by omega
        simp [u,half,i.isLt]
      have same : (fun i : Fin n => u (2*i.val)) = row := funext reads
      refine ⟨u,(counter_eval r s a allow u).mpr ?_,reads⟩
      rw [guard,g1,g2,g3,same]
      exact ⟨rfl,someChoice,allowed,left,right,last⟩
    rcases side with hit | hit | ⟨g,hit⟩
    · exact extend true false false (Or.inl rfl) (by simp) (fun _ => hit) (by simp) (by simp)
    · exact extend false true false (Or.inr (Or.inl rfl)) (by simp) (by simp) (fun _ => hit) (by simp)
    · exact extend false false true (Or.inr (Or.inr rfl)) (fun _ => g) (by simp) (by simp) (fun _ => hit)

theorem counter_width_count {n : Nat} (r s : Clause (Fin n)) (a : Row n) (g : Bool) :
    (∀ c ∈ counterFormula r s a g, c.length ≤ 3) ∧
      (counterFormula r s a g).length = 3 + r.length + s.length + n := by
  constructor
  · intro c used
    simp only [counterFormula,counterBody,condition,List.cons_append,List.nil_append,List.append_assoc,
      List.mem_cons,List.mem_append] at used
    rcases used with rfl | rfl | rfl | h | h | h
    · simp
    · simp
    · simp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
  · simp [counterFormula,counterBody,condition,opposite,encodeRow,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm]

theorem real_pair_collision {n : Nat} {r s : Clause (Fin n)} (open_ : collapse r s = false) :
    ∃ a : Row n,
      summary raw (visible (n := n) (counterFormula r s a true)) =
        summary raw (visible (n := n) (counterFormula r s a false)) ∧
      HasHit (visible (counterFormula r s a true)) (pairQuery r s) ∧
      ¬ HasHit (visible (counterFormula r s a false)) (pairQuery r s) := by
  obtain ⟨a,yes,hull⟩ := open_collision open_
  have noRows : visible (counterFormula r s a false) = (pairQuery r s)ᶜ := by
    rw [pair_complement]
    ext b
    simp [counter_visible]
  have withRow : visible (counterFormula r s a true) = insert a (pairQuery r s)ᶜ := by
    rw [pair_complement]
    ext b
    simp [counter_visible,Set.mem_insert_iff,or_comm,or_left_comm]
  refine ⟨a,by rwa [withRow,noRows], ⟨a,?_,yes⟩,?_⟩
  · rw [withRow]
    exact Set.mem_insert _ _
  · rw [noRows]
    rintro ⟨b,no,hit⟩
    exact no hit

theorem real_pair_reader_iff {n : Nat} (r s : Clause (Fin n)) :
    collapse r s = true ↔ ∃ read : AffineSubspace Field (Bits (Fin n)) → Prop,
      ∀ f : CNF Nat, (∀ c ∈ f, c.length ≤ 3) →
        (read (summary raw (visible (n := n) f)) ↔ HasHit (visible f) (pairQuery r s)) := by
  constructor
  · intro yes
    obtain ⟨read,correct⟩ := (collapse_exact r s).mp yes
    exact ⟨read,fun _ _ => correct _⟩
  · rintro ⟨read,correct⟩
    cases mark : collapse r s
    · obtain ⟨a,same,yes,no⟩ := real_pair_collision mark
      have hit := (correct _ (counter_width_count r s a true).1).mpr yes
      rw [same] at hit
      exact (no ((correct _ (counter_width_count r s a false).1).mp hit)).elim
    · rfl

end CanonicalResidual.PinSummary.ClauseHull
