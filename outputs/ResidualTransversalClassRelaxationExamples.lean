import ResidualTransversalClassRelaxation

namespace CanonicalResidual.ConflictTransversal.ClassRelaxation

open Cslib.Logic.PL

def yesCNF : CNF Nat :=
  [[(0,true)],[(1,true)],[(0,false),(1,true)],[(0,true),(1,false)]]

def noCNF : CNF Nat :=
  [[(0,true)],[(1,true)],[(0,false),(1,false)],[(0,true),(1,true)]]

def rowColors (q : Input) : List (List Color) :=
  q.1.1.map fun row => row.filterMap fun v =>
    (q.2.find? fun entry => entry.1 == v).map Prod.snd

theorem controls_same_row_colors :
    rowColors (labeled yesCNF) = [[Sum.inl 0],[Sum.inl 1],[Sum.inl 0,Sum.inl 1],[Sum.inl 0,Sum.inl 1]] ∧
    rowColors (labeled noCNF) = rowColors (labeled yesCNF) := by
  decide +kernel

private theorem control_count (x : Nat) : List.count x [0,1,0,1,0,1] ≤ 3 := by
  match x with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | n + 2 =>
    have absent : n + 2 ∉ ([0,1,0,1,0,1] : List Nat) := by simp
    rw [List.count_eq_zero.mpr absent]
    decide

theorem controls_have_one_exception_in_each_class :
    Shape (labeled yesCNF) ∧ Shape (labeled noCNF) ∧
      Exception (labeled yesCNF) (Sum.inl 0) (0,0) (3,0) ∧
      Exception (labeled yesCNF) (Sum.inl 1) (1,0) (2,1) ∧
      Exception (labeled noCNF) (Sum.inl 0) (0,0) (3,0) ∧
      Exception (labeled noCNF) (Sum.inl 1) (1,0) (3,1) := by
  refine ⟨labeled_shape _ ?_ ?_,labeled_shape _ ?_ ?_,?_⟩
  · simp [yesCNF]
  · exact control_count
  · simp [noCNF]
  · exact control_count
  · unfold Exception HasColor Adjacent
    simp only [← List.contains_iff_mem]
    decide +kernel

theorem controls_have_different_answers :
    HasTransversal (labeled yesCNF).1 ∧ ¬ HasTransversal (labeled noCNF).1 := by
  change HasTransversal (encode yesCNF) ∧ ¬ HasTransversal (encode noCNF)
  rw [encode_exact,encode_exact]
  constructor
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rintro ⟨a,sat⟩
    have rows := (CNF.eval_eq_true_iff ..).mp sat
    have unit0 := (Clause.eval_eq_true_iff ..).mp (rows [(0,true)] (by decide))
    have unit1 := (Clause.eval_eq_true_iff ..).mp (rows [(1,true)] (by decide))
    have last := (Clause.eval_eq_true_iff ..).mp (rows [(0,false),(1,false)] (by decide))
    obtain ⟨l,hl,ok⟩ := unit0
    obtain ⟨m,hm,ok'⟩ := unit1
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hm
    obtain ⟨p,hp,bad⟩ := last
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp_all

end CanonicalResidual.ConflictTransversal.ClassRelaxation
