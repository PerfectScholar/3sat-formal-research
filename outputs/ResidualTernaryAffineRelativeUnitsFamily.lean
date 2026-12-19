import ResidualTernaryAffineRelativeUnits

/-! Arbitrarily many separately compatible rows can collapse to one inconsistent affine system. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity

namespace JointParity

def row (n i : Nat) : Clause Nat := [(n,true),(i,true)]

def formula (n : Nat) : Form := (List.range n).map (row n)

def oppositeParity (n : Nat) : Eqn :=
  ⟨List.range n,!(((List.range n).map (fun _ => true)).sum)⟩

def frame (n : Nat) : Equations := [oppositeParity n,⟨[n],false⟩]

private theorem frame_exact (n : Nat) (a : Assignment) : (frame n).Holds a ↔
    (oppositeParity n).Holds a ∧ a n = false := by
  simp [frame,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

private theorem opposite_of_single_flip {ns : List Nat} {j : Nat} (unique : ns.Nodup) (present : j ∈ ns) :
    (ns.map (fun i => !(i == j))).sum = !((ns.map (fun _ => true)).sum) := by
  induction ns with
  | nil => simp at present
  | cons i ns ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp unique
    by_cases same : i = j
    · subst i
      have rest : ns.map (fun i => !(i == j)) = ns.map (fun _ => true) := by
        apply List.map_congr_left
        intro i hi
        have no : i ≠ j := fun eq => away (eq ▸ hi)
        simp [no]
      simp only [List.map_cons,beq_self_eq_true,Bool.not_true,List.sum_cons,rest]
      cases (ns.map (fun _ => true)).sum <;> decide
    · have listed : j ∈ ns := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      have compare : (i == j) = false := Bool.eq_false_iff.mpr (fun yes => same (beq_iff_eq.mp yes))
      simp only [List.map_cons,List.sum_cons,ih tail listed,compare,Bool.not_false]
      generalize (ns.map (fun _ : Nat => true)).sum = b
      cases b <;> decide

private def except (n j : Nat) : Assignment := fun i => !(i == n || i == j)

private theorem except_frame {n j : Nat} (inside : j < n) : (frame n).Holds (except n j) := by
  apply (frame_exact n _).mpr
  refine ⟨?_,by simp [except]⟩
  have reads : (List.range n).map (except n j) = (List.range n).map (fun i => !(i == j)) := by
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ n := (List.mem_range.mp hi).ne
    simp [except,ne]
  change ((List.range n).map (except n j)).sum = _
  rw [reads]
  exact opposite_of_single_flip List.nodup_range (List.mem_range.mpr inside)

private theorem except_row {n i j : Nat} (inside : i < n) (away : i ≠ j) :
    (row n i).eval (except n j) = true := by
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨(i,true),by simp [row],?_⟩
  simp [except,inside.ne,away]

theorem proper_subfamily_sat {n j : Nat} {f : Form} (inside : j < n)
    (sub : f ⊆ formula n) (missing : row n j ∉ f) :
    ∃ a : Assignment, (frame n).Holds a ∧ f.eval a = true := by
  refine ⟨except n j,except_frame inside,(CNF.eval_eq_true_iff ..).mpr (fun r used => ?_)⟩
  obtain ⟨i,seen,rfl⟩ := List.mem_map.mp (sub used)
  exact except_row (List.mem_range.mp seen) (fun eq => missing (eq ▸ used))

theorem family_unsat (n : Nat) : ¬ ∃ a : Assignment, (frame n).Holds a ∧ (formula n).eval a = true := by
  rintro ⟨a,base,cnf⟩
  obtain ⟨par,marker⟩ := (frame_exact n a).mp base
  have allTrue : (List.range n).map a = (List.range n).map (fun _ => true) := by
    apply List.map_congr_left
    intro i hi
    have inputs := (CNF.eval_eq_true_iff ..).mp cnf (row n i) (List.mem_map_of_mem hi)
    obtain ⟨⟨v,b⟩,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp inputs
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with eq | eq
    · cases eq
      simp [marker] at yes
    · cases eq
      exact yes
  change ((List.range n).map a).sum = !(((List.range n).map fun _ => true).sum) at par
  rw [allTrue] at par
  have diff (b : Bool) : b ≠ !b := by cases b <;> decide
  exact diff _ par

private theorem row_summary {n i : Nat} (many : 2 ≤ n) (inside : i < n) :
    summarize (frame n) (row n i) = [PhaseJoin.AffineClauseLearning.pin (i,true)] := by
  let j := if i = 0 then 1 else 0
  have bound : j < n := by dsimp [j]; split <;> omega
  have other : i ≠ j := by dsimp [j]; split <;> (rename_i h; omega)
  have marker_dead : live (frame n) (n,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,base,lit⟩ := (live_exact ..).mp yes
    have mark := ((frame_exact n a).mp base).2
    rw [Literal.eval_eq_true_iff] at lit
    exact Bool.noConfusion (mark.symm.trans lit)
  have active : live (frame n) (i,true) = true := by
    apply (live_exact ..).mpr
    exact ⟨except n j,except_frame bound,(Literal.eval_eq_true_iff ..).mpr (by simp [except,inside.ne,other])⟩
  have marker_excludes : excludes (frame n) (i,true) (n,true) = true := by
    apply (excludes_exact ..).mpr
    intro a base value
    rw [Literal.eval_eq_true_iff] at value
    exact (Bool.noConfusion (((frame_exact n a).mp base).2.symm.trans value) : False).elim
  have self : excludes (frame n) (i,true) (i,true) = true :=
    (excludes_exact ..).mpr (fun _ _ value => value)
  simp [summarize,row,marker_dead,active,marker_excludes,self]

theorem merged_rejects {n : Nat} (many : 2 ≤ n) : merged (formula n) (frame n) = true := by
  apply (merged_exact ..).mpr
  rintro ⟨a,model⟩
  apply family_unsat n
  refine ⟨a,(units_exact_if_all_kept ?_ a).mp model⟩
  intro r used
  obtain ⟨i,seen,rfl⟩ := List.mem_map.mp used
  simp [row_summary many (List.mem_range.mp seen)]

theorem pair_rule_misses {n : Nat} (many : 3 ≤ n) : covered (formula n) (frame n) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (covered_exact ..).mp yes with empty | ⟨r,hr,s,hs,bad⟩
  · exact empty ⟨except n 0,except_frame (by omega)⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
  have candidate : ∃ j, j < n ∧ i ≠ j ∧ k ≠ j := by
    by_cases zero : i ≠ 0 ∧ k ≠ 0
    · exact ⟨0,by omega,zero⟩
    by_cases one : i ≠ 1 ∧ k ≠ 1
    · exact ⟨1,by omega,one⟩
    push Not at zero one
    exact ⟨2,by omega,by omega,by omega⟩
  obtain ⟨j,bound,first,second⟩ := candidate
  exact bad ⟨except n j,except_frame bound,except_row (List.mem_range.mp hi) first,
    except_row (List.mem_range.mp hk) second⟩

theorem strict_family {n : Nat} (many : 3 ≤ n) :
    covered (formula n) (frame n) = false ∧ merged (formula n) (frame n) = true :=
  ⟨pair_rule_misses many,merged_rejects (by omega)⟩

end JointParity

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
