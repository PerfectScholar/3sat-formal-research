import ResidualSemanticMinorityGuardCheck
import ResidualSharedMinorityTailNative

/-! Find, compress and settle a semantically equivalent pair before projection can copy its guards. -/
namespace CanonicalResidual.SemanticMinorityGuards

open Cslib.Logic.PL Cslib.Complexity
open SharedMinorityTail (Assignment eraseName renameLiteral sharedCNF solveAfterShare solveAfterShare_exact)

def pivots (f : CNF Nat) : List Pivot := f.flatten.map flip

def pairs (f : CNF Nat) : List Pair :=
  (pivots f).flatMap (fun v => (pivots f).map (fun w => (v,w)))

def pick (f : CNF Nat) : Option Pair := (pairs f).find? (fun p => admissible (f,p))

private theorem pivots_mem {f : CNF Nat} {v : Pivot} : v ∈ pivots f ↔ flip v ∈ f.flatten := by
  constructor
  · intro used
    obtain ⟨l,inF,rfl⟩ := List.mem_map.mp used
    simpa [flip] using inF
  · intro used
    exact List.mem_map.mpr ⟨flip v,used,by simp [flip]⟩

theorem pick_valid {f : CNF Nat} {p : Pair} (found : pick f = some p) :
    EquivalentPair f p.1 p.2 ∧ flip p.1 ∈ f.flatten ∧ flip p.2 ∈ f.flatten := by
  have tested := List.find?_some (p := fun x => admissible (f,x)) found
  have chosen := List.mem_of_find?_eq_some found
  obtain ⟨v,used,paired⟩ := List.mem_flatMap.mp chosen
  obtain ⟨w,inF,rfl⟩ := List.mem_map.mp paired
  exact ⟨admissible_sound tested,pivots_mem.mp used,pivots_mem.mp inF⟩

theorem pick_none_iff {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : pick f = none ↔
    ¬ ∃ v w : Pivot, flip v ∈ f.flatten ∧ flip w ∈ f.flatten ∧ EquivalentPair f v w := by
  constructor
  · rintro stopped ⟨v,w,hv,hw,valid⟩
    have used : (v,w) ∈ pairs f := List.mem_flatMap.mpr ⟨v,pivots_mem.mpr hv,
      List.mem_map_of_mem (pivots_mem.mpr hw)⟩
    exact List.find?_eq_none.mp stopped (v,w) used ((admissible_iff_of_width3 width).mpr valid)
  · intro absent
    apply List.find?_eq_none.mpr
    intro p used ok
    obtain ⟨v,hv,paired⟩ := List.mem_flatMap.mp used
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp paired
    exact absent ⟨v,w,pivots_mem.mp hv,pivots_mem.mp hw,admissible_sound ok⟩

def normalize (f : CNF Nat) : CNF Nat := (f.map List.dedup).dedup

theorem normalize_eval (f : CNF Nat) (a : Assignment) : (normalize f).eval a = true ↔ f.eval a = true := by
  simp only [normalize,CNF.eval_eq_true_iff,List.mem_dedup]
  constructor
  · intro holds r used
    simpa only [Clause.eval_eq_true_iff,List.mem_dedup] using holds _ (List.mem_map_of_mem used)
  · intro holds r used
    obtain ⟨s,inInput,rfl⟩ := List.mem_map.mp used
    simpa only [Clause.eval_eq_true_iff,List.mem_dedup] using holds s inInput

def squeeze (f : CNF Nat) : CNF Nat := (pick f).elim f fun p => normalize (aliased f p.1 p.2)

theorem squeeze_sat (f : CNF Nat) : (squeeze f).Satisfiable ↔ f.Satisfiable := by
  cases found : pick f with
  | none => simp [squeeze,found]
  | some p =>
    simp only [squeeze,found,Option.elim_some]
    exact (exists_congr (normalize_eval (aliased f p.1 p.2))).trans (alias_sat (pick_valid found).1)

theorem squeeze_strict {f : CNF Nat} {p : Pair} (found : pick f = some p) : (squeeze f).length < f.length := by
  obtain ⟨r,inF,seen⟩ := List.mem_flatten.mp (pick_valid found).2.2
  have neg : minority p.2 r = true := List.contains_iff_mem.mpr seen
  have less : (trim f p.2).length < f.length := by
    apply Nat.lt_of_le_of_ne (List.length_filter_le ..)
    intro same
    have h := (List.length_filter_eq_length_iff.mp same) r inF
    simp [neg] at h
  apply Nat.lt_of_le_of_lt _ less
  simp only [squeeze,found,Option.elim_some]
  exact (List.dedup_sublist _).length_le.trans (by simp [aliased,sharedCNF])

private theorem parent_row {f : CNF Nat} {p : Pair} {r : Clause Nat} (used : r ∈ normalize (aliased f p.1 p.2)) :
    ∃ s ∈ f, r = (s.map (renameLiteral (orientation p.1 p.2) p.1.1)).dedup := by
  simp only [normalize,aliased,sharedCNF,List.mem_dedup] at used
  obtain ⟨mapped,inOutput,rfl⟩ := List.mem_map.mp used
  obtain ⟨s,inTrim,rfl⟩ := List.mem_map.mp inOutput
  exact ⟨s,(List.mem_filter.mp inTrim).1,rfl⟩

theorem squeeze_shape (f : CNF Nat) :
    (squeeze f).length ≤ f.length ∧
    (∀ n, (∀ r ∈ f, r.length ≤ n) → ∀ r ∈ squeeze f, r.length ≤ n) ∧
    (squeeze f).vars ⊆ f.vars := by
  cases found : pick f with
  | none => simp only [squeeze,found,Option.elim_none]; exact ⟨le_rfl,fun _ h => h,fun _ h => h⟩
  | some p =>
    refine ⟨(squeeze_strict found).le,?_,?_⟩
    · simp only [squeeze,found,Option.elim_some]
      intro n width r used
      obtain ⟨s,inF,rfl⟩ := parent_row used
      exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using width s inF)
    · simp only [squeeze,found,Option.elim_some]
      intro v used
      change v ∈ ((normalize (aliased f p.1 p.2)).flatten.map Prod.fst) at used
      obtain ⟨l,inOutput,which⟩ := List.mem_map.mp used
      obtain ⟨r,usedRow,inRow⟩ := List.mem_flatten.mp inOutput
      obtain ⟨s,inF,rfl⟩ := parent_row usedRow
      obtain ⟨before,inS,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp inRow)
      cases d : orientation p.1 p.2 before.1 with
      | none =>
        rw [show v = before.1 by simpa [renameLiteral,d] using which.symm]
        exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨s,inF,inS⟩)
      | some sign =>
        rw [show v = p.1.1 by simpa [renameLiteral,d] using which.symm]
        exact List.mem_map.mpr ⟨flip p.1,(pick_valid found).2.1,rfl⟩

def finish (f : CNF Nat) : CNF Nat := squeeze^[f.length] f

theorem finish_fixed (f : CNF Nat) : pick (finish f) = none := by
  have stops (g : CNF Nat) (n : Nat) (enough : g.length ≤ n) : pick (squeeze^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      subst g
      rfl
    | succ n ih =>
      cases found : pick g with
      | none =>
        have same : squeeze g = g := by simp [squeeze,found]
        rw [Function.iterate_fixed same,found]
      | some p =>
        rw [Function.iterate_succ_apply]
        have := squeeze_strict found
        exact ih _ (by omega)
  exact stops _ _ le_rfl

theorem finish_sat (f : CNF Nat) : (finish f).Satisfiable ↔ f.Satisfiable := by
  unfold finish
  generalize f.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',squeeze_sat,ih]

def solve (f : CNF Nat) : Option Bool := (solveAfterShare (finish f)).elim (solveAfterShare f) some

theorem solve_exact {f : CNF Nat} {b : Bool} (decided : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases fresh : solveAfterShare (finish f) with
  | none => exact solveAfterShare_exact (by simpa [solve,fresh] using decided)
  | some bit =>
    have answer : bit = b := by simpa [solve,fresh] using decided
    rw [← answer]
    exact (solveAfterShare_exact fresh).trans (finish_sat f)

theorem solve_preserves_success {f : CNF Nat} {b : Bool} (old : solveAfterShare f = some b) : solve f = some b := by
  cases fresh : solveAfterShare (finish f) with
  | none => simpa [solve,fresh] using old
  | some bit =>
    have matchAnswer : bit = b := Bool.eq_iff_iff.mpr
      (((solveAfterShare_exact fresh).trans (finish_sat f)).trans (solveAfterShare_exact old).symm)
    simp [solve,fresh,matchAnswer]

end CanonicalResidual.SemanticMinorityGuards
