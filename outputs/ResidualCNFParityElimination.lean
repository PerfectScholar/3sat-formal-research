import PolarityRejectionParityCNF
import ResidualCofactorSchedule

/-! Eliminate independent, explicitly defined XOR outputs through an arbitrary CNF context. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

abbrev Binding := Nat × Nat × Nat

def lookup (defs : List Binding) (v : Nat) : Option Binding :=
  defs.find? fun d => d.1 == v

def header (defs : List Binding) : CNF Nat :=
  defs.flatMap fun d => PolarityProjection.xorRows d.2.1 d.2.2 d.1

structure Independent (defs : List Binding) : Prop where
  output : ∀ d ∈ defs, lookup defs d.1 = some d
  left : ∀ d ∈ defs, lookup defs d.2.1 = none
  right : ∀ d ∈ defs, lookup defs d.2.2 = none

def restore (defs : List Binding) (a : Assignment) (v : Nat) : Bool :=
  (lookup defs v).elim (a v) (fun d => a d.2.1 ^^ a d.2.2)

theorem restore_header {defs : List Binding} (valid : Independent defs) (a : Assignment) :
    (header defs).eval (restore defs a) = true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro d used
  apply (PolarityProjection.xorRows_exact ..).mpr
  simp [restore,valid.output d used,valid.left d used,valid.right d used]

theorem restore_model {defs : List Binding} {a : Assignment}
    (satisfies : (header defs).eval a = true) : restore defs a = a := by
  funext v
  unfold restore
  cases found : lookup defs v with
  | none => rfl
  | some d =>
    have hit := List.find?_some (p := fun d : Binding => d.1 == v) found
    have name : d.1 = v := beq_iff_eq.mp hit
    have used := List.mem_of_find?_eq_some found
    have edge := (CNF.eval_flatMap_eq_true_iff ..).mp satisfies d used
    have xor := (PolarityProjection.xorRows_exact ..).mp edge
    exact name ▸ xor.symm

def literalRows (defs : List Binding) (l : Literal Nat) : CNF Nat :=
  (lookup defs l.1).elim [[l]] fun d =>
    [[(d.2.1,true),(d.2.2,l.2)],[(d.2.1,false),(d.2.2,!l.2)]]

theorem literalRows_eval (defs : List Binding) (l : Literal Nat) (a : Assignment) :
    (literalRows defs l).eval a = l.eval (restore defs a) := by
  rcases l with ⟨v,b⟩
  cases found : lookup defs v with
  | none => simp [literalRows,restore,found,Literal.eval]
  | some d =>
    cases a₁ : a d.2.1 <;> cases a₂ : a d.2.2 <;> cases b <;>
      simp [literalRows,restore,found,Literal.eval,a₁,a₂,Bool.xor]

def orForms (left right : CNF Nat) : CNF Nat :=
  left.flatMap fun r => right.map (r ++ ·)

private theorem row_eval_append (r q : Clause Nat) (a : Assignment) :
    Clause.eval a (r ++ q) = (r.eval a || q.eval a) := by
  simp [Clause.eval,List.any_append]

theorem orForms_eval (left right : CNF Nat) (a : Assignment) :
    (orForms left right).eval a = (left.eval a || right.eval a) := by
  apply Bool.eq_iff_iff.mpr
  rw [orForms,CNF.eval_flatMap_eq_true_iff]
  simp only [CNF.eval_map_eq_true_iff,row_eval_append,Bool.or_eq_true]
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro combined
    by_cases holds : ∀ r ∈ left, r.eval a = true
    · exact Or.inl holds
    · right
      push Not at holds
      obtain ⟨r,used,no⟩ := holds
      exact fun q hq => (combined r used q hq).resolve_left no
  · rintro (holds | holds) r hr q hq
    · exact Or.inl (holds r hr)
    · exact Or.inr (holds q hq)

def expand (defs : List Binding) : Clause Nat → CNF Nat
  | [] => [[]]
  | l :: ls => orForms (literalRows defs l) (expand defs ls)

theorem expand_eval (defs : List Binding) (r : Clause Nat) (a : Assignment) :
    (expand defs r).eval a = r.eval (restore defs a) := by
  induction r with
  | nil => rfl
  | cons l rest ih =>
    rw [expand,orForms_eval,literalRows_eval,ih]
    rfl

private theorem orForms_count (left right : CNF Nat) :
    (orForms left right).length = left.length * right.length := by
  induction left with
  | nil => simp [orForms]
  | cons row rest ih =>
    simp only [orForms,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    exact congrArg (right.length + ·) ih |>.trans (Nat.add_comm ..)

theorem expand_count (defs : List Binding) (r : Clause Nat) :
    (expand defs r).length ≤ 2^r.length := by
  induction r with
  | nil => simp [expand]
  | cons l tail ih =>
    have lit : (literalRows defs l).length ≤ 2 := by
      cases h : lookup defs l.1 <;> simp [literalRows,h]
    rw [expand,orForms_count,List.length_cons,pow_succ']
    exact Nat.mul_le_mul lit ih

theorem expand_width (defs : List Binding) (r : Clause Nat) :
    ∀ q ∈ expand defs r, q.length ≤ 2*r.length := by
  induction r with
  | nil => simp [expand]
  | cons l tail ih =>
    intro q used
    obtain ⟨x,hx,part⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp part
    have headWidth : x.length ≤ 2 := by
      cases h : lookup defs l.1
      · have same : x = [l] := by simpa [literalRows,h] using hx
        simp [same]
      · simp only [literalRows,h,Option.elim_some,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> simp
    have old := ih y hy
    simp only [List.length_append,List.length_cons]
    omega

def strip (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => !(header defs).contains r

def project (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  (strip defs f).flatMap (expand defs)

theorem project_eval {defs : List Binding} (valid : Independent defs) (f : CNF Nat) (a : Assignment) :
    (project defs f).eval a = f.eval (restore defs a) := by
  apply Bool.eq_iff_iff.mpr
  rw [project,CNF.eval_flatMap_eq_true_iff]
  simp only [expand_eval,CNF.eval_eq_true_iff,strip,List.mem_filter,
    Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro model row used
    by_cases gate : row ∈ header defs
    · exact (CNF.eval_eq_true_iff ..).mp (restore_header valid a) row gate
    · exact model row ⟨used,fun hit => gate (List.contains_iff_mem.mp hit)⟩
  · intro good row used
    exact good row used.1

theorem project_exact {defs : List Binding} (valid : Independent defs) {f : CNF Nat}
    (discovered : header defs ⊆ f) (a : Assignment) :
    (project defs f).eval a = true ↔
      ∃ model : Assignment, f.eval model = true ∧ ∀ v, lookup defs v = none → model v = a v := by
  rw [project_eval valid]
  constructor
  · intro yes
    exact ⟨restore defs a,yes,fun v hv => by simp [restore,hv]⟩
  · rintro ⟨model,good,agrees⟩
    have header_good : (header defs).eval model = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp good r (discovered hr)
    have same : restore defs a = model := by
      funext v
      cases found : lookup defs v with
      | none => simpa [restore,found] using (agrees v found).symm
      | some d =>
        have used := List.mem_of_find?_eq_some found
        have expected := congrFun (restore_model header_good) v
        simpa [restore,found,← agrees d.2.1 (valid.left d used),← agrees d.2.2 (valid.right d used)] using expected
    rwa [same]

theorem project_sat {defs : List Binding} (valid : Independent defs) {f : CNF Nat}
    (discovered : header defs ⊆ f) : (project defs f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨model,good,_⟩ := (project_exact valid discovered a).mp yes
    exact ⟨model,good⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(project_exact valid discovered a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

theorem project_count (defs : List Binding) (f : CNF Nat) (width : Nat)
    (small : ∀ row ∈ f, row.length ≤ width) : (project defs f).length ≤ f.length * 2^width := by
  have expand_bound (rows : CNF Nat) (bounded : ∀ row ∈ rows, row.length ≤ width) :
      (rows.flatMap (expand defs)).length ≤ rows.length*2^width := by
    induction rows with
    | nil => simp
    | cons r tail ih =>
      have head := (expand_count defs r).trans (Nat.pow_le_pow_right (by decide) (bounded r List.mem_cons_self))
      have rest := ih (fun row used => bounded row (List.mem_cons_of_mem _ used))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  exact (expand_bound (strip defs f) (fun r hr => small r (List.mem_filter.mp hr).1)).trans
    (Nat.mul_le_mul_right _ (List.length_filter_le ..))

theorem project_width (defs : List Binding) (f : CNF Nat) (width : Nat)
    (small : ∀ row ∈ f, row.length ≤ width) : ∀ q ∈ project defs f, q.length ≤ 2*width := by
  intro q used
  obtain ⟨r,kept,found⟩ := List.mem_flatMap.mp used
  exact (expand_width defs r q found).trans (Nat.mul_le_mul_left _ (small r (List.mem_filter.mp kept).1))

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.project_exact
#print axioms CanonicalResidual.ParityElimination.project_count
