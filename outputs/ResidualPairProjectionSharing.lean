import ResidualPairProjectionNative

/-! Carry the common clauses once before distributing the remaining disjunction. -/
namespace CanonicalResidual.PairProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def merge (f g : CNF Nat) : CNF Nat :=
  f.filter g.contains ++ disjoin (f.filter (fun r => !g.contains r)) (g.filter (fun r => !f.contains r))

private theorem common_eval (f g : CNF Nat) (a : Nat → Bool) :
    CNF.eval a (f.filter g.contains) = true ↔ CNF.eval a (g.filter f.contains) = true := by
  simp only [CNF.eval_eq_true_iff,List.mem_filter,List.contains_iff_mem]
  constructor <;> intro h r used <;> exact h r ⟨used.2,used.1⟩

theorem merge_eval (f g : CNF Nat) (a : Nat → Bool) :
    (merge f g).eval a = true ↔ f.eval a = true ∨ g.eval a = true := by
  rw [merge,CNF.eval_append,Bool.and_eq_true,disjoin_eval,eval_filter_split f g.contains a,
    eval_filter_split g f.contains a,← common_eval f g a]
  tauto

theorem merge_length (f g : CNF Nat) : (merge f g).length = (f.filter g.contains).length +
    (f.filter (fun r => !g.contains r)).length * (g.filter (fun r => !f.contains r)).length := by
  simp only [merge,List.length_append,disjoin_length]

theorem merge_length_le_product (f g : CNF Nat) : (merge f g).length ≤ f.length * g.length := by
  by_cases empty : g = []
  · subst g
    simp [merge_length]
  · have positive : 1 ≤ g.length := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr empty)
    have remainder := List.length_filter_le (fun r => !f.contains r) g
    have common := Nat.mul_le_mul_left ((f.filter g.contains).length) positive
    rw [Nat.mul_one] at common
    calc
      _ = _ := merge_length f g
      _ ≤ (f.filter g.contains).length * g.length +
          (f.filter (fun r => !g.contains r)).length * g.length :=
        Nat.add_le_add common (Nat.mul_le_mul_left _ remainder)
      _ = _ := by rw [← Nat.add_mul,← List.length_eq_length_filter_add]

theorem merge_self (f : CNF Nat) : merge f f = f := by
  have common : f.filter f.contains = f := List.filter_eq_self.mpr (fun r hr => List.contains_iff_mem.mpr hr)
  have rest : f.filter (fun r => !f.contains r) = [] := List.filter_eq_nil_iff.mpr
    (fun r hr => by simp [hr])
  simp only [merge,common,rest,disjoin,CrossingProjection.resolve,List.flatMap_nil,List.append_nil]

def sharedLocalProjection (p : Input) : CNF Nat :=
  merge (merge (phase p false false) (phase p false true)) (merge (phase p true false) (phase p true true))

def sharedProject (p : Input) : CNF Nat := outsideRows p ++ sharedLocalProjection p

theorem sharedProject_eval (p : Input) (a : Nat → Bool) :
    (sharedProject p).eval a = true ↔ (project p).eval a = true := by
  simp only [sharedProject,project,sharedLocalProjection,localProjection,CNF.eval_append,Bool.and_eq_true,
    merge_eval,disjoin_eval]

theorem sharedProject_exact (p : Input) (a : Nat → Bool) :
    (sharedProject p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true :=
  (sharedProject_eval p a).trans (project_exact p a)

theorem sharedProject_length_le (p : Input) : (sharedProject p).length ≤ (project p).length := by
  simp only [sharedProject,project,sharedLocalProjection,localProjection,List.length_append,disjoin_length]
  exact Nat.add_le_add_left ((merge_length_le_product _ _).trans
    (Nat.mul_le_mul (merge_length_le_product _ _) (merge_length_le_product _ _))) _

theorem same_phase_count (p : Input) (g : CNF Nat) (same : ∀ x y : Bool, phase p x y = g) :
    (sharedProject p).length = (outsideRows p).length + g.length ∧
      (project p).length = (outsideRows p).length + g.length^4 := by
  constructor
  · simp only [sharedProject,sharedLocalProjection,same,merge_self,List.length_append]
  · simp only [project,localProjection,same,disjoin_length,List.length_append]
    ring

private theorem merge_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => merge p.1 p.2)
    (encPair encCNF encCNF) encCNF := by
  let enc := encPair encCNF encCNF
  let data := fst enc BatchBinary.encRow
  let row := snd enc BatchBinary.encRow
  have inRight := contains data.snd' row
  have inLeft := contains data.fst' row
  have common := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.contains r)
    (fst encCNF encCNF) inRight
  have left := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !p.2.contains r)
    (fst encCNF encCNF) (bool_not.comp inRight)
  have right := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !p.1.contains r)
    (snd encCNF encCNF) (bool_not.comp inLeft)
  exact listAppend' common (CrossingProjection.resolve_poly.comp (left.prod right))

theorem sharedProject_poly : ComputableInPolyTime sharedProject encInput encCNF := by
  have left := merge_poly.comp ((phase_poly false false).prod (phase_poly false true))
  have right := merge_poly.comp ((phase_poly true false).prod (phase_poly true true))
  exact listAppend' outsideRows_poly (merge_poly.comp (left.prod right))

end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.sharedProject_exact
#print axioms CanonicalResidual.PairProjection.sharedProject_length_le
#print axioms CanonicalResidual.PairProjection.same_phase_count
#print axioms CanonicalResidual.PairProjection.sharedProject_poly
