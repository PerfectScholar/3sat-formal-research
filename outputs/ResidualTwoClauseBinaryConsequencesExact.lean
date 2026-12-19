import ResidualTwoClauseBinaryConsequences

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BranchAgreement (Lit)
open ImplicationCover (falsifiable falsifiable_exact)

def covered (b : CNF Nat) (rs : Rows) : Bool :=
  let o := GuardImplicationTable.build b
  !falsifiable o rs.1 && !falsifiable o rs.2

def replace (p : Query) : Option (CNF Nat) :=
  if ClauseMinimum.narrow p.1 then
    let b := hull p
    if covered b p.2 then some b else none
  else none

theorem covered_exact {b : CNF Nat} (width : ∀ q ∈ b,q.length ≤ 2) (rs : Rows) :
    covered b rs = true ↔ ∀ a, b.eval a = true → rs.1.eval a = true ∧ rs.2.eval a = true := by
  have noWitness (r : Clause Nat) :
      (!falsifiable (GuardImplicationTable.build b) r) = true ↔ ∀ a,b.eval a = true → r.eval a = true := by
    simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,falsifiable_exact width]
    constructor
    · intro no a model
      by_contra bad
      exact no ⟨a,model,bad⟩
    · exact fun yes ⟨a,model,no⟩ => no (yes a model)
  simp only [covered,Bool.and_eq_true,noWitness]
  exact ⟨fun ⟨h,k⟩ a model => ⟨h a model,k a model⟩,
    fun h => ⟨fun a model => (h a model).1,fun a model => (h a model).2⟩⟩

theorem hull_models_base {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) {a : Nat → Bool}
    (model : (hull p).eval a = true) : p.1.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have present : r ∈ full p := List.mem_append_left _ hr
  have scope : ∀ l ∈ r, l.1 ∈ (full p).vars := fun l hl => CNF.mem_vars.mpr ⟨r,present,l.2,hl⟩
  have h : r ∈ hull p := (hull_exact width).mpr ⟨⟨width r hr,scope⟩,
    fun _ yes => (CNF.eval_eq_true_iff ..).mp yes _ present⟩
  exact (CNF.eval_eq_true_iff ..).mp model r h

theorem covered_hull_iff {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) :
    covered (hull p) p.2 = true ↔ ∀ a, (hull p).eval a = (full p).eval a := by
  rw [covered_exact (hull_width p)]
  constructor
  · intro ready a
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun model => ?_,full_models_hull width⟩
    obtain ⟨left,right⟩ := ready a model
    have below := hull_models_base width model
    simp [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,below,left,right]
  · intro h a model
    have ready := (h a).symm.trans model
    have reads : p.1.eval a = true ∧ p.2.1.eval a = true ∧ p.2.2.eval a = true := by
      simpa [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using ready
    exact reads.2

/-- Any exact binary representation, including one written using new names, is captured by the hull. -/
theorem hull_contains_all_binary_models {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2)
    {g : CNF Nat} (small : ∀ r ∈ g,r.length ≤ 2) (equiv : ∀ a, g.eval a = (full p).eval a) :
    ∀ a, (hull p).eval a = (full p).eval a := by
  classical
  let f := full p
  let fill (a : Nat → Bool) (v : Nat) := if v ∈ f.vars then a v else false
  have same (a : Nat → Bool) : f.eval (fill a) = f.eval a :=
    CNF.eval_congr (fun v live => ite_eq_left live)
  intro a
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_,full_models_hull width⟩
  have model : g.eval (fill a) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_cases automatic : ∃ l ∈ r,l.1 ∉ f.vars ∧ l.2 = false
    · obtain ⟨l,hl,out,sign⟩ := automatic
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [fill,out,sign]⟩
    · let clip : Clause Nat := r.filter (fun l => f.vars.contains l.1)
      have entail (b : Nat → Bool) (modelB : f.eval b = true) : Clause.eval b clip = true := by
        have bGood := (equiv (fill b)).trans ((same b).trans modelB)
        obtain ⟨l,hl,pays⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp bGood r used)
        have live : l.1 ∈ f.vars := by
          by_contra off
          exact automatic ⟨l,hl,off,pays.symm.trans (show fill b l.1 = false from ite_eq_right off)⟩
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr live⟩,(ite_eq_left live).symm.trans pays⟩
      have scope : ∀ l ∈ clip,l.1 ∈ f.vars := fun l hl =>
        List.contains_iff_mem.mp (List.mem_filter.mp hl).2
      have len : clip.length ≤ 2 := (List.length_filter_le ..).trans (small r used)
      have inHull : clip ∈ hull p := (hull_exact width).mpr ⟨⟨len,scope⟩,entail⟩
      obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp h clip inHull)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,(ite_eq_left (scope l hl)).trans sign⟩
  exact (same a).symm.trans ((equiv (fill a)).symm.trans model)

theorem replace_exact {p : Query} {b : CNF Nat} (hit : replace p = some b) :
    (∀ r ∈ b,r.length ≤ 2) ∧ ∀ a,b.eval a = (full p).eval a := by
  change (if ClauseMinimum.narrow p.1 then if covered (hull p) p.2 then some (hull p) else none else none) = _ at hit
  split at hit
  · rename_i h
    split at hit
    · rename_i cover
      have eq := Option.some.inj hit
      rw [← eq]
      exact ⟨hull_width p,(covered_hull_iff ((ClauseMinimum.narrow_exact _).mp h)).mp cover⟩
    · cases hit
  · cases hit

theorem replace_succeeds_iff {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) :
    (∃ b,replace p = some b) ↔
      ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 2) ∧ ∀ a,g.eval a = (full p).eval a := by
  constructor
  · rintro ⟨b,hit⟩
    exact ⟨b,replace_exact hit⟩
  · rintro ⟨g,small,equiv⟩
    have yes := (covered_hull_iff width).mpr (hull_contains_all_binary_models width small equiv)
    exact ⟨hull p,by simp [replace,(ClauseMinimum.narrow_exact _).mpr width,yes]⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
