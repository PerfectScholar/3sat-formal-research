import ResidualTwoClauseBinaryConsequencesExact

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ImplicationCover (check_model)
open BranchAgreement (Lit)

def Projects (f g : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, f.eval a = true ↔ ∃ w : Nat → Bool, g.eval w = true ∧ ∀ v ∈ f.vars,w v = a v

private theorem pair_denied (a : Nat → Bool) (l m : Lit) :
    Clause.eval a [l.negate,m.negate] = false ↔ a l.1 = l.2 ∧ a m.1 = m.2 := by
  rw [← denial_exact]
  simp [denial]

theorem projected_hull_exact {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2)
    {g : CNF Nat} (small : ∀ r ∈ g,r.length ≤ 2) (same : Projects (full p) g) :
    ∀ a, (hull p).eval a = (full p).eval a := by
  let f := full p
  intro a
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun conserved => ?_,full_models_hull width⟩
  have gSat : g.Satisfiable := by
    by_contra fail
    have absent (b : Nat → Bool) (model : f.eval b = true) : Clause.eval b [] = true := by
      obtain ⟨w,yes,_⟩ := (same b).mp model
      exact (fail ⟨w,yes⟩).elim
    have stored : ([] : Clause Nat) ∈ hull p := (hull_exact width).mpr ⟨⟨by decide,by simp⟩,absent⟩
    have paid := (CNF.eval_eq_true_iff ..).mp conserved [] stored
    simp at paid
  let o := GuardImplicationTable.build g
  let pins := f.distinctVars.map fun v => (v,a v)
  have reads {l : Lit} (used : l ∈ pins) : l.1 ∈ f.vars ∧ a l.1 = l.2 := by
    obtain ⟨v,live,rfl⟩ := List.mem_map.mp used
    exact ⟨CNF.mem_distinctVars.mp live,rfl⟩
  have live : !o.1 = true := by
    have h := Bool.eq_false_of_not_eq_true fun bad => (GuardImplicationTable.conflict_exact small).mp bad gSat
    change o.1 = false at h
    simp [h]
  have pairs (l : Lit) (hl : l ∈ pins) (m : Lit) (hm : m ∈ pins) :
      ProjectedPins.Shared.compatible o l m = true := by
    by_contra denied
    let q : Clause Nat := [l.negate,m.negate]
    have names (c : Lit) (hc : c ∈ q) : c.1 ∈ f.vars := by
      rcases List.mem_pair.mp hc with rfl | rfl
      · exact (reads hl).1
      · exact (reads hm).1
    have entailed (b : Nat → Bool) (model : f.eval b = true) : q.eval b = true := by
      by_contra missed
      have bits := (pair_denied b l m).mp (Bool.eq_false_of_not_eq_true missed)
      obtain ⟨w,yes,agrees⟩ := (same b).mp model
      exact denied (compatible_from_model small yes
        ((agrees l.1 (reads hl).1).trans bits.1) ((agrees m.1 (reads hm).1).trans bits.2))
    have kept : q ∈ hull p := (hull_exact width).mpr ⟨⟨by simp [q],names⟩,entailed⟩
    have paid := (CNF.eval_eq_true_iff ..).mp conserved q kept
    have falseAt : q.eval a = false := (pair_denied a l m).mpr ⟨(reads hl).2,(reads hm).2⟩
    exact Bool.noConfusion (falseAt.symm.trans paid)
  have check : ProjectedPins.Shared.check o pins = true :=
    Bool.and_eq_true_iff.mpr ⟨live,List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr (pairs l hl)⟩
  obtain ⟨w,model,has⟩ := (check_model small pins).mp check
  refine (same a).mpr ⟨w,model,fun v hv => ?_⟩
  exact has (v,a v) (List.mem_map_of_mem (CNF.mem_distinctVars.mpr hv))

theorem replace_succeeds_iff_projected {p : Query} (width : ∀ r ∈ p.1,r.length ≤ 2) :
    (∃ b,replace p = some b) ↔ ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 2) ∧ Projects (full p) g := by
  constructor
  · rintro ⟨b,hit⟩
    obtain ⟨small,same⟩ := replace_exact hit
    refine ⟨b,small,fun a => ⟨fun h => ⟨a,(same a).trans h,fun _ _ => rfl⟩,?_⟩⟩
    rintro ⟨w,model,agrees⟩
    exact (CNF.eval_congr agrees).symm.trans ((same w).symm.trans model)
  · rintro ⟨g,small,same⟩
    exact (replace_succeeds_iff width).mpr ⟨hull p,hull_width p,projected_hull_exact width small same⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
