import ResidualSemanticSupportParityCatalogNative
import ResidualPhaseRelativeBorderPortChainBlindTriples
import CslibFrontier.Logics.Propositional.CNF.Parity

namespace CanonicalResidual.SemanticSupport.ParityCatalog

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (nameFormula)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples (read_word)

private theorem fitsScope_exclude (B : Finset Nat) (a : Nat → Bool) :
    fitsScope B.toList (Clause.exclude B a) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun l hl => ?_),List.all_eq_true.mpr (fun v hv => ?_)⟩
  · exact List.contains_iff_mem.mpr (Finset.mem_toList.mpr (Clause.mem_exclude.mp hl).1)
  · have live := Finset.mem_toList.mp hv
    cases h : a v <;> simp [Clause.mem_exclude,live,h]

theorem complete_parityOnEq (f : CNF Nat) (B : Finset Nat) (c : Bool) (hB : B.Nonempty)
    (included : CNF.parityOnEq B c ⊆ f) : complete f B.toList (!c) = true := by
  apply (complete_iff _ _ _).mpr
  have nonempty : B.toList ≠ [] := by
    obtain ⟨v,hv⟩ := hB
    intro he
    have hm := Finset.mem_toList.mpr hv
    rw [he] at hm
    exact List.not_mem_nil hm
  refine ⟨nonempty,fun w hw => ?_⟩
  obtain ⟨len,p⟩ := (mem_parityWords _ _ _).mp hw
  let a := SAT.assignment (nameFormula B.toList) w
  have aligned : B.toList.map a = w := read_word B.nodup_toList len
  have parity : wordParity (B.toList.map a) = parityOn B a := by
    simp [wordParity_eq_sum,parityOn_eq_sum]
  have invalid : (CNF.parityOnEq B c).eval a ≠ true := by
    intro sat
    have eq := (CNF.eval_parityOnEq_eq_true_iff B c a).mp sat
    rw [← parity,aligned,p] at eq
    cases c <;> contradiction
  obtain ⟨r,hr,no⟩ : ∃ r ∈ CNF.parityOnEq B c, r.eval a ≠ true := by
    have excluded : ¬∀ r ∈ CNF.parityOnEq B c, r.eval a = true := fun hall =>
      invalid ((CNF.eval_eq_true_iff a _).mpr hall)
    push Not at excluded
    exact excluded
  obtain ⟨y,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hr
  have fit := fitsScope_exclude B y
  have fp := (fingerprint_exact fit a).mp (Bool.eq_false_iff.mpr no)
  exact (mem_forbidden f _ _ w).mpr ⟨p,_,included hr,fit,fp.symm.trans aligned⟩

theorem parityOnEq_row_covered (f : CNF Nat) (B : Finset Nat) (c : Bool) (hB : B.Nonempty)
    (included : CNF.parityOnEq B c ⊆ f) {r : Clause Nat} (hr : r ∈ CNF.parityOnEq B c) :
    r ∉ residue f := by
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hr
  have scope : names (Clause.exclude B a) = B.toList := by
    simp [names,Clause.exclude,Function.comp_def,List.dedup_eq_self.mpr B.nodup_toList]
  have member : (B.toList,!c) ∈ selected f := by
    rw [← scope]
    exact selected_of_scope (included hr) _ (by rw [scope]; exact complete_parityOnEq f B c hB included)
  have fit := fitsScope_exclude B a
  have no : (Clause.exclude B a).eval a = false := by
    apply Bool.eq_false_iff.mpr
    simp [Clause.eval_exclude_eq_true_iff]
  have wrong : parityOn B a ≠ c := by
    intro good
    have sat := (CNF.eval_parityOnEq_eq_true_iff B c a).mpr good
    have yes := (CNF.eval_eq_true_iff a _).mp sat _ hr
    simp [no] at yes
  have complement : parityOn B a = !c := by
    cases c <;> cases hp : parityOn B a <;> simp_all
  have tag : wordParity (fingerprint B.toList (Clause.exclude B a)) = !c := by
    rw [← (fingerprint_exact fit a).mp no,wordParity_eq_sum,Finset.sum_map_toList,← parityOn_eq_sum]
    exact complement
  have covered : ((selected f).any fun q => excludes q (Clause.exclude B a)) = true :=
    List.any_eq_true.mpr ⟨_,member,Bool.and_eq_true_iff.mpr ⟨fit,beq_iff_eq.mpr tag⟩⟩
  intro survived
  have kept := (List.mem_filter.mp survived).2
  simp [covered] at kept

theorem attempt_parityBlocks (bs : List (Finset Nat × Bool)) (hB : ∀ p ∈ bs, p.1.Nonempty) :
    ∃ b, attempt (bs.flatMap fun p => CNF.parityOnEq p.1 p.2) = some b := by
  let f := bs.flatMap fun p => CNF.parityOnEq p.1 p.2
  have cleared : residue f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
    exact parityOnEq_row_covered f p.1 p.2 (hB p hp) (fun s hs => List.mem_flatMap.mpr ⟨p,hp,hs⟩) hit hr
  change ∃ b, attempt f = some b
  unfold attempt
  by_cases empty : f.any List.isEmpty = true
  · rw [ite_eq_left empty]
    exact ⟨false,rfl⟩
  · rw [ite_eq_right empty]
    by_cases reject : (!(XORSAT.solve (extract f))) = true
    · rw [ite_eq_left reject]
      exact ⟨false,rfl⟩
    · rw [ite_eq_right reject,cleared]
      exact ⟨true,rfl⟩

def block (ns : List Nat) (excluded : Bool) : CNF Nat :=
  (parityWords ns.length excluded).map (Constraint.forbidClause ns)

private def scope : List Nat := [17,2,105,31]

private def full : CNF Nat := block scope false

private def incomplete : CNF Nat := (full.drop 1 ++ full.drop 1).take full.length

/-- A repeated clause with a different literal order cannot fill a missing pattern. -/
theorem count_repeated_control : full.length = incomplete.length ∧
    complete (full.map List.reverse) scope false = true ∧
    complete (incomplete.map List.reverse) scope false = false := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem split_width_four_pair :
    attemptSplit (toThreeSAT full) = some true ∧
    attemptSplit (toThreeSAT (full ++ block scope true)) = some false ∧
    attemptSplit (toThreeSAT incomplete) = none := by
  decide

end CanonicalResidual.SemanticSupport.ParityCatalog
