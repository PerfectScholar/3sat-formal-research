import ResidualPortedCubeBoundary

namespace CanonicalResidual.PortedCube

open Cslib.Logic.PL
open PortedLinearPadding (home address block_mem block_var private_owner)
open SemanticSupport
open TwoTerminal (Names Closed localRows outsideRows mem_local mem_outside)

private def privateNames (root : Nat) : Names :=
  ((List.range 27).filter (· != 0)).map (address 32 root)

private theorem mem_private {root v : Nat} :
    v ∈ privateNames root ↔ ∃ k < 27, k ≠ 0 ∧ address 32 root k = v := by
  simp [privateNames,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

private theorem count (root : Nat) : (privateNames root).length = 26 := by
  rw [privateNames,List.length_map]
  decide +kernel

private theorem off_root (root : Nat) : address 32 root 0 ∉ privateNames root := by
  intro bad
  obtain ⟨k,_,off,same⟩ := mem_private.mp bad
  exact off (Nat.add_left_cancel same)

private theorem owner {f : CNF Nat} {root : Nat} {r : Clause Nat}
    (h : r ∈ localRows (pad f) (privateNames root)) :
    ∃ q ∈ table, r = q.relabel (address 32 root) := by
  obtain ⟨listed,⟨v,b⟩,hl,used⟩ := mem_local.mp h
  obtain ⟨k,hk,apart,rfl⟩ := mem_private.mp used
  exact private_owner template (table_live hk) apart listed hl

private theorem closed {f : CNF Nat} (root : Nat) :
    Closed (pad f) (address 32 root 0,address 32 root 0) (privateNames root) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := owner hr
  obtain ⟨⟨v,b⟩,original,rfl⟩ := List.mem_map.mp hl
  by_cases zero : v = 0
  · exact Or.inr (Or.inl (by simp [zero]))
  · have present : v ∈ table.vars := CNF.mem_vars.mpr ⟨q,hq,b,original⟩
    exact Or.inl (mem_private.mpr ⟨v,table_range present,zero,rfl⟩)

private theorem neutral {f : CNF Nat} (root : Nat) :
    NeutralFlood.Neutral (pad f) (privateNames root) := by
  intro a
  let w (x : Nat) := if x ∈ privateNames root then model (a (address 32 root 0)) (x%32) else a x
  refine ⟨w,fun v hv => by simp [w,hv],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  have agree (k : Nat) (hk : k ∈ table.vars) :
      (w ∘ address 32 root) k = model (a (address 32 root 0)) k := by
    by_cases zero : k = 0
    · subst k
      simp [w,off_root,root_phase]
    · have on : address 32 root k ∈ privateNames root :=
        mem_private.mpr ⟨k,table_range hk,zero,rfl⟩
      have rem := (PortedLinearPadding.decode template.positive root (template.range k hk)).2
      simp [w,on,rem]
  have modelHolds : table.eval (w ∘ address 32 root) = true :=
    (CNF.eval_congr agree).trans (phase_model _)
  intro r hr
  obtain ⟨q,hq,rfl⟩ := owner hr
  rw [Clause.eval_relabel]
  exact (CNF.eval_eq_true_iff ..).mp modelHolds q hq

theorem private_removed_at_26 {f : CNF Nat} {root k : Nat} (hv : root ∈ f.distinctVars)
    (hk : k < 27) (nonzero : k ≠ 0) : address 32 root k ∈ NeutralFlood.removed 26 (pad f) := by
  have seed : address 32 root k ∈ privateNames root := mem_private.mpr ⟨k,hk,nonzero,rfl⟩
  have active : privateNames root ⊆ (pad f).distinctVars := by
    intro v hv'
    obtain ⟨j,hj,_,rfl⟩ := mem_private.mp hv'
    exact CNF.mem_distinctVars.mpr (block_var hv (table_live hj))
  have port : address 32 root 0 ∈ (pad f).distinctVars :=
    CNF.mem_distinctVars.mpr (block_var hv (table_live (by decide)))
  exact NeutralFlood.removed_contains port active
    ⟨List.ne_nil_of_mem seed,off_root root,(count root).le,closed root⟩ (neutral root) seed

theorem threshold_restrict_source (f : CNF Nat) :
    NeutralFlood.prepare 26 (pad f) =
      outsideRows (f.relabel (home 32)) (NeutralFlood.removed 26 (pad f)) := by
  have checked : table.all (fun q => q.any (fun l => l.1 != 0)) = true := by decide +kernel
  have gone : outsideRows (f.distinctVars.flatMap (PortedLinearPadding.block 32 table))
      (NeutralFlood.removed 26 (pad f)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨attached,off⟩ := mem_outside.mp hr
    obtain ⟨root,hroot,inBlock⟩ := List.mem_flatMap.mp attached
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inBlock
    obtain ⟨l,hl,offRoot⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked q hq)
    have bound : l.1 < 27 := table_range (CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa only [Prod.eta] using hl⟩)
    have ne : l.1 ≠ 0 := by simpa using offRoot
    exact (off (address 32 root l.1,l.2) (List.mem_map_of_mem (f := Prod.map _ id) hl)
      (private_removed_at_26 hroot bound ne)).elim
  change outsideRows (f.relabel (home 32) ++
    f.distinctVars.flatMap (PortedLinearPadding.block 32 table)) (NeutralFlood.removed 26 (pad f)) = _
  simp only [outsideRows,List.filter_append] at gone ⊢
  rw [gone,List.append_nil]

theorem removes_all_blocks_at_26 (f : CNF Nat) :
    NeutralFlood.prepare 26 (pad f) ⊆ f.relabel (home 32) := by
  rw [threshold_restrict_source]
  exact fun _ hr => (mem_outside.mp hr).1

theorem removed_count_at_26 (f : CNF Nat) :
    (NeutralFlood.prepare 26 (pad f)).length + 36 * f.numVars ≤ (pad f).length := by
  rw [threshold_restrict_source,clause_count]
  have remaining : (outsideRows (f.relabel (home 32)) (NeutralFlood.removed 26 (pad f))).Sublist
      (f.relabel (home 32)) := List.filter_sublist
  exact Nat.add_le_add_right (by simpa [CNF.relabel] using remaining.length_le) _

end CanonicalResidual.PortedCube
