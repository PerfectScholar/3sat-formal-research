import ResidualGuardedLayerBankBranchPortTernary
import ResidualGuardedLayerBankBranchPortSolve

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary

open Cslib.Logic.PL Cslib.Complexity DistinctSupports

set_option maxHeartbeats 1550000

def panel (f : CNF Nat) : Request := (Bank.encode f,f.distinctVars)

def summaries (f : CNF Nat) : List Table := (interfaces (panel f)).map table3
def vetoRows (ts : List Table) : CNF Nat := ts.flatMap (fun t => (upper t).dedup)

theorem panel_scopes (f : CNF Nat) : scopes (panel f).1 = f := by
  simp [panel,scopes,Bank.encode,List.map_map,Function.comp_def,singleton_flat]

private theorem support_all {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) : eraseRow f.distinctVars r = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l found
  have inside : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,found⟩)
  simp [inside]

theorem no_private (f : CNF Nat) : blocks (panel f) = [] := by
  have none : (layout (panel f)).distinctVars = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    obtain ⟨r,whereAt,sign,found⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    obtain ⟨old,original,rfl⟩ := List.mem_map.mp whereAt
    rw [panel_scopes] at original
    rw [show eraseRow (panel f).2 old = [] from support_all original] at found
    exact List.not_mem_nil found
  have count := (ClosedComponentSqueeze.components_count (layout (panel f))).2
  rw [← CNF.length_distinctVars,none] at count
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)

theorem row_nodup {f : CNF Nat} (shape : DistinctThree f) {r : Clause Nat} (used : r ∈ f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨width,cardinality⟩ := shape.1 r used
  apply Twin.BinaryConsequences.nodup_of_full_card
  rw [List.length_map]
  exact cardinality.trans width.symm

private theorem factor_actual {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (distinct : (r.map Prod.fst).Nodup) :
    (planAtom (singletonPlan r),ports (planAtom (singletonPlan r),(panel f).2)) = factor r := by
  congr 1
  have scope : scopes (planAtom (singletonPlan r)) = [r] := by simp [scopes,planAtom,singleton_flat]
  have labels : CNF.distinctVars ([r] : CNF Nat) = r.map Prod.fst := by
    let ns := r.map Prod.fst
    have sub : (selectDistinct ns (List.replicate ns.length true)).Sublist ns := by
      unfold selectDistinct
      conv_rhs => rw [← List.zipIdx_map_fst 0 ns]
      exact List.filter_sublist.map Prod.fst
    have eq := sub.eq_of_length ((length_selectDistinct_replicate ns).trans (List.toFinset_card_of_nodup distinct))
    simpa [CNF.distinctVars,CNF.vars,ns] using eq
  change ((scopes (planAtom (singletonPlan r))).distinctVars.filter f.distinctVars.contains) = r.map Prod.fst
  rw [scope,labels]
  apply List.filter_eq_self.mpr
  intro v seen
  obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp seen
  exact List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,inRow⟩))

theorem panel_interfaces_of_rows {f : CNF Nat} (distinct : ∀ r ∈ f,(r.map Prod.fst).Nodup) :
    interfaces (panel f) = f.map factor := by
  have ext : pureExt (panel f) = [] := rfl
  have plans : purePlans (panel f) = f.map singletonPlan := by
    apply List.filter_eq_self.mpr
    intro p seen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    change (eraseRow f.distinctVars (singletonPlan r).flatten).isEmpty = true
    rw [singleton_flat,support_all used]
    rfl
  simp only [interfaces,pieces,no_private,ext,plans,List.map_nil,List.nil_append,List.map_map]
  exact List.map_congr_left (fun r used => factor_actual used (distinct r used))

theorem panel_interfaces {f : CNF Nat} (shape : DistinctThree f) :
    interfaces (panel f) = f.map factor :=
  panel_interfaces_of_rows (fun _ used => row_nodup shape used)

theorem triplets_ready {f : CNF Nat} (shape : DistinctThree f) :
    ∀ q ∈ interfaces (panel f),q.2.length = 3 ∧ (table3 q).length = 8 ∧ ∀ row ∈ table3 q,row.2.isSome = true := by
  intro q found
  rw [panel_interfaces shape] at found
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp found
  have width := (shape.1 r used).1
  exact ⟨by simp [factor,width],table3_size width,table3_decided (row_nodup shape used)⟩

theorem panel_ineligible {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) :
    eligible (interfaces (panel f)) = false := by
  obtain ⟨r,found⟩ := List.exists_mem_of_ne_nil f nonempty
  have present : factor r ∈ interfaces (panel f) := by rw [panel_interfaces shape]; exact List.mem_map_of_mem found
  apply Bool.eq_false_iff.mpr
  intro yes
  have tooSmall := (eligible_exact _).mp yes _ present
  have three := (triplets_ready shape _ present).1
  omega

theorem recovers_source_of_rows {f : CNF Nat}
    (rows : ∀ r ∈ f,r.length ≤ 3 ∧ (r.map Prod.fst).Nodup) :
    vetoRows (summaries f) = f := by
  simp only [vetoRows,summaries,panel_interfaces_of_rows (fun r used => (rows r used).2),
    List.map_map,List.flatMap_map,Function.comp_apply]
  calc
    _ = f.flatMap (fun r => [r]) := by
      apply List.flatMap_congr
      intro r used
      exact one_ternary_veto (rows r used).1 (rows r used).2
    _ = f := by simp

theorem recovers_source {f : CNF Nat} (shape : DistinctThree f) :
    vetoRows (summaries f) = f :=
  recovers_source_of_rows (fun r used => ⟨Nat.le_of_eq (shape.1 r used).1,row_nodup shape used⟩)

abbrev TableImage := {ts : List Table // ∃ f,DistinctThree f ∧ ts = summaries f}
def VetoSAT : Set TableImage := {ts | (vetoRows ts.1).Satisfiable}

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary
