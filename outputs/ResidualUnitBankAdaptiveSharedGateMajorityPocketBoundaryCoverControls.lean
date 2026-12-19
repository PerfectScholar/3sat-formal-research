import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCover

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth ProjectionWidth.RelativeBorder

set_option maxHeartbeats 2300000
set_option maxRecDepth 4800

def background : CNF Nat :=
  [[(0,false),(1,false)],
   [(2,false),(0,false)],[(2,false),(1,false)],
   [(3,false),(1,true)],[(3,false),(0,false)],[(4,false),(1,true)],[(4,false),(0,false)],
   [(5,false),(0,true)],[(5,false),(1,false)],[(6,false),(0,true)],[(6,false),(1,false)]]

def changedBackground : CNF Nat :=
  [[(0,false),(1,false)],
   [(2,false),(0,true)],[(2,false),(1,false)],
   [(3,false),(1,true)],[(3,false),(0,false)],[(4,false),(1,true)],[(4,false),(0,false)],
   [(5,false),(0,true)],[(5,false),(1,false)],[(6,false),(0,true)],[(6,false),(1,false)]]

def wide : Clause Nat := [(2,true),(3,true),(4,true),(5,true),(6,true)]
def source : CNF Nat := background ++ [wide]
def changed : CNF Nat := changedBackground ++ [wide]
def raw : CNF Nat := background ++ [[(2,true),(3,true),(8,true)],[(8,false),(4,true),(9,true)],[(9,false),(5,true),(6,true)]]
def ports : List Nat := [0,1,2,3,4,5,6]

def smallPacket : CNF Nat := [[(0,true),(1,true),(2,true)],[(1,false),(3,true),(4,true)],[(0,false),(5,true),(6,true)]]

theorem collapse_from_raw : SparseClosure.close (ports,raw) = source := by decide +kernel

theorem previous_selector_declines : (BoundarySelector.pick (BoundarySelector.views source,wide)).isNone = true := by
  decide +kernel

theorem small_packet_refutes : ClauseRefutation.refutes (background ++ smallPacket) (pins wide) = true := by
  decide +kernel

theorem small_packet_in_catalogue : smallPacket ⊆ useful (prepare source).oracle (prepare source).pool wide := by
  intro r used
  simp only [smallPacket,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  all_goals
    apply List.mem_filter.mpr
    constructor
    · exact (catalogue_exact ..).mpr (by decide +kernel)
    · decide +kernel

theorem actual_certificate : certify (prepare source,wide) = true := by
  refine certificate_from_subset (p := (prepare source,wide)) (s := smallPacket) small_packet_in_catalogue ?_
  have same : (prepare source).binary = background := by decide +kernel
  rw [same]
  exact small_packet_refutes

theorem actual_rewrite_restores_ternary : ∀ r ∈ rewrite (SparseClosure.close (ports,raw)),r.length ≤ 3 := by
  rw [collapse_from_raw]
  intro d used
  obtain ⟨r,hr,hd⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp hr with old | recent
  · have small (s : Clause Nat) (h : s ∈ background) : s.length ≤ 3 := by
      have yes : ∀ u ∈ background,u.length ≤ 3 := by decide +kernel
      exact yes _ h
    have eq : d = r := by simpa [replace,small r old] using hd
    exact eq ▸ small r old
  · obtain rfl := List.mem_singleton.mp recent
    exact replace_width source wide actual_certificate d hd

private def excluded (v : Nat) : Bool := v == 0
private def admitted (i : Fin 4) (v : Nat) : Bool :=
  if i.val = 3 then v == 1 || v == 3 else v == 0 || v == (if i.val = 2 then 2 else 5 + i.val)

private theorem disjoint_changes (i j : Fin 4) (v : Nat) (apart : i ≠ j)
    (hit : admitted i v ≠ excluded v) : admitted j v = excluded v := by
  by_cases small : v < 7
  · interval_cases v <;> revert i j <;> decide +kernel
  · have h₀ : v ≠ 0 := by omega
    have h₁ : v ≠ 1 := by omega
    have h₂ : v ≠ 2 := by omega
    have h₃ : v ≠ 3 := by omega
    have h₅ : v ≠ 5 := by omega
    have h₆ : v ≠ 6 := by omega
    fin_cases j <;> simp [admitted,excluded,beq_eq_false_iff_ne.mpr h₀,
      beq_eq_false_iff_ne.mpr h₁,beq_eq_false_iff_ne.mpr h₂,beq_eq_false_iff_ne.mpr h₃,
      beq_eq_false_iff_ne.mpr h₅,beq_eq_false_iff_ne.mpr h₆]

theorem changed_needs_four (g : CNF Nat) (same : ∀ a : Nat → Bool,g.eval a = changed.eval a) :
    ∃ r ∈ g,4 ≤ r.length := by
  classical
  have no : ¬ g.eval excluded = true := by rw [same]; decide +kernel
  simp only [CNF.eval_eq_true_iff,not_forall] at no
  obtain ⟨r,used,norow⟩ := no
  have good (i : Fin 4) : changed.eval (admitted i) = true := by revert i; decide +kernel
  have witness (i : Fin 4) : ∃ l ∈ r,admitted i l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ((same _).trans (good i)) r used)
  let choose (i : Fin 4) : ↥r.toFinset := ⟨(witness i).choose,List.mem_toFinset.mpr (witness i).choose_spec.1⟩
  have flips (i : Fin 4) : admitted i (choose i).val.1 ≠ excluded (choose i).val.1 := by
    intro already
    exact norow ((Clause.eval_eq_true_iff ..).mpr ⟨_,(witness i).choose_spec.1,already.symm.trans (witness i).choose_spec.2⟩)
  have unique : Function.Injective choose := by
    intro i j sameLit
    by_contra apart
    have sameName := congrArg (fun l : ↥r.toFinset => l.val.1) sameLit
    apply flips j
    rw [← sameName]
    exact disjoint_changes i j _ apart (flips i)
  have count := Fintype.card_le_of_injective choose unique
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  exact ⟨r,used,count.trans (List.toFinset_card_le r)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Controls
