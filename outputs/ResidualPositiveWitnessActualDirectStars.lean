import ResidualPositiveWitnessDirectStarsNative
import ResidualPositiveWitnessActualUnresolved

/-! Every guarded image reaches the direct owner-table branch after component reduction. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open LinearEncoding (original)
open TwoTerminal.SignedIncidence.PositiveWitness (target_exact)
open TwoTerminal.SignedIncidence.PositiveWitness.DirectStars (ready ready_iff center_iff relay_iff select select_eval
  select_poly direct_saves_one_row_per_marked)
open ClosedComponentSqueeze.Provenance (mem_slice)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
  (bareLink core_slot)

set_option maxHeartbeats 1400000
attribute [local irreducible] residual raw encode

local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets

theorem ready_for_residual {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) :
    ready (residual g cap f,marked (residual g cap f)) = true := by
  obtain ⟨name,inj,back,shown⟩ := raw_presented_with_readback g valid
  have recovers (v : Nat) (live : v ∈ (encode g f).vars) : decodeName g f (name v) = v := (back v live).2
  let F := residual g cap f
  apply ready_iff.mpr
  intro r hr
  rcases residual_row_from_source valid fits inj shown hr with rfl | ⟨p,hp,form⟩ | ⟨s,hs,form⟩
  · exact .inl (fun _ h => (List.not_mem_nil h).elim)
  · by_cases nil : r = []
    · exact .inl (fun _ h => (List.not_mem_nil (nil ▸ h)).elim)
    · refine .inr (.inl (center_iff.mpr ⟨nil,?_⟩))
      intro l hl
      have alive : l.1 ∈ F.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
      obtain ⟨before,old,rfl⟩ := List.mem_map.mp (mem_slice.mp (form.mem_iff.mp hl)).1
      obtain ⟨j,hj,rfl⟩ := core_slot old
      exact ⟨rfl,(selected_are_live_copies valid fits inj shown recovers).mpr
        ⟨(p,j),site_mem.mpr ⟨hp,hj⟩,rfl,alive⟩⟩
  · have marker : (name (copy s),false) ∈ r := form.mem_iff.mpr List.mem_cons_self
    have alive : name (copy s) ∈ F.vars := CNF.mem_vars.mpr ⟨r,hr,false,marker⟩
    exact .inr (.inr (relay_iff.mpr
      ⟨name (copy s),(name (original (reads s).1),(reads s).2),form,
        (selected_are_live_copies valid fits inj shown recovers).mpr ⟨s,hs,rfl,alive⟩,
        source_name_unselected valid fits inj shown recovers _⟩))

def directHardResidual (g : Gadget) (f : CNF Nat) : CNF Nat := select (hardResidual g f)

theorem hard_residual_uses_table (g : Gadget) (f : CNF Nat) :
    directHardResidual g f = TwoTerminal.SignedIncidence.PositiveWitness.DirectStars.direct
      (hardResidual g f,marked (hardResidual g f)) := by
  have branch := ready_for_residual (g := g) (cap := g.formula.numVars) (Barrier.source_shape f).1 le_rfl
  change ready (hardResidual g f,marked (hardResidual g f)) = true at branch
  rw [directHardResidual,select,ite_eq_left branch]

theorem hard_table_agrees (g : Gadget) (f : CNF Nat) (a : Nat → Bool) :
    (directHardResidual g f).eval a = (projectedHardResidual g f).eval a :=
  select_eval _ a

theorem hard_table_exact (g : Gadget) (f : CNF Nat) : (directHardResidual g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (exists_congr (fun a => by rw [hard_table_agrees g f a])).trans (projected_hard_exact g f)

theorem hard_table_poly (g : Gadget) : ComputableInPolyTime (directHardResidual g) encCNF encCNF :=
  select_poly.comp (hard_residual_poly g)

theorem hard_table_row_count (g : Gadget) (f : CNF Nat) :
    (directHardResidual g f).length + (marked (hardResidual g f)).length = (hardResidual g f).length := by
  rw [hard_residual_uses_table]
  have branch := ready_for_residual (g := g) (cap := g.formula.numVars) (Barrier.source_shape f).1 le_rfl
  have once : (hardResidual g f).Nodup := by
    unfold hardResidual residual ClosedComponentSqueeze.Provenance.Repeated.prepared
    exact (List.nodup_dedup _).sublist (PureSweep.prepare_sublist _)
  have keys : (marked (hardResidual g f)).Nodup :=
    ((CNF.nodup_distinctVars _).filter _).filter _
  exact direct_saves_one_row_per_marked (fun _ h => (target_exact.mp h).1) branch once keys

theorem hard_table_strict (g : Gadget) (f : CNF Nat) (someMarked : marked (hardResidual g f) ≠ []) :
    (directHardResidual g f).length < (hardResidual g f).length := by
  have nonzero := List.length_pos_of_ne_nil someMarked
  have rows := hard_table_row_count g f
  omega

theorem unresolved_table_strict {g : Gadget} {f : CNF Nat} (unresolved : hardCoveringResult g f = none) :
    (directHardResidual g f).length < (hardResidual g f).length := by
  obtain ⟨r,hr,wide⟩ := (unresolved_terminal_shape unresolved).2.1
  have hasLiteral : r ≠ [] := by intro nil; simp [nil] at wide
  obtain ⟨l,found⟩ := List.exists_mem_of_ne_nil r hasLiteral
  obtain ⟨q,hq,atSource⟩ := projected_literal_origin hr found
  have valid := (Barrier.source_shape f).1
  obtain ⟨_,inj,back,shown⟩ := raw_presented_with_readback g valid
  obtain ⟨v,_,chosen⟩ := nonempty_touches_marked (cap := g.formula.numVars) valid le_rfl inj shown
    (fun v hv => (back v hv).2) hq (List.ne_nil_of_mem atSource)
  exact hard_table_strict g f (List.ne_nil_of_mem chosen)

attribute [local irreducible] directHardResidual hardCoveringResult in
theorem P_eq_NP_of_unresolved_table_solver (g : Gadget) (ask : CNF Nat → Bool)
    (runtime : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f,hardCoveringResult g f = none →
      (ask (directHardResidual g f) = true ↔ (directHardResidual g f).Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let close (f : CNF Nat) := (hardCoveringResult g f).getD (ask (directHardResidual g f))
  have native : ComputableInPolyTime close encCNF encBool :=
    optionGetDWithInput (hard_covering_result_poly g) (runtime.comp (hard_table_poly g))
  have solves : EUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨close,native,?_⟩
    intro f
    cases answer : hardCoveringResult g f with
    | none => simpa only [close,answer,Option.getD_none] using
        ((correct f answer).trans (hard_table_exact g f)).symm
    | some b => simpa only [close,answer,Option.getD_some] using (hard_covering_result_exact answer).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P solves enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars

open Cslib.Logic.PL

private def agreement : CNF Nat :=
  [[(4,true),(5,true),(6,true)],[(4,false),(0,false)],[(1,false),(5,false)],[(6,false),(2,false)]]

private def disagreement : CNF Nat :=
  [[(4,true),(5,true),(6,true)],[(0,true),(4,false)],[(5,false),(1,true)],[(2,true),(6,false)]]

private def external_in_center : CNF Nat :=
  [[(4,true),(5,true),(6,true)],[(4,false),(0,false)],[(1,false),(5,false)]]

theorem same_markers_opposite_exterior_bits :
    targets agreement = [4,5,6] ∧ targets disagreement = [4,5,6] ∧
      ready (agreement,targets agreement) = true ∧ ready (disagreement,targets disagreement) = true ∧
      (select agreement).length = 1 ∧ (select disagreement).length = 1 ∧
      (select agreement).eval (fun _ => false) = true ∧
      (select disagreement).eval (fun _ => false) = false := by decide +kernel

theorem mixed_center_uses_generic_projection :
    ready (external_in_center,targets external_in_center) = false ∧
      select external_in_center = PositiveWitness.project external_in_center := by
  have fails : ready (external_in_center,targets external_in_center) = false := by decide
  exact ⟨fails,by simp only [select,fails,Bool.false_eq_true,ite_false]⟩

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars
