import ResidualColourNeighbourhoodBoundaryNAEFanoAttachmentHardness
import ResidualBinaryTorsoArticulationNative
import ResidualClosedComponentWords

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open CanonicalResidual.BinaryTorsoPath.Articulation
  (Query regions region_excludes region_closed regions_agree)

set_option maxRecDepth 19500
set_option maxHeartbeats 4900000

theorem either_root_value {f : Formula} (possible : f.NAESatisfiable) (root : Nat) (b : Bool) :
    ∃ a : Nat → Bool, f.evalNAE a = true ∧ a root = b := by
  obtain ⟨a,models⟩ := possible
  by_cases same : a root = b
  · exact ⟨a,models,same⟩
  · refine ⟨fun x => !(a x),by simpa using models,?_⟩
    cases rootValue : a root <;> cases b <;> simp_all

theorem arm_subset (q : Query) (s : Names) : localRows q.1 s ⊆ q.1 :=
  fun _ row => (mem_local.mp row).1

theorem arm_names {q : Query} {s : Names} (listed : s ∈ regions q) {v : Nat}
    (live : v ∈ (localRows q.1 s).vars) : v = q.2 ∨ v ∈ s := by
  by_cases atRoot : v = q.2
  · exact .inl atRoot
  · obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
    exact .inr (region_closed listed used hit atRoot)

theorem arm_sat_of_source {q : Query} {s : Names} (model : q.1.NAESatisfiable) :
    (localRows q.1 s).NAESatisfiable := by
  obtain ⟨a,yes⟩ := model
  exact ⟨a,(models_iff ..).mpr (fun _ used => (models_iff ..).mp yes _ (arm_subset q s used))⟩

theorem remove_arms_exact (q : Query) (chosen : List Names) (regionsUsed : chosen ⊆ regions q) (a : Nat → Bool) :
    (outsideRows q.1 chosen.flatten).evalNAE a = true ∧
      (∀ s ∈ chosen, (localRows q.1 s).NAESatisfiable) ↔
        ∃ b : Nat → Bool, (∀ x ∉ chosen.flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  classical
  let located (x : Nat) := ∃ s ∈ chosen, x ∈ s
  have location (x : Nat) : located x ↔ x ∈ chosen.flatten := List.mem_flatten.symm
  have outsideRoot : q.2 ∉ chosen.flatten := by
    intro selected
    obtain ⟨s,used,hit⟩ := (location _).mpr selected
    exact region_excludes (regionsUsed used) hit
  constructor
  · rintro ⟨outside,answers⟩
    have possible (s : Names) (inside : s ∈ chosen) :
        ∃ b : Nat → Bool, (localRows q.1 s).evalNAE b = true ∧ b q.2 = a q.2 :=
      either_root_value (answers s inside) q.2 (a q.2)
    let localModel (s : Names) (hs : s ∈ chosen) : Nat → Bool := (possible s hs).choose
    let result (x : Nat) : Bool :=
      if h : located x then localModel h.choose h.choose_spec.1 x else a x
    have unchanged (x : Nat) (away : x ∉ chosen.flatten) : result x = a x :=
      dite_eq_right (fun h => away ((location _).mp h))
    have chosenModel (s : Names) (hs : s ∈ chosen) {x : Nat} (hx : x ∈ s) :
        result x = localModel s hs x := by
      have found : located x := ⟨s,hs,hx⟩
      have equal : found.choose = s := regions_agree
        (regionsUsed found.choose_spec.1) (regionsUsed hs) found.choose_spec.2 hx
      change (if h : located x then localModel h.choose h.choose_spec.1 x else a x) = _
      rw [dite_eq_left found]
      simp only [equal]
    refine ⟨result,unchanged,(models_iff ..).mpr ?_⟩
    intro r used
    by_cases touched : ∃ l ∈ r,l.1 ∈ chosen.flatten
    · obtain ⟨l,hl,inRemoved⟩ := touched
      obtain ⟨s,hs,internal⟩ := (location _).mpr inRemoved
      have here : r ∈ localRows q.1 s := mem_local.mpr ⟨used,l,hl,internal⟩
      have same {lit : Lit} (inside : lit ∈ r) : result lit.1 = localModel s hs lit.1 := by
        rcases arm_names (regionsUsed hs) (CNF.mem_vars.mpr ⟨r,here,lit.2,inside⟩) with root | private'
        · rw [root,unchanged _ outsideRoot]
          exact ((possible s hs).choose_spec.2).symm
        · exact chosenModel s hs private'
      have one : r.eval result = r.eval (localModel s hs) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        exact ⟨fun ⟨x,h,p⟩ => ⟨x,h,(same h).symm.trans p⟩,fun ⟨x,h,p⟩ => ⟨x,h,(same h).trans p⟩⟩
      have other : r.eval (fun x => !result x) = r.eval (fun x => !localModel s hs x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        exact ⟨fun ⟨x,h,p⟩ => ⟨x,h,(congrArg Bool.not (same h)).symm.trans p⟩,
          fun ⟨x,h,p⟩ => ⟨x,h,(congrArg Bool.not (same h)).trans p⟩⟩
      have model := (models_iff ..).mp (possible s hs).choose_spec.1 r here
      exact ⟨one.trans model.1,other.trans model.2⟩
    · have stays : r ∈ outsideRows q.1 chosen.flatten :=
        mem_outside.mpr ⟨used,fun l hl live => touched ⟨l,hl,live⟩⟩
      have residual : (outsideRows q.1 chosen.flatten).evalNAE result = true := by
        refine (CNF.evalNAE_congr (fun x hit => ?_)).trans outside
        obtain ⟨k,inResidual,b,lit⟩ := CNF.mem_vars.mp hit
        exact unchanged x ((mem_outside.mp inResidual).2 (x,b) lit)
      exact (models_iff ..).mp residual r stays
  · rintro ⟨b,unchanged,model⟩
    have frame : (outsideRows q.1 chosen.flatten).evalNAE b = (outsideRows q.1 chosen.flatten).evalNAE a := by
      apply CNF.evalNAE_congr
      intro x used
      obtain ⟨r,inResidual,bit,lit⟩ := CNF.mem_vars.mp used
      exact unchanged x ((mem_outside.mp inResidual).2 (x,bit) lit)
    have grows : (outsideRows q.1 chosen.flatten).evalNAE b = true :=
      (models_iff ..).mpr (fun r used => (models_iff ..).mp model r (mem_outside.mp used).1)
    exact ⟨frame.symm.trans grows,fun _ _ => arm_sat_of_source ⟨b,model⟩⟩

theorem remove_sat_arms (q : Query) (chosen : List Names) (regionsUsed : chosen ⊆ regions q)
    (decided : ∀ s ∈ chosen, (localRows q.1 s).NAESatisfiable) :
    (outsideRows q.1 chosen.flatten).NAESatisfiable ↔ q.1.NAESatisfiable := by
  constructor
  · rintro ⟨a,residual⟩
    obtain ⟨b,_,model⟩ := (remove_arms_exact q chosen regionsUsed a).mp ⟨residual,decided⟩
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    exact ⟨b,((remove_arms_exact q chosen regionsUsed b).mpr ⟨b,fun _ _ => rfl,model⟩).1⟩

#print axioms either_root_value
#print axioms arm_names
#print axioms remove_arms_exact
#print axioms remove_sat_arms

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary
