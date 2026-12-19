import ResidualColourNeighbourhoodBoundaryNAENeutralWires
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL
open TwoTerminal (localRows)

set_option maxRecDepth 19500
set_option maxHeartbeats 5500000

def lines : List (List (Fin 7)) := [[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]

def template : Formula := lines.map (fun row => row.map (fun i => (i.val,true)))

def rowCheck (model : Fin 7 → Fin 3) (r : List (Fin 7)) : Bool :=
  r.all (fun v => model v == 0) || ((r.any (fun v => model v == 1)) && (r.any (fun v => model v == 2)))

theorem finite_force : ∀ model : Fin 7 → Fin 3,
    lines.all (rowCheck model) = true → (List.finRange 7).any (fun v => model v != 0) = true →
      model 0 ≠ 0 ∧ model 0 = model 1 ∧ model 0 = model 2 := by
  decide +kernel

def mark (h : List Nat) (a : Nat → Bool) (k : Fin 7) : Fin 3 :=
  if k.val ∈ h then if a k.val then 2 else 1 else 0

private theorem mark_nonzero {h : List Nat} {a : Nat → Bool} {k : Fin 7} :
    mark h a k ≠ 0 ↔ k.val ∈ h := by
  unfold mark
  by_cases used : k.val ∈ h <;> cases a k.val <;> simp [used]

private theorem mark_eq_of_kept {h : List Nat} {a : Nat → Bool} {k l : Fin 7}
    (first : k.val ∈ h) (second : l.val ∈ h) (eq : mark h a k = mark h a l) : a k.val = a l.val := by
  cases one : a k.val <;> cases two : a l.val <;> simp_all [mark]

private theorem certificate_marked {h : List Nat} {a : Nat → Bool} (cert : Supported template h a) :
    lines.all (rowCheck (mark h a)) = true := by
  apply List.all_eq_true.mpr
  intro r listed
  by_cases hit : ∃ k ∈ r, k.val ∈ h
  · obtain ⟨k,inR,inside⟩ := hit
    let q : Row := r.map (fun i => (i.val,true))
    have inQ : q ∈ template := List.mem_map_of_mem listed
    have touched : q ∈ localRows template h :=
      TwoTerminal.mem_local.mpr ⟨inQ,(k.val,true),List.mem_map_of_mem inR,inside⟩
    obtain ⟨⟨l,hl,lh,yes⟩,⟨p,hp,ph,no⟩⟩ := (mixed_pair_iff h a q).mp (cert q touched)
    obtain ⟨j,jr,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,ir,rfl⟩ := List.mem_map.mp hp
    have yes' : a j.val = true := by simpa [Literal.eval] using yes
    have no' : a i.val = false := by simpa [Literal.eval] using no
    have seesTrue : r.any (fun v => mark h a v == 2) = true :=
      List.any_eq_true.mpr ⟨j,jr,by simp [mark,lh,yes']⟩
    have seesFalse : r.any (fun v => mark h a v == 1) = true :=
      List.any_eq_true.mpr ⟨i,ir,by simp [mark,ph,no']⟩
    simp [rowCheck,seesTrue,seesFalse]
  · have blank : r.all (fun v => mark h a v == 0) = true := by
      apply List.all_eq_true.mpr
      intro k placed
      have absent : k.val ∉ h := fun supported => hit ⟨k,placed,supported⟩
      simp [mark,absent]
    simp [rowCheck,blank]

theorem forces_ports {h : List Nat} {a : Nat → Bool} (cert : Supported template h a)
    (seed : ∃ k : Fin 7, k.val ∈ h) :
    0 ∈ h ∧ 1 ∈ h ∧ 2 ∈ h ∧ a 0 = a 1 ∧ a 0 = a 2 := by
  obtain ⟨k,inside⟩ := seed
  have active : (List.finRange 7).any (fun v => mark h a v != 0) = true :=
    List.any_eq_true.mpr ⟨k,by simp,bne_iff_ne.mpr (mark_nonzero.mpr inside)⟩
  obtain ⟨root,first,second⟩ := finite_force (mark h a) (certificate_marked cert) active
  have h₀ : (0 : Fin 7).val ∈ h := mark_nonzero.mp root
  have h₁ : (1 : Fin 7).val ∈ h := mark_nonzero.mp (first ▸ root)
  have h₂ : (2 : Fin 7).val ∈ h := mark_nonzero.mp (second ▸ root)
  exact ⟨h₀,h₁,h₂,mark_eq_of_kept h₀ h₁ first,mark_eq_of_kept h₀ h₂ second⟩

def extend (b : Bool) (v : Nat) : Bool := if v < 3 then b else !b

theorem extend_exact (b : Bool) : template.evalNAE (extend b) = true := by
  cases b <;> decide +kernel

theorem template_exact : template.IsExactThreeDistinct :=
  (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem template_bounds {r : Row} (listed : r ∈ template) {l : Lit} (used : l ∈ r) : l.1 < 7 := by
  obtain ⟨names,_,rfl⟩ := List.mem_map.mp listed
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
  exact k.isLt

theorem template_linear : ∀ r ∈ template, ∀ q ∈ template, r ≠ q →
    ((r.map Prod.fst).toFinset ∩ (q.map Prod.fst).toFinset).card ≤ 1 := by
  unfold template lines
  decide +kernel

theorem template_one_port : ∀ r ∈ template, ((r.map Prod.fst).filter (fun x => decide (x < 3))).length = 1 := by
  unfold template lines
  decide +kernel

theorem template_model_ports {a : Nat → Bool} (model : template.evalNAE a = true) : a 0 = a 1 ∧ a 0 = a 2 := by
  let h := List.range 7
  have cert : Supported template h a := by
    intro r used
    have listed := (TwoTerminal.mem_local.mp used).1
    have same : RetainedBoundary.interior h r = r := by
      apply List.filter_eq_self.mpr
      intro l inRow
      exact List.contains_iff_mem.mpr (List.mem_range.mpr (template_bounds listed inRow))
    rw [same]
    exact (models_iff ..).mp model r listed
  exact (forces_ports cert ⟨0,by decide⟩).2.2.2

#print axioms finite_force
#print axioms forces_ports
#print axioms extend_exact
#print axioms template_model_ports
#print axioms template_linear
#print axioms template_one_port

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
