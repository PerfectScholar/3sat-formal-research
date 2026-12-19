import ResidualBinaryFrameSelectorChoices

/-! The actual projected image retains the full difficulty of three-CNF. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.AffineDenialFusion (encQuery)
open PhaseJoin.AffinePropagationBarrier (admissible admissible_iff admissible_poly encode_poly sat_iff widths_and_live
  encode_disjoint board_satisfiable asCNF asCNF_poly asCNF_exact asCNF_width)

private def oppositeUnits : CNF Nat := [[(0,true)],[(0,false)]]

private theorem oppositeUnits_unsat : ¬ oppositeUnits.Satisfiable := by
  rintro ⟨a,h⟩
  cases x : a 0 <;> simp [oppositeUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval,x] at h

def legalize (f : CNF Nat) : CNF Nat := if admissible f then f else oppositeUnits

theorem legalize_poly : ComputableInPolyTime legalize encCNF encCNF :=
  admissible_poly.ite id' (const oppositeUnits)

theorem legalize_valid (f : CNF Nat) : ∀ c ∈ legalize f, 0 < c.length ∧ c.length ≤ 3 := by
  by_cases h : admissible f = true
  · simpa only [legalize,ite_eq_left h] using (admissible_iff f).mp h
  · rw [legalize,ite_eq_right h]
    exact (admissible_iff _).mp (by decide)

theorem legalize_exact (f : CNF Nat) : (legalize f).Satisfiable ↔ f ∈ ThreeSAT := by
  by_cases h : admissible f = true
  · rw [legalize,ite_eq_left h]
    change f.Satisfiable ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
    exact (and_iff_right (fun c hc => ((admissible_iff f).mp h c hc).2)).symm
  · rw [legalize,ite_eq_right h]
    have notThree : f ∉ ThreeSAT := by
      rintro ⟨short,⟨a,model⟩⟩
      apply h
      apply (admissible_iff f).mpr
      intro c hc
      refine ⟨?_,short c hc⟩
      cases c with
      | nil => have bad := (CNF.eval_eq_true_iff ..).mp model [] hc; simp at bad
      | cons => simp
    exact iff_of_false oppositeUnits_unsat notThree

def residual (f : CNF Nat) : State := trim (selectorState (legalize f))

theorem residual_poly : ComputableInPolyTime residual encCNF encQuery :=
  ComputableInPolyTime.comp (encIn := encCNF) (encMid := encQuery) (encOut := encQuery)
    (f := trim) (g := fun f => selectorState (legalize f)) trim_poly (encode_poly.comp legalize_poly)

theorem residual_exact (f : CNF Nat) : Satisfiable (residual f) ↔ f ∈ ThreeSAT :=
  (trim_sat (frame_width (legalize f))).trans ((sat_iff _ (legalize_valid f)).trans (legalize_exact f))

def InImage (s : State) : Prop := ∃ f : CNF Nat, s = residual f

abbrev Image := {s : State // InImage s}

theorem image_shape (s : Image) :
    (∀ e ∈ s.1.1, e.vars.length = 3 ∧ e.rhs = true) ∧
    s.1.1.Pairwise (fun e d => ∀ v ∈ e.vars, v ∉ d.vars) ∧
    (∀ c ∈ s.1.2, ∃ x y : Nat, x ≠ y ∧ c = [(x,false),(y,false)]) := by
  obtain ⟨⟨es,f⟩,⟨source,eq⟩⟩ := s
  change (es,f) = residual source at eq
  cases eq
  refine ⟨?_,encode_disjoint _,?_⟩
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,rfl⟩
  · intro c hc
    obtain ⟨x,y,edge,shape⟩ := (trim_row_iff _ c).mp hc
    exact ⟨x,y,fun eq => edge_irrefl _ _ (eq ▸ edge),shape⟩

theorem image_parts_live (s : Image) : XORSAT.Satisfiable s.1.1 ∧ s.1.2.Satisfiable := by
  constructor
  · obtain ⟨s,⟨f,rfl⟩⟩ := s
    exact board_satisfiable (legalize f)
  · refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨x,y,_,rfl⟩ := (image_shape s).2.2 c hc
    rfl

def encImage : Image ↪ List Bool := (Function.Embedding.subtype _).trans encQuery

def imageSAT : Set Image := {s | Satisfiable s.1}

def toImage (f : CNF Nat) : Image := ⟨residual f,⟨f,rfl⟩⟩

theorem toImage_poly : ComputableInPolyTime toImage encCNF encImage :=
  residual_poly.of_enc_eq (fun _ => rfl)

theorem image_reduction : PolyTimeReducible encCNF encImage ThreeSAT imageSAT :=
  ⟨toImage,toImage_poly,fun f => (residual_exact f).symm⟩

theorem image_complete : NPComplete encImage imageSAT := by
  have read : ComputableInPolyTime (fun s : Image => s.1) encImage encQuery := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encQuery)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible encImage encCNF imageSAT ThreeSAT := by
    refine ⟨fun s => asCNF s.1,asCNF_poly.comp read,fun s => ?_⟩
    obtain ⟨eqs,_,clauses⟩ := image_shape s
    have short (e) (he : e ∈ s.1.1) : e.vars.length ≤ 3 := (eqs e he).1.le
    have width (c) (hc : c ∈ s.1.2) : c.length ≤ 3 := by
      obtain ⟨x,y,_,rfl⟩ := clauses c hc
      change 2 ≤ 3
      decide
    have exact' : (asCNF s.1).Satisfiable ↔ Satisfiable s.1 :=
      exists_congr (asCNF_exact s.1 short)
    change Satisfiable s.1 ↔ (∀ c ∈ asCNF s.1, c.length ≤ 3) ∧ (asCNF s.1).Satisfiable
    exact ⟨fun h => ⟨asCNF_width _ short width,exact'.mpr h⟩,fun h => exact'.mp h.2⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans image_reduction⟩

theorem P_eq_NP_of_image_solver (ask : Image → Bool) (time : ComputableInPolyTime ask encImage encBool)
    (exact' : ∀ s, ask s = true ↔ Satisfiable s.1) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toImage) (time.comp toImage_poly)
    (fun f => (exact' (toImage f)).trans (residual_exact f)) enc

private def sameUnits : CNF Nat := [[(0,true)],[(0,true)]]

set_option maxHeartbeats 2300000 in
theorem unit_flip_control : (residual sameUnits).2 = [] ∧ (residual oppositeUnits).2.length = 18 ∧
    solve 20 (selectorState sameUnits) = some true ∧ solve 20 (selectorState oppositeUnits) = some false := by
  decide +kernel

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts
