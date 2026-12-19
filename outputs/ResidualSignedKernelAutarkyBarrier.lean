import ResidualSignedKernelAutarkyNative
import ResidualProjectedAffineDeficiencyBarrier
import ResidualIncidenceSaturatedRelativeLinearHard

namespace CanonicalResidual.SignedKernelAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CNFPinHall.CofactorKeys
open DenseLinearPadding (Fixed encFixed pad home localName gadget)
open IncidenceSaturated.Relative.Rounds.LinearFixed (hardInput hard_input_poly hard_input_dense hard_input_shape hard_input_sat)

set_option maxHeartbeats 4200000

private theorem signed_relabel (z : Direction) (rename : Nat → Nat) (r : Clause Nat) :
    rowSum z (r.relabel rename) = rowSum (z ∘ rename) r := by
  simp only [rowSum,Clause.relabel,List.map_map]
  rfl

private theorem block_zero {z : Direction} (balanced : Balanced DenseLinearPadding.table z) (k : Nat) (hk : k < 9) : z k = 0 := by
  have all (i : Fin 9) : rowSum z (DenseLinearPadding.table.getD i.val []) = 0 := by
    have valid : i.val < DenseLinearPadding.table.length := i.isLt.trans_le (by decide)
    rw [List.getD_eq_getElem _ _ valid]
    exact balanced _ (List.getElem_mem valid)
  have h0 := all 0
  have h1 := all 1
  have h2 := all 2
  have h3 := all 3
  have h4 := all 4
  have h5 := all 5
  have h6 := all 6
  have h7 := all 7
  have h8 := all 8
  norm_num [DenseLinearPadding.table,rowSum,signed] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  interval_cases k <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]

private theorem block_range {r : Clause Nat} {v : Nat} {b : Bool} (hr : r ∈ DenseLinearPadding.table)
    (hl : (v,b) ∈ r) : v < 9 := by
  have checked : DenseLinearPadding.table.all (fun r => r.all fun l => decide (l.1 < 9)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) (v,b) hl)

theorem pad_direction_zero {f : CNF Nat} {z : Direction} (balanced : Balanced (pad f) z)
    {x : Nat} (live : x ∈ (pad f).distinctVars) : z x = 0 := by
  have localZero (v : Nat) (hv : v ∈ f.distinctVars) (k : Nat) (hk : k < 9) : z (localName v k) = 0 := by
    have inside : Balanced DenseLinearPadding.table (z ∘ localName v) := by
      intro r hr
      have occurs : r.relabel (localName v) ∈ pad f :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩)
      exact (signed_relabel z (localName v) r).symm.trans (balanced _ occurs)
    exact block_zero inside k hk
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  rcases List.mem_append.mp hr with source | added
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp source
    obtain ⟨⟨w,sign⟩,hw,he⟩ := List.mem_map.mp lit
    have xHome : home w = x := congrArg Prod.fst he
    have wLive : w ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,sign,hw⟩)
    rw [← xHome]
    simpa [localName] using localZero w wLive 0 (by decide)
  · obtain ⟨v,hv,inBlock⟩ := List.mem_flatMap.mp added
    obtain ⟨row,inTable,rfl⟩ := List.mem_map.mp (show r ∈ DenseLinearPadding.table.map (Clause.relabel (localName v)) from inBlock)
    obtain ⟨⟨k,sign⟩,hk,he⟩ := List.mem_map.mp lit
    have place : localName v k = x := congrArg Prod.fst he
    rw [← place]
    exact localZero v hv k (block_range inTable hk)

theorem pad_marked_empty (f : CNF Nat) (reserved : List Nat) : marked (pad f,reserved) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hit
  obtain ⟨z,used,nonzero⟩ := (marked_exact _ _).mp hit
  obtain ⟨word,has,rfl⟩ := List.mem_map.mp used
  have existsCol : v ∈ columns (pad f,reserved) := by
    by_contra missing
    exact nonzero (interpret_outside _ _ missing)
  exact nonzero (pad_direction_zero (basis_balanced has) (List.mem_filter.mp existsCol).1)

theorem pad_simplify_eq (f : CNF Nat) : simplify (pad f) = pad f := by
  simp [simplify,erase,pad_marked_empty]

theorem hard_declines (f : CNF Nat) : run (hardInput f) = none := by
  have shape := hard_input_shape f
  have same : simplify (hardInput f) = hardInput f := pad_simplify_eq _
  have prior := CNFPinHall.AffineHallCore.Deficiency.dense_run_eq_prior
    (fun r hr => (shape.1.1 r hr).1.le) (hard_input_dense f)
  have stop := ScopePeel.AffineFeedback.dense_linear_decline shape.1 (hard_input_dense f) shape.2.2
  simp [run,finish,same,prior,stop]

def stalledSAT : Set Fixed := {p | run p.1 = none ∧ p.1.Satisfiable}

theorem stalled_complete : NPComplete encFixed stalledSAT := by
  let hard (f : CNF Nat) : Fixed := ⟨hardInput f,(hard_input_shape f).1,hard_input_dense f,(hard_input_shape f).2.1⟩
  have hardPoly : ComputableInPolyTime hard encCNF encFixed := hard_input_poly.of_enc_eq (fun _ => rfl)
  have hardness : NPHard encFixed stalledSAT := ThreeSAT_npHard.trans ⟨hard,hardPoly,fun f => by
    change f ∈ ThreeSAT ↔ run (hardInput f) = none ∧ (hardInput f).Satisfiable
    simp [hard_declines,hard_input_sat]⟩
  have read : ComputableInPolyTime (fun p : Fixed => p.1) encFixed encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  let toThree (p : Fixed) : CNF Nat := if (run p.1).isSome then [[]] else p.1
  have code : ComputableInPolyTime toThree encFixed encCNF :=
    (optionIsSome (run_polynomial.comp read)).ite (const [[]]) read
  have back : PolyTimeReducible encFixed encCNF stalledSAT ThreeSAT := by
    refine ⟨toThree,code,fun p => ?_⟩
    change (run p.1 = none ∧ p.1.Satisfiable) ↔ (∀ c ∈ toThree p,c.length ≤ 3) ∧ (toThree p).Satisfiable
    cases hit : run p.1 with
    | some a => simp [toThree,hit,CNF.Satisfiable]
    | none =>
      simpa only [toThree,hit,Option.isSome_none,Bool.false_eq_true,ite_false,true_and] using
        (and_iff_right (fun c hc => (p.2.1.1 c hc).1.le)).symm
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,hardness⟩

#print axioms pad_direction_zero
#print axioms pad_simplify_eq
#print axioms hard_declines
#print axioms stalled_complete

end CanonicalResidual.SignedKernelAutarky
