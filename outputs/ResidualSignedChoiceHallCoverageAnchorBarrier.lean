import ResidualSignedChoiceHallCoverageAnchorOccurrence
import ResidualSignedChoiceHallCoverageAnchorNative

/-! A free ternary source row survives the anchor quotient and tests its width limit. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OccurrenceComponentCount (normalize image)
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)

set_option maxHeartbeats 1600000

def spare : Clause Nat := [(0,true),(1,true),(2,true)]

def offset (v : Nat) : Nat := v+3

def staging (f : CNF Nat) : CNF Nat := spare :: (normalize f).relabel offset

theorem staging_sat (f : CNF Nat) : (staging f).Satisfiable ↔ f.Satisfiable := by
  rw [← OccurrenceComponentCount.normalize_sat f]
  constructor
  · rintro ⟨a,yes⟩
    have tail := (Bool.and_eq_true_iff.mp yes).2
    exact ⟨a ∘ offset,(CNF.eval_relabel ..).symm.trans tail⟩
  · rintro ⟨a,yes⟩
    let a' (n : Nat) := if n < 3 then true else a (n-3)
    have lift : a' ∘ offset = a := by funext v; simp [a',offset]
    have old : ((normalize f).relabel offset).eval a' = true := by rw [CNF.eval_relabel,lift,yes]
    have spareYes : spare.eval a' = true := by rfl
    refine ⟨a',?_⟩
    change (spare.eval a' && ((normalize f).relabel offset).eval a') = true
    exact Bool.and_eq_true_iff.mpr ⟨spareYes,old⟩

theorem staging_three {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : ∀ c ∈ staging f,c.length = 3 := by
  intro c present
  rcases List.mem_cons.mp present with rfl | tail
  · rfl
  · obtain ⟨raw,inBody,rfl⟩ := List.mem_map.mp tail
    simpa only [Clause.relabel,List.length_map] using OccurrenceComponentCount.normalize_three width raw inBody

theorem staging_normalize {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    normalize (staging f) = OccurrenceBarrier.Connected.taut :: staging f := by
  have noEmpty : (staging f).any List.isEmpty ≠ true := by
    intro found
    obtain ⟨r,h,empty⟩ := List.any_eq_true.mp found
    have size := staging_three width r h
    rw [List.isEmpty_iff.mp empty] at size
    contradiction
  have body : (staging f).map pad = staging f := by
    calc
      (staging f).map pad = (staging f).map id :=
        List.map_congr_left (fun r used => by simp [pad,staging_three width r used])
      _ = staging f := List.map_id _
  rw [OccurrenceComponentCount.normalize,OccurrenceBarrier.Connected.paddedInput,
    OccurrenceBarrier.Connected.nonemptyInput,ite_eq_right noEmpty,
    List.map_cons,body]
  rfl

def hardImage (f : CNF Nat) : SignQuery := image (staging f)

theorem hardImage_exact (f : CNF Nat) :
    Feasible (hardImage f).2.1.toFinset (PairSaturation.options (hardImage f)) ↔ f.Satisfiable :=
  (OccurrenceComponentCount.image_exact (staging f)).trans (staging_sat f)

theorem hardImage_fixed {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : run (hardImage f) = none := by
  let g := normalize (staging f)
  have three : ∀ c ∈ g,c.length = 3 := OccurrenceComponentCount.normalize_three (fun c h => (staging_three width c h).le)
  have row : g.occurrenceClauses[1]? = some [((0,1,0),true),((1,1,1),true),((2,1,2),true)] := by
    change (normalize (staging f)).occurrenceClauses[1]? = _
    rw [staging_normalize width]
    rfl
  have before := (List.getElem?_eq_some_iff.mp row).1
  have fits : 1 < g.toThreeOccurrence.length := by
    change 1 < (g.occurrenceClauses ++ OccurrenceBarrier.cycles g).length
    simp only [List.length_append]
    omega
  have atOne : g.toThreeOccurrence[1]? = some [((0,1,0),true),((1,1,1),true),((2,1,2),true)] := by
    change (g.occurrenceClauses ++ OccurrenceBarrier.cycles g)[1]? = _
    rwa [List.getElem?_append_left before]
  have independent : (g.toThreeOccurrence[1].map (fun l => l.1.1)).Nodup := by
    rw [(List.getElem?_eq_some_iff.mp atOne).2]
    decide
  have trial : attempt (hardImage f) = none := distinct_source_row_declines three fits before independent
  have old : TightClosure.run (hardImage f) = none :=
    OccurrenceComponentCount.image_fixed (fun c h => (staging_three width c h).le)
  rw [run,trial,old]
  rfl

theorem staging_poly : ComputableInPolyTime staging encCNF encCNF := by
  have offset_poly : ComputableInPolyTime offset encNat encNat := binary_add' id' (const 3)
  have renamed := (CNF.computableInPolyTime_relabel offset_poly).comp OccurrenceComponentCount.normalize_poly
  exact cons' (const spare) renamed

theorem hardImage_poly : ComputableInPolyTime hardImage encCNF encSignQuery :=
  OccurrenceComponentCount.image_poly.comp staging_poly

theorem P_eq_NP_of_coverage_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask encSignQuery encBool)
    (correct : ∀ q, run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : P inEncoding = NP inEncoding := by
  let width (f : CNF Nat) := f.all (fun c => decide (c.length ≤ 3))
  let solve (f : CNF Nat) := if width f then ask (hardImage f) else false
  have screened : ComputableInPolyTime width encCNF encBool :=
    allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3)) id'
      (unary_le' ((length_list BatchBinary.encLit).comp (snd encCNF BatchBinary.encRow)) (const 3))
  have program : ComputableInPolyTime solve encCNF encBool := screened.ite (runtime.comp hardImage_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve program _ inEncoding
  intro f
  have shape : width f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by simp [width,List.all_eq_true]
  change solve f = true ↔ (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  rw [← shape]
  by_cases yes : width f = true
  · rw [show solve f = ask (hardImage f) from ite_eq_left yes,yes]
    have result := (correct _ (hardImage_fixed (shape.mp yes))).trans (hardImage_exact f)
    exact ⟨fun accepted => ⟨rfl,result.mp accepted⟩,fun ⟨_,sat⟩ => result.mpr sat⟩
  · rw [show solve f = false from ite_eq_right yes]
    simp only [yes,false_and,Bool.false_eq_true]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
