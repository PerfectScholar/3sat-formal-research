import ResidualProjectedAffineDeficiencyNative
import ResidualCNFPinHallDense
import ResidualProjectedScopeAffineFeedbackBarrier

namespace CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency

open Cslib.Logic.PL Cslib.Complexity Finset
open CanonicalResidual.CNFPinHall.CofactorKeys
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)
open ConflictTransversal.ClassRelaxation (Color)

set_option maxHeartbeats 4000000

private def indexIso (f : CNF Nat) : Index f ≃ CNFPinHall.Index (f,[]) :=
  finCongr (CNFPinHall.encode_length (f,[])).symm

private def label : Nat ↪ ConflictTransversal.ClassRelaxation.Color := ⟨Sum.inl,Sum.inl_injective⟩

private theorem row_iso (f : CNF Nat) (i : Index f) : CNFPinHall.rowAt (f,[]) (indexIso f i) = f[i.val] := rfl

private theorem neighbor_iso (f : CNF Nat) (s : Finset (Index f)) :
    ChoiceCapacity.HallCore.neighbors (colors (CNFPinHall.encode (f,[]))) (s.map (indexIso f).toEmbedding) =
      (neighbors f s).map label := by
  ext c
  constructor
  · intro found
    obtain ⟨j,hj,has⟩ := Finset.mem_biUnion.mp found
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨v,rfl,_,b,hb⟩ := (CNFPinHall.row_color _ _).mp has
    rw [Equiv.toEmbedding_apply,row_iso] at hb
    exact Finset.mem_map.mpr ⟨v,Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := Prod.fst) hb)⟩,rfl⟩
  · intro found
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp found
    obtain ⟨i,hi,has⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨⟨w,b⟩,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp has)
    exact Finset.mem_biUnion.mpr ⟨indexIso f i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,
      (CNFPinHall.row_color _ _).mpr ⟨w,rfl,by simp,b,(row_iso f i).symm ▸ hw⟩⟩

private theorem gap_iso (f : CNF Nat) (s : Finset (Index f)) :
    ChoiceCapacity.HallCore.gap (colors (CNFPinHall.encode (f,[]))) (s.map (indexIso f).toEmbedding) =
      (s.card : Int) - (neighbors f s).card := by
  rw [ChoiceCapacity.HallCore.gap,neighbor_iso,Finset.card_map,Finset.card_map]

/-- The old SAT projection uses the least maximizer, which lies in the greatest affine core. -/
theorem least_subset_greatest (f : CNF Nat) : CNFPinHall.trim (f,[]) ⊆ core f := by
  obtain ⟨d,s,upper,attains,_,index⟩ := CNFPinHall.index_characterization (f,[])
  let e := indexIso f
  let t := s.map e.symm.toEmbedding
  have transport : t.map e.toEmbedding = s := by
    ext i
    simp only [t,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  have maxT : (t.card : Int) - (neighbors f t).card = (d : Int) := by
    rw [← gap_iso f t,transport,attains]
  have gives (r : Finset (Index f)) : r.card ≤ (allowed f none r).card + d := by
    have bound := upper (r.map e.toEmbedding)
    rw [gap_iso] at bound
    rw [allowed_plain]
    omega
  have leD := (test_iff_deficiency f none d).mp ((test_hall f none d).mpr gives)
  have geD := (test_hall f none (deficiency f none)).mp
    ((test_iff_deficiency f none _).mpr (Nat.le_refl _)) t
  rw [allowed_plain] at geD
  have saturated : Saturates f t := by
    unfold Saturates
    omega
  intro c hc
  obtain ⟨i,kept,row⟩ := CNFPinHall.trim_rows.mp hc
  let j := e.symm i
  have eq : f[j.val] = c := by
    have related := row_iso f j
    have jumps : indexIso f j = i := e.apply_symm_apply i
    rw [jumps] at related
    exact related.symm.trans row
  have inT : j ∈ t := Finset.mem_map.mpr ⟨i,(index i).mp kept,rfl⟩
  have inCore := (Finset.mem_filter.mp (subset_indices_of_saturates saturated inT)).2
  rw [eq] at inCore
  exact List.mem_filter.mpr ⟨CNFPinHall.trim_subset (f,[]) hc,inCore⟩

theorem dense_core_fixed {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (dense : CNFPinHall.Dense f) :
    core f = f := by
  have same := CNFPinHall.trim_eq_of_dense (f,[]) width dense
  unfold core
  apply List.filter_eq_self.mpr
  intro c hc
  exact (List.mem_filter.mp (least_subset_greatest f (same.symm ▸ hc))).2

theorem dense_run_eq_prior {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (dense : CNFPinHall.Dense f) :
    run f = ScopePeel.AffineFeedback.raw f := by
  have noReduction := (compact_eq_core f).trans (dense_core_fixed width dense)
  unfold run finish
  rw [noReduction]
  cases ScopePeel.AffineFeedback.raw f <;> simp

open DenseLinearPadding (Fixed encFixed)

def stalledSAT : Set Fixed := {p | run p.1 = none ∧ p.1.Satisfiable}

theorem stalled_same : stalledSAT = ScopePeel.AffineFeedback.stalledSAT := by
  ext p
  change (run p.1 = none ∧ p.1.Satisfiable) ↔ (ScopePeel.AffineFeedback.raw p.1 = none ∧ p.1.Satisfiable)
  rw [dense_run_eq_prior (fun r hr => (p.2.1.1 r hr).1.le) p.2.2.1]

theorem stalled_complete : NPComplete encFixed stalledSAT := by
  rw [stalled_same]
  exact ScopePeel.AffineFeedback.stalled_complete

#print axioms least_subset_greatest
#print axioms dense_core_fixed
#print axioms dense_run_eq_prior
#print axioms stalled_complete

end CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency
