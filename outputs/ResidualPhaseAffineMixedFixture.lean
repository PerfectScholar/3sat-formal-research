import ResidualPhaseAffineMixed
import ResidualPhaseCappedParityLower

namespace CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cap.ParityLower (numbered name hidden visible)
open PolarityProjection (parity3CNF xorRows HasParityExtension)
open AffineRows (Equations)

private def indexedGate {d : Nat} (i : Fin d) : AffineCertificate.Gate :=
  (name d (.inr i.castSucc),name d (.inl i),name d (.inr i.succ),false)

private theorem numbered_shape (d : Nat) : numbered d =
    [[(name d (.inr 0),false)],[(name d (.inr (Fin.last d)),false)]] ++
      (List.finRange d).flatMap (AffineCertificate.rows ∘ indexedGate) := by
  simp only [numbered,parity3CNF,CNF.relabel,List.map_append,List.map_cons,List.map_nil,List.map_flatMap]
  rfl

private theorem gate_at {g : AffineCertificate.Gate} {r : Clause Nat} (hr : r ∈ AffineCertificate.rows g) :
    AffineCertificate.gateAt r = g := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cases b <;> rfl

private theorem gate_width {g : AffineCertificate.Gate} {r : Clause Nat} (hr : r ∈ AffineCertificate.rows g) : r.length = 3 := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem parity_detaches (d : Nat) : (detach (fromCNF (numbered d))).2 = fromCNF [] := by
  have empty : (numbered d).filter (keep (numbered d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rw [numbered_shape] at hr
    rcases List.mem_append.mp hr with boundary | gates
    · have small : r.length = 1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at boundary
        rcases boundary with rfl | rfl <;> rfl
      simp [keep,isUnit,small]
    · obtain ⟨i,hi,shape⟩ := List.mem_flatMap.mp gates
      have signed : AffineCertificate.eligible (numbered d) r = true := by
        apply Bool.and_eq_true_iff.mpr
        refine ⟨beq_iff_eq.mpr (gate_width shape),?_⟩
        rw [gate_at shape]
        apply List.all_eq_true.mpr
        intro c hc
        apply AffineCertificate.covers_of_mem
        rw [numbered_shape]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hc⟩)
      simp [keep,signed]
  simp only [detach,common,fromCNF,List.append_nil,List.filter_nil,empty]

def parityState (d : Nat) : State := (AffineRows.project (equations (numbered d)) (hidden d),fromCNF [])

theorem parity_projected (d : Nat) : project (detach (fromCNF (numbered d)),hidden d) = some (parityState d) := by
  have good : ready (detach (fromCNF (numbered d)),hidden d) = true := by
    apply ready_iff.mpr
    rw [show (detach (fromCNF (numbered d)),hidden d).1.2 = fromCNF [] from parity_detaches d]
    rw [show blocks (fromCNF []) = [] from rfl]
    exact fun _ _ => List.not_mem_nil
  unfold project
  rw [ite_eq_left good]
  change some (AffineRows.project (equations (numbered d ++ [])) (hidden d),(detach (fromCNF (numbered d))).2) = _
  rw [List.append_nil,parity_detaches]
  rfl

theorem parity_transform (d : Nat) : transform (fromCNF (numbered d),hidden d) = some (parityState d) :=
  parity_projected d

theorem parity_exact (n : Nat) (a : Fin (n+1) → Bool) : Valid (parityState (n+1)) (a ∘ visible n) ↔
    HasParityExtension a := by
  have model := Cap.ParityLower.visible_projection n (hidden (n+1)) (fun _ => Iff.rfl) a
  rw [Cap.ParityLower.erase_exact] at model
  rw [project_exact (parity_projected (n+1))]
  simp only [detach_exact,fromCNF_eval]
  exact model

theorem parity_rows (d : Nat) : (parityState d).1.length ≤ 2*(4*d+2) := by
  have count (f : CNF Nat) : (equations f).length ≤ 2*f.length := by
    simp only [equations,AffineCertificate.extract,List.length_append,List.length_map]
    have first := List.length_filter_le (AffineCertificate.eligible f) f
    have second := List.length_filter_le isUnit f
    omega
  exact (AffineRows.project_length ..).trans ((count (numbered d)).trans_eq (congrArg (2*·) (by
    simpa only [numbered,CNF.relabel,List.length_map] using PolarityProjection.parity3CNF_count d)))

theorem parity_removes_auxiliaries (d v : Nat) (excluded : v ∈ hidden d) :
    ∀ e ∈ (parityState d).1, v ∉ e.vars :=
  AffineRows.project_omits (equations (numbered d)) (hidden d) excluded

private def sharedA : Equations := [⟨[0,1],false⟩]
private def sharedB : Equations := [⟨[0,2],false⟩]

theorem overlap_requires_join :
    AffineRows.test (AffineRows.project sharedA [0]) (· == 1) = true ∧
    AffineRows.test (AffineRows.project sharedB [0]) (· == 1) = true ∧
    AffineRows.test (AffineRows.project (sharedA ++ sharedB) [0]) (· == 1) = false := by decide +kernel

theorem residual_read_refuses : project ((sharedA,Budget.ofCNF [[(0,true)]]),[0]) = none := by decide +kernel

end CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture.parity_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture.parity_rows
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture.overlap_requires_join
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.Fixture.residual_read_refuses
