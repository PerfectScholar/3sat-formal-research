import ResidualGuardedParityDelayedSyndromeCNFBoundary
import GuardedCoreProjection

/-! Matching partial syndromes suffices to join clause models across a cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Equations)
open Cslib.Logic.PL

def cutSide (f : CNF Nat) (cut : Finset Nat) (selected : Bool) : CNF Nat :=
  (f.zipIdx.filter fun p => decide (p.2 ∈ cut) == selected).map Prod.fst

private theorem mem_cutSide {f : CNF Nat} {cut : Finset Nat} {selected : Bool} {c : Clause Nat} :
    c ∈ cutSide f cut selected ↔ ∃ i, (c,i) ∈ f.zipIdx ∧ decide (i ∈ cut) = selected := by
  simp only [cutSide,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨d,i⟩,⟨seen,onSide⟩,rfl⟩
    exact ⟨i,seen,onSide⟩
  · rintro ⟨i,inside,side⟩
    exact ⟨(c,i),⟨inside,side⟩,rfl⟩

private theorem vars_cutSide {f : CNF Nat} {cut : Finset Nat} {selected : Bool} {v : Nat} :
    v ∈ (cutSide f cut selected).vars ↔ ∃ i, decide (i ∈ cut) = selected ∧ (i,v) ∈ occurrences f := by
  constructor
  · rintro hv
    obtain ⟨c,hc,b,here⟩ := CNF.mem_vars.mp hv
    obtain ⟨i,hi,side⟩ := mem_cutSide.mp hc
    exact ⟨i,side,(occurrence_exact f (i,v)).mpr ⟨(c,i),hi,(v,b),here,rfl⟩⟩
  · rintro ⟨i,side,hi⟩
    obtain ⟨p,hp,l,hl,e⟩ := (occurrence_exact f (i,v)).mp hi
    obtain ⟨atIndex,atName⟩ := Prod.mk.inj e
    refine CNF.mem_vars.mpr ⟨p.1,mem_cutSide.mpr ⟨p.2,by simpa using hp,atIndex.symm ▸ side⟩,l.2,?_⟩
    simpa only [← atName] using hl

theorem cutSide_interface {f : CNF Nat} {cut : Finset Nat} {v : Nat} :
    v ∈ GuardedCoreProjection.interface (cutSide f cut true) (cutSide f cut false) ↔
      v ∈ boundary f cut := by
  simp only [GuardedCoreProjection.mem_interface,vars_cutSide,mem_boundary,
    decide_eq_true_eq,decide_eq_false_iff_not]

theorem cutSide_eval (f : CNF Nat) (cut : Finset Nat) (a : Assignment) :
    f.eval a = true ↔
      (cutSide f cut true).eval a = true ∧ (cutSide f cut false).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro sat
    have localSat (selected : Bool) (c : Clause Nat) (hc : c ∈ cutSide f cut selected) : c.eval a = true := by
      obtain ⟨i,hi,_⟩ := mem_cutSide.mp hc
      exact sat c (List.fst_mem_of_mem_zipIdx hi)
    exact ⟨localSat true,localSat false⟩
  · rintro ⟨yes,no⟩ c hc
    obtain ⟨i,hi,atIndex⟩ := List.mem_iff_getElem.mp hc
    have listed : (c,i) ∈ f.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi,atIndex])
    cases side : decide (i ∈ cut)
    · exact no c (mem_cutSide.mpr ⟨i,listed,side⟩)
    · exact yes c (mem_cutSide.mpr ⟨i,listed,side⟩)

theorem join_of_partialSignature_eq {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat)
    {a b : Assignment} (left : (cutSide f cut true).eval a = true)
    (right : (cutSide f cut false).eval b = true)
    (same : partialSignature f G cut a = partialSignature f G cut b) :
    f.eval (GuardedCoreProjection.merge (cutSide f cut true) b a) = true := by
  have boundaryAgree := (partialSignature_eq_iff exactCopy cut a b).mp same
  apply (cutSide_eval f cut _).mpr
  rw [GuardedCoreProjection.merge_core,GuardedCoreProjection.merge_remainder _ _ b a
    (fun v hv => boundaryAgree v (cutSide_interface.mp hv))]
  exact ⟨left,right⟩

theorem satisfiable_iff_partialSignature_join {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat) :
    f.Satisfiable ↔ ∃ a b, (cutSide f cut true).eval a = true ∧ (cutSide f cut false).eval b = true ∧
      partialSignature f G cut a = partialSignature f G cut b := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨left,right⟩ := (cutSide_eval f cut a).mp model
    exact ⟨a,a,left,right,rfl⟩
  · rintro ⟨a,b,left,right,same⟩
    exact ⟨_,join_of_partialSignature_eq exactCopy cut left right same⟩

theorem satisfiable_iff_partialSignature_representatives {f : CNF Nat} {G : Equations}
    (exactCopy : ∀ a, G.Holds a ↔ CopyConsistent f a) (cut : Finset Nat)
    (leftReps rightReps : Set Assignment)
    (leftComplete : ∀ a, (cutSide f cut true).eval a = true →
      ∃ b ∈ leftReps, (cutSide f cut true).eval b = true ∧ partialSignature f G cut b = partialSignature f G cut a)
    (rightComplete : ∀ a, (cutSide f cut false).eval a = true →
      ∃ b ∈ rightReps, (cutSide f cut false).eval b = true ∧ partialSignature f G cut b = partialSignature f G cut a) :
    f.Satisfiable ↔ ∃ a ∈ leftReps, ∃ b ∈ rightReps,
      (cutSide f cut true).eval a = true ∧ (cutSide f cut false).eval b = true ∧
        partialSignature f G cut a = partialSignature f G cut b := by
  rw [satisfiable_iff_partialSignature_join exactCopy cut]
  constructor
  · rintro ⟨a,b,yes,no,same⟩
    obtain ⟨x,hx,left,fromLeft⟩ := leftComplete a yes
    obtain ⟨y,hy,right,fromRight⟩ := rightComplete b no
    exact ⟨x,hx,y,hy,left,right,fromLeft.trans (same.trans fromRight.symm)⟩
  · rintro ⟨a,_,b,_,left,right,same⟩
    exact ⟨a,b,left,right,same⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.satisfiable_iff_partialSignature_representatives
