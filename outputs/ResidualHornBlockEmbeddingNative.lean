import ResidualHornBlockNative
import ResidualHornBlockEmbedding
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

@[fun_prop] private theorem visibleName_poly : ComputableInPolyTime visibleName encNat encNat := by
  unfold visibleName
  fun_prop

@[fun_prop] private theorem marker_poly : ComputableInPolyTime marker encLit encNat := by
  unfold marker
  fun_prop

private theorem denial_poly : ComputableInPolyTime denial encRow encRow :=
  map (marker_poly.prod (const false))

private theorem links_poly : ComputableInPolyTime links encNat encCNF := by
  unfold links link
  fun_prop

private theorem hiddenNames_poly : ComputableInPolyTime hiddenNames encNat encNames := by
  unfold hiddenNames
  fun_prop

theorem embed_poly : ComputableInPolyTime embed encCNF encQuery := by
  let vars := CNF.computableInPolyTime_distinctVars encNat
  have rows := flatMapWithInput (f := fun _ v => links v) vars (links_poly.comp (snd encCNF encNat))
  have hs := flatMapWithInput (f := fun _ v => hiddenNames v) vars (hiddenNames_poly.comp (snd encCNF encNat))
  exact (listAppend' (map denial_poly) rows).prod hs

def GuardedThreeSAT : Set Query := {q | ready q = true ∧ q.1 ∈ ThreeSAT}

theorem reduce_threeSAT : PolyTimeReducible encCNF encQuery ThreeSAT GuardedThreeSAT := by
  refine ⟨embed,embed_poly,fun f => ?_⟩
  constructor
  · rintro ⟨width,sat⟩
    exact ⟨embed_ready f,embed_width width,(embed_satisfiable f).mpr sat⟩
  · rintro ⟨guard,width,sat⟩
    refine ⟨?_,(embed_satisfiable f).mp sat⟩
    intro c hc
    have placed : denial c ∈ (embed f).1 := List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    simpa only [denial,List.length_map] using width _ placed

theorem guarded_npHard : NPHard encQuery GuardedThreeSAT := ThreeSAT_npComplete.2.trans reduce_threeSAT

theorem P_eq_NP_if_guarded_decidable (h : GuardedThreeSAT ∈ P encQuery) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := ThreeSAT_npComplete.P_eq_NP_of_mem_P (reduce_threeSAT.mem_P h) enc

theorem evaluate_embedding (f : CNF Nat) (xs : TernaryTable.Sample) :
    evaluate (embed f,xs) = some (f.eval (TernaryTable.assignment xs ∘ visibleName)) := by
  rw [evaluate_of_ready (embed_ready f),embed_pointwise]

theorem visible_count (f : CNF Nat) : (visibleNames (embed f)).length = f.numVars := by
  have injected : Function.Injective visibleName := by
    intro v w same
    unfold visibleName at same
    omega
  have names : (visibleNames (embed f)).Perm (f.distinctVars.map visibleName) := by
    apply (List.perm_ext_iff_of_nodup (visibleNames_nodup _) ((CNF.nodup_distinctVars f).map injected)).mpr
    intro v
    rw [visibleNames_mem,visible_support,List.mem_map]
    simp only [CNF.mem_distinctVars]
  rw [names.length_eq,List.length_map,CNF.length_distinctVars]

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.embed_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.guarded_npHard
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.P_eq_NP_if_guarded_decidable
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.evaluate_embedding
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.visible_count
