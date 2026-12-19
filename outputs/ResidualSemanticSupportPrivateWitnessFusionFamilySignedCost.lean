import ResidualSemanticSupportPrivateWitnessFusionFamilyCost

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed

open Cslib.Logic.PL Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (Factor Holds encNames encFactor)
open PairProjectionSupport (masks)

set_option maxHeartbeats 2300000
set_option maxRecDepth 18500

def names (r : Clause Nat) : Names := r.map Prod.fst

theorem row_scope {r : Clause Nat} (unique : (names r).Nodup) :
    (Join.rowFactor r).1 = names r := unique.dedup

theorem unique_polarity {r : Clause Nat} (unique : (names r).Nodup)
    {v : Nat} {b c : Bool} (left : (v,b) ∈ r) (right : (v,c) ∈ r) : b = c := by
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique
  exact congrArg Prod.snd (inj (v,b) left (v,c) right rfl)

theorem row_cost {r : Clause Nat} {k : Nat} (width : r.length = 3)
    (unique : (names r).Nodup) (lengths : uniform k (names r)) :
    24*(2*k+1)+8 ≤ (encFactor (Join.rowFactor r)).length ∧
      (encFactor (Join.rowFactor r)).length ≤ 30*(2*k+1)+8 := by
  obtain ⟨⟨a,sa⟩,⟨b,sb⟩,⟨c,sc⟩,rfl⟩ : ∃ a b c : Literal Nat, r = [a,b,c] := by
    rcases r with _ | ⟨a,r⟩
    · simp at width
    rcases r with _ | ⟨b,r⟩
    · simp at width
    rcases r with _ | ⟨c,r⟩
    · simp at width
    have empty : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
    subst r
    exact ⟨a,b,c,rfl⟩
  change ([a,b,c] : Names).Nodup at unique
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
  have ac : a ≠ c := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
  have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (by simp [eq])
  change uniform k [a,b,c] at lengths
  have wa := lengths a (by simp)
  have wb := lengths b (by simp)
  have wc := lengths c (by simp)
  have ba : a.bits.length = k := by simpa only [encNat_apply] using wa
  have bb : b.bits.length = k := by simpa only [encNat_apply] using wb
  have bc' : c.bits.length = k := by simpa only [encNat_apply] using wc
  have scope : Join.rowScope [(a,sa),(b,sb),(c,sc)] = [a,b,c] := unique.dedup
  simp only [Join.rowFactor,scope]
  cases sa <;> cases sb <;> cases sc <;>
    simp [masks,Clause.eval,Literal.eval,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc,
      encFactor,Join.encNames,ba,bb,bc'] <;> omega

private theorem erase_cost {s bad : Names} {k : Nat} (width : uniform k s)
    (sub : bad.Sublist s) :
    (s.length*(2*k+1)+1)*2^s.length ≤
      (encList encNames ((masks s.length s).erase bad)).length + (2*(s.length*(2*k+1))+1) := by
  let full := masks s.length s
  have badCost : (encNames bad).length ≤ s.length*(2*k+1) := by
    have bound := length_encList_sublist encNat sub
    change (encNames bad).length ≤ (encNames s).length at bound
    rw [names_length s width,Nat.mul_comm] at bound
    exact bound
  rw [← masks_size_uniform s width]
  change (encList encNames full).length ≤ (encList encNames (full.erase bad)).length + _
  by_cases present : bad ∈ full
  · have perm := (List.perm_cons_erase present).map (fun row => 2*(encNames row).length+1)
    have eq := perm.sum_eq
    simp only [length_encList,List.map_cons,List.sum_cons] at eq ⊢
    rw [Join.encNames,length_encList] at badCost
    omega
  · simp [List.erase_of_not_mem present]

theorem almost_full_projection {s border bad : Names} {f : Factor} {k : Nat}
    (hScope : f.1 = border) (included : s ⊆ border) (unique : s.Nodup)
    (width : uniform k s) (sub : bad.Sublist s)
    (accepted : ∀ row ∈ masks s.length s, row ≠ bad →
      ∃ a : Nat → Bool, (∀ v ∈ s,a v = row.contains v) ∧ Holds a f) :
    (s.length*(2*k+1)+1)*2^s.length ≤
      (encList encNames f.2).length + (2*(s.length*(2*k+1))+1) := by
  let full := masks s.length s
  have noDuplicates : full.Nodup := masks_unique _ _ unique
  have found : full.erase bad ⊆ f.2.map (fun row => s.filter row.contains) := by
    intro row hr
    obtain ⟨other,inside⟩ := (noDuplicates.mem_erase_iff).mp hr
    obtain ⟨a,same,stored,table,read⟩ := accepted row inside other
    have mapped : s.filter stored.contains = s.filter row.contains := by
      apply List.filter_congr
      intro v hv
      exact (read v (hScope.symm ▸ included hv)).symm.trans (same v hv)
    exact List.mem_map.mpr ⟨stored,table,mapped.trans (reconstruct (masks_subset inside) unique)⟩
  have enough := list_cost_inclusion encNames (noDuplicates.erase _) found
  have copied := project_rows_size s unique f.2
  have all := erase_cost width sub
  change (encList encNames (full.erase bad)).length ≤ _ at enough
  change _ ≤ (encList encNames (full.erase bad)).length + _ at all
  omega

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
