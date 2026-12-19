import ResidualPhaseChoiceHellyProductGlobalSignedRoundtrip

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Barrier (padded padding)
open Barrier.DistinctEntry (reduceDistinct)
open Barrier.Entry (key key_injective)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

attribute [local irreducible] input origin signed

private theorem legalize_exact_shape {f : CNF Nat} (wf : f.IsExactThreeDistinct) : legalize f = f := by
  unfold legalize
  apply ite_eq_left
  apply (PhaseJoin.AffinePropagationBarrier.admissible_iff _).mpr
  intro r hr
  have length := (wf r hr).1
  exact ⟨by omega,by omega⟩

private theorem not_taut_with_distinct_names {r : Clause Nat} (unique : (r.map Prod.fst).Nodup) :
    tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp hit
  have other := List.contains_iff_mem.mp yes
  have h := (List.nodup_map_iff_inj_on (unique.of_map Prod.fst)).mp unique l hl (PropagationRepair.opposite l) other rfl
  have sign := congrArg Prod.snd h
  obtain ⟨v,b⟩ := l
  cases b <;> simp [PropagationRepair.opposite] at sign

private theorem padding_well {r : Clause Nat} (hr : r ∈ padding) :
    r.length = 2 ∧ (r.map Prod.fst).Nodup ∧ ∀ l ∈ r,l.1 < 4 := by
  simp only [padding,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem shifted_well {f : CNF Nat} (wf : f.IsExactThreeDistinct) {r : Clause Nat}
    (hr : r ∈ f.relabel (·+4)) :
    r.length = 3 ∧ (r.map Prod.fst).Nodup ∧ ∀ l ∈ r,4 ≤ l.1 := by
  obtain ⟨old,oldMem,rfl⟩ := List.mem_map.mp hr
  obtain ⟨length,names⟩ := wf old oldMem
  refine ⟨by simpa only [Clause.relabel,List.length_map] using length,?_,?_⟩
  · have same : ((Clause.relabel (·+4) old).map Prod.fst) = (old.map Prod.fst).map (·+4) := by
      simp only [Clause.relabel,List.map_map,Function.comp_def]
      apply List.map_congr_left
      rintro ⟨_,_⟩ _
      rfl
    rw [same]
    exact names.map (fun x y eq => by omega)
  · intro l hl
    obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp hl
    exact Nat.le_add_left _ _

theorem input_of_exact_three {f : CNF Nat} (wf : f.IsExactThreeDistinct) :
    input f = padding ++ f.relabel (·+4) := by
  unfold input padded
  rw [legalize_exact_shape wf]

theorem plain_exact_three {f : CNF Nat} (wf : f.IsExactThreeDistinct) : Plain f := by
  intro r hr
  rw [input_of_exact_three wf] at hr
  exact not_taut_with_distinct_names ((List.mem_append.mp hr).elim
    (fun h => (padding_well h).2.1) (fun h => (shifted_well wf h).2.1))

private theorem eq_membership_of_length {r s : Clause Nat} (rND : (r.map Prod.fst).Nodup)
    (sND : (s.map Prod.fst).Nodup) (same : r.length = s.length) (sub : s ⊆ r) : r ⊆ s := by
  have finSub : s.toFinset ⊆ r.toFinset := fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  have size : r.toFinset.card ≤ s.toFinset.card := by
    rw [List.toFinset_card_of_nodup (rND.of_map Prod.fst),List.toFinset_card_of_nodup (sND.of_map Prod.fst),same]
  have eq := Finset.eq_of_subset_of_card_le finSub size
  intro l hl
  exact List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr hl)

private theorem separated_names {r s : Clause Nat} (rLen : 0 < r.length) (sLen : 0 < s.length)
    (low : ∀ l ∈ r,l.1 < 4) (high : ∀ l ∈ s,4 ≤ l.1) : ¬ r ⊆ s ∧ ¬ s ⊆ r := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (by intro impossible; simp [impossible] at rLen)
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil s (by intro impossible; simp [impossible] at sLen)
  exact ⟨fun sub => (Nat.not_lt_of_ge (high l (sub hl))) (low l hl),
    fun sub => (Nat.not_lt_of_ge (high k hk)) (low k (sub hk))⟩

theorem antichain_exact_three {f : CNF Nat} (wf : f.IsExactThreeDistinct) : Antichain f := by
  intro r hr s hs sub
  rw [input_of_exact_three wf] at hr hs
  rcases List.mem_append.mp hr with rLow | rHigh
  · have rInfo := padding_well rLow
    rcases List.mem_append.mp hs with sLow | sHigh
    · have sInfo := padding_well sLow
      exact eq_membership_of_length rInfo.2.1 sInfo.2.1 (rInfo.1.trans sInfo.1.symm) sub
    · have sInfo := shifted_well wf sHigh
      exact ((separated_names (by omega) (by omega) rInfo.2.2 sInfo.2.2).2 sub).elim
  · have rInfo := shifted_well wf rHigh
    rcases List.mem_append.mp hs with sLow | sHigh
    · have sInfo := padding_well sLow
      exact ((separated_names (by omega) (by omega) sInfo.2.2 rInfo.2.2).1 sub).elim
    · have sInfo := shifted_well wf sHigh
      exact eq_membership_of_length rInfo.2.1 sInfo.2.1 (rInfo.1.trans sInfo.1.symm) sub

theorem exact_three_roundtrip {f : CNF Nat} (wf : f.IsExactThreeDistinct) (c : Finset Lit) :
    (∃ r ∈ signed (reduceDistinct f), (r.map (decode f)).toFinset = c) ↔
      ∃ r ∈ padding ++ f.relabel (·+4),r.toFinset = c := by
  rw [← input_of_exact_three wf]
  exact formula_roundtrip (plain_exact_three wf) (antichain_exact_three wf) c

theorem exact_three_interactions {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    {k j : Choice} (hk : k ∈ classes f) (hj : j ∈ classes f) :
    Interacts (signed (reduceDistinct f)) (key k) (key j) ↔
      Interacts (padding ++ f.relabel (·+4)) (origin f k false).2.1 (origin f j false).2.1 := by
  rw [← input_of_exact_three wf]
  exact interactions_roundtrip (plain_exact_three wf) (antichain_exact_three wf) hk hj

theorem original_class {f : CNF Nat} (wf : f.IsExactThreeDistinct) {v : Nat} (used : v ∈ f.vars) :
    ∃ k ∈ classes f, (origin f k false).2.1 = v+4 := by
  obtain ⟨r,hr,b,literal⟩ := CNF.mem_vars.mp used
  let shifted := Clause.relabel (·+4) r
  have inside : shifted ∈ input f := by
    rw [input_of_exact_three wf]
    exact List.mem_append_right _ (List.mem_map_of_mem (f := Clause.relabel (·+4)) hr)
  have hit : (v+4,b) ∈ shifted := List.mem_map_of_mem literal
  obtain ⟨encoded,encodedMem,rows⟩ :=
    (formula_roundtrip (plain_exact_three wf) (antichain_exact_three wf) shifted.toFinset).mpr
      ⟨shifted,inside,rfl⟩
  have listed : (v+4,b) ∈ encoded.map (decode f) := by
    apply List.mem_toFinset.mp
    rw [rows]
    exact List.mem_toFinset.mpr hit
  obtain ⟨⟨n,p⟩,hn,decoded⟩ := List.mem_map.mp listed
  rw [signed] at encodedMem
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp encodedMem
  obtain ⟨k,hk,kn,_⟩ := mem_clause.mp hn
  change key k = n at kn
  subst n
  rw [decode_key hk] at decoded
  refine ⟨k,hk,?_⟩
  exact ((origin_name_iff hk hk false p).mpr rfl).trans (congrArg Prod.fst decoded)

private theorem relabel_lit {r : Clause Nat} (n : Nat) (b : Bool) :
    (n+4,b) ∈ Clause.relabel (·+4) r ↔ (n,b) ∈ r := by
  constructor
  · intro seen
    obtain ⟨⟨v,p⟩,hp,eq⟩ := List.mem_map.mp seen
    have num : v+4 = n+4 := congrArg Prod.fst eq
    have sign : p = b := congrArg Prod.snd eq
    have same := Nat.add_right_cancel num
    subst v p
    exact hp
  · exact fun seen => List.mem_map_of_mem seen

theorem shifted_interactions (f : CNF Nat) (x y : Nat) :
    Interacts (padding ++ f.relabel (·+4)) (x+4) (y+4) ↔ Interacts f x y := by
  constructor
  · rintro ⟨r,used,b,c,first,second⟩
    rcases List.mem_append.mp used with pads | source
    · have bad := (padding_well pads).2.2 _ first
      change x+4 < 4 at bad
      omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp source
      exact ⟨r,hr,b,c,(relabel_lit x b).mp first,(relabel_lit y c).mp second⟩
  · rintro ⟨r,hr,b,c,first,second⟩
    exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f := Clause.relabel (·+4)) hr),
      b,c,(relabel_lit x b).mpr first,(relabel_lit y c).mpr second⟩

theorem original_interactions {f : CNF Nat} (wf : f.IsExactThreeDistinct)
    {v w : Nat} (hv : v ∈ f.vars) (hw : w ∈ f.vars) :
    ∃ k ∈ classes f, ∃ j ∈ classes f,
      (origin f k false).2.1 = v+4 ∧ (origin f j false).2.1 = w+4 ∧
      (Interacts (signed (reduceDistinct f)) (key k) (key j) ↔ Interacts f v w) := by
  obtain ⟨k,hk,kv⟩ := original_class wf hv
  obtain ⟨j,hj,jw⟩ := original_class wf hw
  refine ⟨k,hk,j,hj,kv,jw,?_⟩
  have transfer := exact_three_interactions wf hk hj
  rw [kv,jw] at transfer
  exact transfer.trans (shifted_interactions f v w)

theorem original_graph_embedding {f : CNF Nat} (wf : f.IsExactThreeDistinct) :
    ∃ encode : Nat → Nat, Set.InjOn encode {v | v ∈ f.vars} ∧
      ∀ v ∈ f.vars, ∀ w ∈ f.vars,
        Interacts (signed (reduceDistinct f)) (encode v) (encode w) ↔ Interacts f v w := by
  classical
  let label (v : Nat) : Choice :=
    if live : v ∈ f.vars then Classical.choose (original_class wf live) else (0,(0,false))
  have found {v : Nat} (live : v ∈ f.vars) :
      label v ∈ classes f ∧ (origin f (label v) false).2.1 = v+4 := by
    simpa only [label,dite_eq_left live] using Classical.choose_spec (original_class wf live)
  refine ⟨fun v => key (label v),?_,?_⟩
  · intro x hx y hy eq
    have same : label x = label y := key_injective eq
    have value := (origin_name_iff (found hx).1 (found hy).1 false false).mpr same
    rw [(found hx).2,(found hy).2] at value
    exact Nat.add_right_cancel value
  · intro x hx y hy
    have same := exact_three_interactions wf (found hx).1 (found hy).1
    rw [(found hx).2,(found hy).2] at same
    exact same.trans (shifted_interactions f x y)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
