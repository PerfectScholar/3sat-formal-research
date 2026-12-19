import ResidualChoiceFrontierBlockSummaryNative
import ResidualChoiceFrontierBlockSummaryStructure
import ResidualChoiceFrontierCutEvidence

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary.Examples

open Finset Relation

private def armIndex {n : Nat} (i : Fin (2*n)) : Fin n := ⟨i.val/2,by omega⟩
private def privateName {n : Nat} (i : Fin (2*n)) : Nat := (armIndex i).val+1
private def evenIndex {n : Nat} (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
private def oddIndex {n : Nat} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

@[simp] private theorem index_even {n : Nat} (i : Fin n) : armIndex (evenIndex i) = i := by
  apply Fin.ext
  simp [armIndex,evenIndex]

@[simp] private theorem index_odd {n : Nat} (i : Fin n) : armIndex (oddIndex i) = i := by
  apply Fin.ext
  change (2*i.val+1)/2 = i.val
  omega

private def wire (v : Nat) : Table := ([0,v],[[some false,some false],[some true,some true]])
private def pin (v : Nat) (b : Bool) : Table := ([v],[[some b]])

private def spokeFactor {n : Nat} (pins : Fin n → Bool) (i : Fin (2*n)) : Table :=
  if i.val%2 = 0 then wire (privateName i) else pin (privateName i) (pins (armIndex i))

def spokes {n : Nat} (pins : Fin n → Bool) : Network := List.ofFn (spokeFactor pins)

private theorem wire_present {n : Nat} (pins : Fin n → Bool) (j : Fin n) : wire (j.val+1) ∈ spokes pins := by
  refine List.mem_ofFn.mpr ⟨evenIndex j,?_⟩
  have even : (evenIndex j).val%2 = 0 := by change (2*j.val)%2 = 0; omega
  simp [spokeFactor,even,privateName]

private theorem pin_present {n : Nat} (pins : Fin n → Bool) (j : Fin n) : pin (j.val+1) (pins j) ∈ spokes pins := by
  refine List.mem_ofFn.mpr ⟨oddIndex j,?_⟩
  have odd : (oddIndex j).val%2 ≠ 0 := by change (2*j.val+1)%2 ≠ 0; omega
  simp [spokeFactor,odd,privateName]

theorem spokes_sat_iff {n : Nat} (pins : Fin n → Bool) : Sat (spokes pins) ↔ ∃ b,∀ j,pins j = b := by
  constructor
  · rintro ⟨a,valid⟩
    refine ⟨(a 0).getD false,?_⟩
    intro j
    have placed : a (j.val+1) = some (pins j) := by
      simpa [pin,eval] using valid _ (pin_present pins j)
    have gate := valid _ (wire_present pins j)
    have core : a 0 = some (pins j) := by
      cases val : pins j <;> simp [wire,eval,placed,val] at gate ⊢ <;> exact gate
    simp [core]
  · rintro ⟨b,same⟩
    refine ⟨fun _ => some b,?_⟩
    intro t used
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp used
    unfold spokeFactor
    split
    · cases b <;> simp [wire,eval]
    · simp [pin,eval,same]

theorem spokes_ready {n : Nat} (pins : Fin n → Bool) : ready 1 (spokes pins,[0]) = true := by
  apply ready_one_if_one_hidden
  intro t ht v hv w hw left right
  have notV : v ≠ 0 := fun eq => (mem_hidden.mp left).2 (by simp [eq])
  have notW : w ≠ 0 := fun eq => (mem_hidden.mp right).2 (by simp [eq])
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  unfold spokeFactor at hv hw
  split at hv
  · rename_i even
    rw [ite_eq_left even] at hw
    rcases List.mem_cons.mp hv with eq | hV
    · exact (notV eq).elim
    rcases List.mem_cons.mp hw with eq | hW
    · exact (notW eq).elim
    exact (List.mem_singleton.mp hV).trans (List.mem_singleton.mp hW).symm
  · rename_i odd
    rw [ite_eq_right odd] at hw
    exact (List.mem_singleton.mp hv).trans (List.mem_singleton.mp hw).symm

theorem spokes_decided {n : Nat} (pins : Fin n → Bool) :
    ∃ verdict, decideBlocks 1 1 (spokes pins) = some verdict ∧
      (verdict = true ↔ ∃ b,∀ j,pins j = b) := by
  have found : ∃ verdict, decideBlocks 1 1 (spokes pins) = some verdict := by
    apply decideBlocks_total.mpr
    by_cases empty : n = 0
    · subst n
      have nil : spokes pins = [] := List.length_eq_zero_iff.mp (by simp [spokes])
      refine ⟨[],List.nil_subset _,by decide,?_⟩
      rw [nil]
      decide +kernel
    · let j : Fin n := ⟨0,by omega⟩
      have seen : 0 ∈ names (spokes pins) :=
        mem_names.mpr ⟨wire (j.val+1),wire_present pins j,List.mem_cons_self⟩
      exact ⟨[0],fun _ h => (List.mem_singleton.mp h).symm ▸ seen,by decide,spokes_ready pins⟩
  obtain ⟨verdict,hit⟩ := found
  exact ⟨verdict,hit,(decideBlocks_exact hit).trans (spokes_sat_iff pins)⟩

theorem spoke_controls :
    decideBlocks 1 1 (spokes (n := 4) (fun _ => true)) = some true ∧
    decideBlocks 1 1 (spokes (n := 4) (fun i => i.val == 0)) = some false ∧
    decideBlocks 0 1 (spokes (n := 4) (fun _ => true)) = none := by
  decide +kernel

def spokeScopes (n : Nat) : CutCatalogue.Scopes (2*n) := fun i =>
  if i.val%2 = 0 then {0,privateName i} else {privateName i}

private theorem mem_scope {n : Nat} {i : Fin (2*n)} {v : Nat} :
    v ∈ spokeScopes n i ↔ v = privateName i ∨ (v = 0 ∧ i.val%2 = 0) := by
  by_cases even : i.val%2 = 0 <;> simp [spokeScopes,even,or_comm]

theorem matching_scopes {n : Nat} (pins : Fin n → Bool) (i : Fin (2*n)) :
    CutCatalogue.asScopes (spokes pins) (Fin.cast (by simp [spokes]) i) = spokeScopes n i := by
  have here : (spokes pins).get (Fin.cast (by simp [spokes]) i) = spokeFactor pins i := by
    simp [spokes]
    exact congrArg (spokeFactor pins) (Fin.ext rfl)
  unfold CutCatalogue.asScopes
  rw [here]
  by_cases even : i.val%2 = 0 <;> simp [spokeFactor,spokeScopes,even,wire,pin]

theorem distinct_scopes (n : Nat) : Function.Injective (spokeScopes n) := by
  intro i j same
  have left : privateName i ∈ spokeScopes n j := same ▸ mem_scope.mpr (Or.inl rfl)
  have nonzero : privateName i ≠ 0 := by simp [privateName]
  have namesAgree : privateName i = privateName j := (mem_scope.mp left).resolve_right (fun h => nonzero h.1)
  have evenAgree : i.val%2 = 0 ↔ j.val%2 = 0 := by
    have parity (k : Fin (2*n)) : 0 ∈ spokeScopes n k ↔ k.val%2 = 0 := by
      rw [mem_scope]
      simp [privateName]
    rw [← parity i,← parity j,same]
  apply Fin.ext
  change i.val/2+1 = j.val/2+1 at namesAgree
  omega

theorem private_occurs_twice {n : Nat} (j : Fin n) :
    (CutCatalogue.incident (spokeScopes n) (j.val+1)).card = 2 := by
  have shape : CutCatalogue.incident (spokeScopes n) (j.val+1) = {evenIndex j,oddIndex j} := by
    ext i
    simp only [CutCatalogue.incident,mem_filter,mem_univ,true_and,mem_scope,Nat.succ_ne_zero,
      false_and,or_false,mem_insert,mem_singleton]
    constructor
    · intro same
      change j.val+1 = i.val/2+1 at same
      by_cases parity : i.val%2 = 0
      · exact Or.inl (Fin.ext (by change i.val = 2*j.val; omega))
      · exact Or.inr (Fin.ext (by change i.val = 2*j.val+1; omega))
    · rintro (rfl | rfl) <;> simp [privateName]
  have different : evenIndex j ≠ oddIndex j := by
    intro same
    have eq := congrArg Fin.val same
    change 2*j.val = 2*j.val+1 at eq
    omega
  simp [shape,different]

private theorem joined {n : Nat} {i j : Fin (2*n)} {v : Nat}
    (hi : v ∈ spokeScopes n i) (hj : v ∈ spokeScopes n j) :
    ReflTransGen (CutCatalogue.Overlap (spokeScopes n) ∅) i j :=
  .single ⟨v,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,hj⟩,notMem_empty _⟩⟩

private theorem spoke_connected (n : Nat) : CutCatalogue.Connected (spokeScopes n) := by
  intro i j
  let p := evenIndex (armIndex i)
  let q := evenIndex (armIndex j)
  have pp : privateName p = privateName i := by simp [p,privateName]
  have qq : privateName q = privateName j := by simp [q,privateName]
  have pEven : p.val%2 = 0 := by change (2*(armIndex i).val)%2 = 0; omega
  have qEven : q.val%2 = 0 := by change (2*(armIndex j).val)%2 = 0; omega
  have left : ReflTransGen (CutCatalogue.Overlap (spokeScopes n) ∅) i p :=
    joined (mem_scope.mpr (Or.inl rfl)) (mem_scope.mpr (Or.inl pp.symm))
  have center : ReflTransGen (CutCatalogue.Overlap (spokeScopes n) ∅) p q :=
    joined (mem_scope.mpr (Or.inr ⟨rfl,pEven⟩)) (mem_scope.mpr (Or.inr ⟨rfl,qEven⟩))
  have right : ReflTransGen (CutCatalogue.Overlap (spokeScopes n) ∅) q j :=
    joined (mem_scope.mpr (Or.inl qq.symm)) (mem_scope.mpr (Or.inl rfl))
  exact left.trans (center.trans right)

private def wholeArms {n : Nat} (chosen : Finset (Fin n)) : CutCatalogue.Cut (2*n) :=
  univ.filter fun i => armIndex i ∈ chosen

private theorem wholeArms_inj (n : Nat) : Function.Injective (wholeArms (n := n)) := by
  intro p q equal
  ext j
  have which : ∀ s : Finset (Fin n),evenIndex j ∈ wholeArms s ↔ j ∈ s := by
    intro s
    simp [wholeArms]
  rw [← which p,← which q,equal]

private theorem wholeArms_boundary {n : Nat} (chosen : Finset (Fin n)) :
    CutCatalogue.boundary (spokeScopes n) (wholeArms chosen) ⊆ {0} := by
  intro v both
  by_contra off
  have nonzero : v ≠ 0 := by simpa using off
  obtain ⟨i,hi,here⟩ := mem_biUnion.mp (mem_inter.mp both).1
  obtain ⟨j,hj,there⟩ := mem_biUnion.mp (mem_inter.mp both).2
  have onI := (mem_scope.mp here).resolve_right (fun h => nonzero h.1)
  have onJ := (mem_scope.mp there).resolve_right (fun h => nonzero h.1)
  have arms : armIndex i = armIndex j := Fin.ext (Nat.succ.inj (onI.symm.trans onJ))
  have selected := (mem_filter.mp hi).2
  exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,arms ▸ selected⟩)

theorem spoke_catalogue_lower (n cap : Nat) (positive : 1 ≤ cap) :
    2^n ≤ (CutCatalogue.catalogue (spokeScopes n) cap).card := by
  let masks := (univ : Finset (Fin n)).powerset
  let cuts := masks.image wholeArms
  have count : cuts.card = 2^n := by
    rw [card_image_of_injective _ (wholeArms_inj n),card_powerset]
    simp only [card_univ,Fintype.card_fin]
  have sub : cuts ⊆ CutCatalogue.catalogue (spokeScopes n) cap := by
    intro s used
    obtain ⟨m,_,rfl⟩ := mem_image.mp used
    apply CutCatalogue.catalogue_complete (spoke_connected n)
    exact (card_le_card (wholeArms_boundary m)).trans (by simpa using positive)
  exact count ▸ card_le_card sub

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary.Examples
