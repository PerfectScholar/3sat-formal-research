import ResidualProbeSharedSeedGrouped
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Card

/-! Disjoint input groups force a separate minimal record for every independent choice. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Grouped

open Cslib.Logic.PL

abbrev Choice (n m : Nat) := Fin n → Fin m

def options (m i : Nat) : List Nat := (List.range m).map (Nat.pair i)
def disjointGroups (n m : Nat) : Groups := (List.finRange n).map (fun i => options m i.val)
def selected {n m : Nat} (w : Choice n m) : Clause Nat :=
  (List.finRange n).map (fun i => input (Nat.pair i.val (w i).val))
def label {n m : Nat} (w : Choice n m) : Support := (selected w).toFinset

theorem selected_iff {n m : Nat} {w : Choice n m} {l : Lit} :
    l ∈ label w ↔ ∃ i : Fin n,input (Nat.pair i.val (w i).val) = l := by
  simp only [label,selected,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and]

theorem label_card {n m : Nat} (w : Choice n m) : (label w).card = n := by
  have injective : Function.Injective (fun i : Fin n => input (Nat.pair i.val (w i).val)) := by
    intro i j same
    exact Fin.ext (Nat.pair_eq_pair.mp (input_injective same)).1
  have same : label w = Finset.univ.image (fun i : Fin n => input (Nat.pair i.val (w i).val)) := by
    ext l
    simp only [selected_iff,Finset.mem_image,Finset.mem_univ,true_and]
  rw [same,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]

theorem label_injective (n m : Nat) : Function.Injective (label : Choice n m → Support) := by
  intro w v same
  funext i
  have used : input (Nat.pair i.val (w i).val) ∈ label w := selected_iff.mpr ⟨i,rfl⟩
  rw [same] at used
  obtain ⟨j,equal⟩ := selected_iff.mp used
  obtain ⟨idx,slot⟩ := Nat.pair_eq_pair.mp (input_injective equal)
  have aligned : j = i := Fin.ext idx
  subst j
  exact Fin.ext slot.symm

theorem label_external {n m : Nat} (w : Choice n m) {s : Support} (sub : s ⊆ label w) : external s.toList := by
  intro l used
  obtain ⟨i,hi⟩ := selected_iff.mp (sub (Finset.mem_toList.mp used))
  exact ⟨Nat.pair i.val (w i).val,hi.symm⟩

theorem external_distinct {pins : Clause Nat} (unique : pins.Nodup) (geometry : external pins) :
    (pins.map Prod.fst).Nodup := by
  apply unique.map_on
  intro a ha b hb same
  obtain ⟨u,rfl⟩ := geometry a ha
  obtain ⟨v,rfl⟩ := geometry b hb
  change 4*u = 4*v at same
  rw [show u = v by omega]

theorem chosen_hits {n m : Nat} (w : Choice n m) : check (disjointGroups n m) (label w).toList = true := by
  apply check_iff.mpr
  intro g used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact ⟨Nat.pair i.val (w i).val,List.mem_map.mpr ⟨(w i).val,List.mem_range.mpr (w i).isLt,rfl⟩,
    Finset.mem_toList.mpr (selected_iff.mpr ⟨i,rfl⟩)⟩

theorem hitting_subset_eq {n m : Nat} (w : Choice n m) {s : Support} (sub : s ⊆ label w)
    (accept : check (disjointGroups n m) s.toList = true) : s = label w := by
  apply Finset.Subset.antisymm sub
  intro l used
  obtain ⟨i,rfl⟩ := selected_iff.mp used
  have there : options m i.val ∈ disjointGroups n m := List.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨u,inside,found⟩ := check_iff.mp accept _ there
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
  obtain ⟨j,equal⟩ := selected_iff.mp (sub (Finset.mem_toList.mp found))
  obtain ⟨idx,slot⟩ := Nat.pair_eq_pair.mp (input_injective equal)
  have aligned : j = i := Fin.ext idx
  subst j
  rw [slot]
  exact Finset.mem_toList.mp found

theorem check_choice_iff {n m : Nat} {pins : Clause Nat} :
    check (disjointGroups n m) pins = true ↔ ∃ w : Choice n m,label w ⊆ pins.toFinset := by
  constructor
  · intro hitAll
    have witness (i : Fin n) : ∃ a : Fin m,input (Nat.pair i.val a.val) ∈ pins := by
      have group : options m i.val ∈ disjointGroups n m := List.mem_map.mpr ⟨i,by simp,rfl⟩
      obtain ⟨u,offered,present⟩ := check_iff.mp hitAll _ group
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp offered
      exact ⟨⟨a,List.mem_range.mp ha⟩,present⟩
    let w : Choice n m := fun i => Classical.choose (witness i)
    refine ⟨w,?_⟩
    intro l used
    obtain ⟨i,rfl⟩ := selected_iff.mp used
    exact List.mem_toFinset.mpr (Classical.choose_spec (witness i))
  · rintro ⟨w,found⟩
    apply check_iff.mpr
    intro g used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact ⟨Nat.pair i.val (w i).val,List.mem_map.mpr ⟨(w i).val,List.mem_range.mpr (w i).isLt,rfl⟩,
      List.mem_toFinset.mp (found (selected_iff.mpr ⟨i,rfl⟩))⟩

def choices (n m : Nat) : Finset Support := (Finset.univ : Finset (Choice n m)).image label

theorem choices_card (n m : Nat) : (choices n m).card = m^n := by
  simp only [choices,Finset.card_image_of_injective _ (label_injective n m),Finset.card_univ,Fintype.card_fun,Fintype.card_fin]

def coreVocabulary (gs : Groups) : Support := vocabulary (core gs) [gs.flatten.map input]

private theorem chosen_in_vocab {n m : Nat} (w : Choice n m) (f : CNF Nat) :
    label w ⊆ vocabulary f [(disjointGroups n m).flatten.map input] := by
  intro l h
  obtain ⟨i,rfl⟩ := selected_iff.mp h
  have used : Nat.pair i.val (w i).val ∈ (disjointGroups n m).flatten := List.mem_flatten.mpr
    ⟨options m i.val,List.mem_map.mpr ⟨i,by simp,rfl⟩,List.mem_map.mpr ⟨(w i).val,List.mem_range.mpr (w i).isLt,rfl⟩⟩
  exact vocabulary_path _ (List.mem_singleton.mpr rfl) (List.mem_toFinset.mpr (List.mem_map_of_mem used))

def coreTable (n m : Nat) : Table := compile n (coreVocabulary (disjointGroups n m)) (core (disjointGroups n m))

theorem min_label_present {n m : Nat} (w : Choice n m) :
    (chainLit (disjointGroups n m).length,label w) ∈ Minimum.minimal (coreTable n m) := by
  let gs := disjointGroups n m
  have geometry := label_external w (fun _ h => h)
  have deduction : Derives (core gs) (label w).toList (chainLit gs.length) :=
    (derives_exact geometry).mpr (chosen_hits w)
  have placed : (label w).toList.toFinset ⊆ coreVocabulary gs := by
    rw [Finset.toList_toFinset]
    exact chosen_in_vocab w (core gs)
  obtain ⟨t,sub,used⟩ := compile_complete (cap := n) (vocab := coreVocabulary gs)
    (fun _ hr _ hl => vocabulary_source _ _ hr hl) placed
    (by simp [label_card]) deduction
  have tSub : t ⊆ label w := by simpa using sub
  have tEq : t = label w := hitting_subset_eq w tSub
    ((derives_exact (label_external w tSub)).mp (compile_sound used))
  subst t
  refine Minimum.minimal_iff.mpr ⟨used,?_⟩
  rintro ⟨s,less,present⟩
  have eq : s = label w := hitting_subset_eq w less.subset
    ((derives_exact (label_external w less.subset)).mp (compile_sound present))
  exact (Finset.ssubset_iff_subset_ne.mp less).2 eq

theorem count_minimal_labels (n m : Nat) : m^n ≤
    (bucket (Minimum.minimal (coreTable n m)) (chainLit (disjointGroups n m).length)).card := by
  have included : choices n m ⊆ bucket (Minimum.minimal (coreTable n m)) (chainLit (disjointGroups n m).length) := by
    intro s hs
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
    exact bucket_iff.mpr (min_label_present w)
  have many := Finset.card_le_card included
  simpa only [choices_card] using many

def externalUniverse (gs : Groups) : Support := (gs.flatten.map input).toFinset

theorem exact_external_minima (n m : Nat) :
    (bucket (Minimum.minimal (coreTable n m)) (chainLit (disjointGroups n m).length)).filter
      (fun s => s ⊆ externalUniverse (disjointGroups n m)) = choices n m := by
  ext s
  rw [Finset.mem_filter,bucket_iff]
  constructor
  · rintro ⟨present,inside⟩
    have geometry : external s.toList := by
      intro l used
      obtain ⟨u,_,same⟩ := List.mem_map.mp (List.mem_toFinset.mp (inside (Finset.mem_toList.mp used)))
      exact ⟨u,same.symm⟩
    have hitAll := (derives_exact geometry).mp (compile_sound (Minimum.minimal_subset _ present))
    obtain ⟨w,sub⟩ := check_choice_iff.mp hitAll
    rw [Finset.toList_toFinset] at sub
    have equal := Minimum.minimal_irredundant (coreTable n m) _ _ _ (min_label_present w) present sub
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,equal⟩
  · intro offered
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp offered
    refine ⟨min_label_present w,?_⟩
    intro l used
    obtain ⟨i,rfl⟩ := selected_iff.mp used
    have group : options m i.val ∈ disjointGroups n m := List.mem_map.mpr ⟨i,by simp,rfl⟩
    have choiceIn : Nat.pair i.val (w i).val ∈ options m i.val := List.mem_map.mpr ⟨(w i).val,List.mem_range.mpr (w i).isLt,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨options m i.val,group,choiceIn⟩))

def Represents (gs : Groups) (cap : Nat) (cached : Finset Support) : Prop :=
  ∀ p : Clause Nat,external p → (p.map Prod.fst).Nodup → p.toFinset.card ≤ cap →
    ((∃ s ∈ cached,s ⊆ p.toFinset) ↔ Probe.scan 0 ((blocked gs).restrictList p) = true)

theorem choices_represent (n m cap : Nat) : Represents (disjointGroups n m) cap (choices n m) := by
  intro p geometry distinct _
  rw [scan_exact geometry distinct,check_choice_iff]
  constructor
  · rintro ⟨s,hs,sub⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨w,sub⟩
  · rintro ⟨w,sub⟩
    exact ⟨label w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,sub⟩

theorem refutation_label_required {n m : Nat} {cached : Finset Support} (exactly : Represents (disjointGroups n m) n cached)
    (w : Choice n m) : label w ∈ cached := by
  have result {s : Support} (sub : s ⊆ label w) :
      (∃ t ∈ cached,t ⊆ s) ↔ check (disjointGroups n m) s.toList = true := by
    have geometry := label_external w sub
    have distinct := external_distinct (Finset.nodup_toList _) geometry
    have small : s.toList.toFinset.card ≤ n := by
      rw [Finset.toList_toFinset,← label_card w]
      exact Finset.card_le_card sub
    have answer := exactly s.toList geometry distinct small
    rwa [Finset.toList_toFinset,scan_exact geometry distinct] at answer
  obtain ⟨s,used,sub⟩ := (result (fun _ h => h)).mpr (chosen_hits w)
  have accepts := (result sub).mp ⟨s,used,fun _ h => h⟩
  exact hitting_subset_eq w sub accepts ▸ used

theorem count_conflict_records {n m : Nat} {cached : Finset Support} (exactly : Represents (disjointGroups n m) n cached) :
    m^n ≤ cached.card := by
  have included : (Finset.univ : Finset (Choice n m)).image label ⊆ cached := by
    intro s hs
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
    exact refutation_label_required exactly w
  have many := Finset.card_le_card included
  simpa only [Finset.card_image_of_injective _ (label_injective n m),Finset.card_univ,Fintype.card_fun,Fintype.card_fin] using many

def blockedTable (n m : Nat) : Table :=
  let gs := disjointGroups n m
  compile n (vocabulary (blocked gs) [gs.flatten.map input]) (blocked gs)

def conflictCache (n m : Nat) : Finset Support := conflicts n (Minimum.minimal (blockedTable n m))

theorem conflict_cache_represents (n m : Nat) : Represents (disjointGroups n m) n (conflictCache n m) := by
  let gs := disjointGroups n m
  intro p geometry distinct _
  constructor
  · rintro ⟨s,used,sub⟩
    obtain ⟨_,l,left,right,one,two,rfl⟩ := conflicts_iff.mp used
    have a : left ⊆ p.toFinset := Finset.subset_union_left.trans sub
    have b : right ⊆ p.toFinset := Finset.subset_union_right.trans sub
    have weaken {l : Lit} {t : Support} (h : t ⊆ p.toFinset) (d : Derives (blocked gs) t.toList l) :
        Derives (blocked gs) p l := d.mono (fun _ hx => List.mem_toFinset.mp (h (Finset.mem_toList.mp hx)))
    exact clash_implies_scan (blocked_unique _) distinct (.inr ⟨l,
      weaken a (compile_sound (Minimum.minimal_subset _ one)),weaken b (compile_sound (Minimum.minimal_subset _ two))⟩)
  · intro conflict
    rw [scan_exact geometry distinct] at conflict
    obtain ⟨w,inPins⟩ := check_choice_iff.mp conflict
    have yes := chosen_hits w
    let goal := chainLit gs.length
    have left : Derives (blocked gs) (label w).toList goal :=
      prefix_derives (fun _ h => List.mem_append_left _ h) le_rfl (by simpa [gs] using yes)
    have right : Derives (blocked gs) (label w).toList (opposite goal) :=
      .row (r := [opposite goal]) (List.mem_append_right _ (by simp [goal])) (by simp) (by simp)
    have ready {l : Lit} (d : Derives (blocked gs) (label w).toList l) :
        ∃ t ⊆ label w,(l,t) ∈ Minimum.minimal (blockedTable n m) := by
      have placed := chosen_in_vocab w (blocked gs)
      obtain ⟨t,sub,h⟩ := compile_complete (cap := n)
        (fun _ hr _ hl => vocabulary_source (blocked gs) [gs.flatten.map input] hr hl)
        (by simpa [gs] using placed) (by simp [label_card]) d
      obtain ⟨s,less,saved⟩ := Minimum.minimal_covers (blockedTable n m) l t h
      exact ⟨s,less.trans (by simpa using sub),saved⟩
    obtain ⟨a,ha,first⟩ := ready left
    obtain ⟨b,hb,last⟩ := ready right
    have joined := Finset.union_subset ha hb
    have small := (Finset.card_le_card joined).trans_eq (label_card w)
    exact ⟨a ∪ b,conflicts_iff.mpr ⟨small,goal,a,b,first,last,rfl⟩,joined.trans inPins⟩

theorem conflict_cache_count (n m : Nat) : m^n ≤ (conflictCache n m).card :=
  count_conflict_records (conflict_cache_represents n m)

theorem explicit_conflict_list_count (n m : Nat) :
    let gs := disjointGroups n m
    m^n ≤ (Minimum.Lists.cache n (blocked gs,[gs.flatten.map input])).2.length := by
  let gs := disjointGroups n m
  let q : ListTable.Input := (blocked gs,[gs.flatten.map input])
  let known := (Minimum.Lists.cache n q).2
  change m^n ≤ known.length
  have distinct : (ListTable.names q).Nodup := List.nodup_dedup _
  have inside := (Minimum.Lists.trace n (ListTable.prepare q) distinct (ListTable.fuel n (ListTable.prepare q))).2.1
  change Minimum.Lists.reduce n (ListTable.prepare q) ⊆ ListTable.lineBank n (ListTable.names q) at inside
  have eq : ListTable.supports known = conflictCache n m := by
    change ListTable.supports (ListTable.conflictsOf n (ListTable.names q) (Minimum.Lists.reduce n (ListTable.prepare q))) = _
    rw [ListTable.conflicts_view distinct (fun _ h => (ListTable.bank_iff.mp (inside h)).2.2),Minimum.Lists.reduce_view]
    rfl
  have size : (ListTable.supports known).card ≤ known.length := by
    unfold ListTable.supports
    exact (List.toFinset_card_le _).trans_eq (List.length_map ..)
  rw [eq] at size
  exact (conflict_cache_count n m).trans size

theorem disjoint_row_count (n m : Nat) : (blocked (disjointGroups n m)).length = 2+n+n*m := by
  rw [row_count]
  simp [disjointGroups,options,List.map_map,Function.comp_def,List.map_const',List.sum_replicate]

end CanonicalResidual.Probe.SharedSeedConsequences.Grouped
