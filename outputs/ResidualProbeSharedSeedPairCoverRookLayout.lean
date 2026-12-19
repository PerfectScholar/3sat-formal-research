import ResidualProbeSharedSeedPairCoverCliqueRungBudget

/-! A proposed row-column placement of weighted cover vertices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery readWeight weightedWithin)
open CliqueRungs (edgeIn)

abbrev Cell := Nat × (Nat × Nat)
abbrev Layout := List Cell

def labels (cs : Layout) : List Nat := cs.map Prod.fst

def places (cs : Layout) : Edges := cs.map Prod.snd

def Good (cs : Layout) : Prop :=
  (labels cs).Nodup ∧ (places cs).Nodup ∧ ∀ c ∈ cs, c.2.1 < cs.length ∧ c.2.2 < cs.length

def shape (cs : Layout) : Bool :=
  ((labels cs).dedup.length == cs.length) &&
    (((places cs).dedup.length == cs.length) &&
      cs.all (fun c => decide (c.2.1 < cs.length) && decide (c.2.2 < cs.length)))

def conflict (a b : Cell) : Bool :=
  (a.1 != b.1) && ((a.2.1 == b.2.1) || (a.2.2 == b.2.2))

theorem conflict_iff {a b : Cell} :
    conflict a b = true ↔ a.1 ≠ b.1 ∧ (a.2.1 = b.2.1 ∨ a.2.2 = b.2.2) := by simp [conflict]

def byLabel (cs : Layout) (v : Nat) : Option Cell := cs.find? fun c => c.1 == v

def permitted (cs : Layout) (e : Nat × Nat) : Bool :=
  match byLabel cs e.1, byLabel cs e.2 with
  | some a, some b => conflict a b
  | _, _ => false

def check (g : Edges) (cs : Layout) : Bool :=
  shape cs && (g.all (permitted cs) &&
    cs.all (fun a => cs.all (fun b => !conflict a b || edgeIn g (a.1,b.1))))

theorem shape_exact {cs : Layout} : shape cs = true ↔ Good cs := by
  have guard {α : Type} [DecidableEq α] (l : List α) : l.dedup.length = l.length ↔ l.Nodup := by
    constructor
    · intro h
      have eq := (List.dedup_sublist l).eq_of_length h
      exact eq ▸ List.nodup_dedup _
    · intro h
      rw [List.dedup_eq_self.mpr h]
  simp [shape,Good,← guard,List.all_eq_true,labels,places]

theorem label_unique {cs : Layout} (good : Good cs) {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs)
    (same : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map good.1 ha hb same

theorem place_unique {cs : Layout} (good : Good cs) {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs)
    (same : a.2 = b.2) : a = b :=
  List.inj_on_of_nodup_map good.2.1 ha hb same

theorem byLabel_of_mem {cs : Layout} (good : Good cs) {c : Cell} (hc : c ∈ cs) :
    byLabel cs c.1 = some c := by
  cases found : byLabel cs c.1 with
  | none =>
    have absent := List.find?_eq_none.mp found c hc
    simp at absent
  | some a =>
    have ha := List.mem_of_find?_eq_some found
    have key := beq_iff_eq.mp (List.find?_some (p := fun x : Cell => x.1 == c.1) found)
    rw [label_unique good ha hc key]

theorem check_good {g : Edges} {cs : Layout} (found : check g cs = true) : Good cs :=
  shape_exact.mp (Bool.and_eq_true_iff.mp found).1

theorem checked_input {g : Edges} {cs : Layout} (found : check g cs = true) {e : Nat × Nat} (he : e ∈ g) :
    ∃ a ∈ cs, ∃ b ∈ cs, a.1 = e.1 ∧ b.1 = e.2 ∧ conflict a b = true := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp found).2).1 e he
  cases l : byLabel cs e.1 with
  | none => simp [permitted,l] at hit
  | some a =>
    cases r : byLabel cs e.2 with
    | none => simp [permitted,l,r] at hit
    | some b =>
      exact ⟨a,List.mem_of_find?_eq_some l,b,List.mem_of_find?_eq_some r,
        beq_iff_eq.mp (List.find?_some (p := (fun c : Cell => c.1 == e.1)) l),
        beq_iff_eq.mp (List.find?_some (p := (fun c : Cell => c.1 == e.2)) r),
        by simpa [permitted,l,r] using hit⟩

theorem checked_conflict {g : Edges} {cs : Layout} (found : check g cs = true)
    {a b : Cell} (ha : a ∈ cs) (hb : b ∈ cs) (collide : conflict a b = true) :
    (a.1,b.1) ∈ g ∨ (b.1,a.1) ∈ g := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp found).2).2
  have tested := List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb
  simpa [collide,edgeIn] using tested

def Matching (cs : Layout) (picked : Finset Cell) : Prop :=
  picked ⊆ cs.toFinset ∧
    ∀ a ∈ picked, ∀ b ∈ picked, (a.2.1 = b.2.1 ∨ a.2.2 = b.2.2) → a = b

def gain (weights : Edges) (picked : Finset Cell) : Nat :=
  ∑ c ∈ picked, readWeight weights c.1

def total (weights : Edges) (cs : Layout) : Nat :=
  CoverPlateau.listScore weights (labels cs)

theorem total_labels (weights : Edges) {cs : Layout} (good : Good cs) :
    (∑ v ∈ (labels cs).toFinset, readWeight weights v) = total weights cs := by
  exact (CoverPlateau.listScore_eq weights good.1).symm

theorem matching_gain (weights : Edges) {cs : Layout} (good : Good cs) {m : Finset Cell}
    (included : m ⊆ cs.toFinset) :
    (∑ v ∈ m.image Prod.fst, readWeight weights v) = gain weights m := by
  unfold gain
  apply Finset.sum_image
  intro a ha b hb same
  exact label_unique good (List.mem_toFinset.mp (included ha)) (List.mem_toFinset.mp (included hb)) same

theorem complement_cover {g : Edges} {cs : Layout} (valid : check g cs = true) {m : Finset Cell}
    (legal : Matching cs m) :
    edgeCover g ((labels cs).toFinset \ m.image Prod.fst) := by
  intro e he
  obtain ⟨a,ha,b,hb,leftLabel,rightLabel,collide⟩ := checked_input valid he
  obtain ⟨separate,share⟩ := conflict_iff.mp collide
  obtain ⟨x₀,y₀⟩ := e
  dsimp at leftLabel rightLabel
  subst x₀
  subst y₀
  by_cases x : a.1 ∈ m.image Prod.fst
  · right
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hb),?_⟩
    intro y
    obtain ⟨a',ha',eqA⟩ := Finset.mem_image.mp x
    obtain ⟨b',hb',eqB⟩ := Finset.mem_image.mp y
    have good := check_good valid
    have sameA := label_unique good (List.mem_toFinset.mp (legal.1 ha')) ha eqA
    have sameB := label_unique good (List.mem_toFinset.mp (legal.1 hb')) hb eqB
    subst a'
    subst b'
    exact separate (congrArg Prod.fst (legal.2 a ha' b hb' share))
  · left
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ha),x⟩

theorem omitted_matching {g : Edges} {cs : Layout} (valid : check g cs = true) {cover : Finset Nat}
    (hit : edgeCover g cover) :
    ∃ m, Matching cs m ∧ m.image Prod.fst = (labels cs).toFinset \ cover := by
  let m := cs.toFinset.filter fun c => c.1 ∉ cover
  have picked {c : Cell} : c ∈ m ↔ c ∈ cs ∧ c.1 ∉ cover := by simp [m]
  refine ⟨m,⟨fun c hc => List.mem_toFinset.mpr (picked.mp hc).1,?_⟩,?_⟩
  · intro a ha b hb conflicts
    obtain ⟨hereA,missingA⟩ := picked.mp ha
    obtain ⟨hereB,missingB⟩ := picked.mp hb
    by_contra different
    have keys : a.1 ≠ b.1 := fun eq => different (label_unique (check_good valid) hereA hereB eq)
    rcases checked_conflict valid hereA hereB (conflict_iff.mpr ⟨keys,conflicts⟩) with direction | reverse
    · exact ((hit (a.1,b.1) direction).resolve_left missingA |> missingB)
    · exact ((hit (b.1,a.1) reverse).resolve_left missingB |> missingA)
  · ext v
    constructor
    · rintro h
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨inside,missing⟩ := picked.mp hc
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem inside),missing⟩
    · rintro h
      obtain ⟨here,missing⟩ := Finset.mem_sdiff.mp h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp here)
      exact Finset.mem_image.mpr ⟨c,picked.mpr ⟨hc,missing⟩,rfl⟩

theorem weighted_reduction {q : WeightedQuery} {cs : Layout} (valid : check q.1.1 cs = true) :
    weightedWithin q ↔ ∃ m, Matching cs m ∧ total q.1.2 cs ≤ gain q.1.2 m + q.2 := by
  let ns := (labels cs).toFinset
  have good := check_good valid
  have sumPart {m : Finset Cell} (legal : Matching cs m) :
      (∑ x ∈ ns \ m.image Prod.fst, readWeight q.1.2 x) + gain q.1.2 m = total q.1.2 cs := by
    have inside : m.image Prod.fst ⊆ ns := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp (legal.1 ha)))
    rw [← matching_gain q.1.2 good legal.1,Finset.sum_sdiff inside,total_labels q.1.2 good]
  constructor
  · rintro ⟨cover,hit,budget⟩
    obtain ⟨m,legal,omitted⟩ := omitted_matching valid hit
    have notOutside : ns \ m.image Prod.fst ⊆ cover := by
      rw [omitted]
      intro x hx
      obtain ⟨used,absent⟩ := Finset.mem_sdiff.mp hx
      by_contra missing
      exact absent (Finset.mem_sdiff.mpr ⟨used,missing⟩)
    have smaller := (Finset.sum_le_sum_of_subset (f := readWeight q.1.2) notOutside).trans budget
    have sum := sumPart legal
    exact ⟨m,legal,by omega⟩
  · rintro ⟨m,legal,goodBudget⟩
    have sum := sumPart legal
    exact ⟨ns \ m.image Prod.fst,complement_cover valid legal,by omega⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
