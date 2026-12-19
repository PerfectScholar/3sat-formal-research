import ResidualProbeSharedSeedPairCoverSeparatorUniform

/-! Disjoint connected packets give a deletion lower bound and a cut when their union suffices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing

open Cslib.Logic.PL Cslib.Complexity Function
open CoverSeparator (screen)

inductive Pack (cap : Nat) (g : Edges) (region : List Nat) : Cuts → Prop where
  | nil : Pack cap g region []
  | push {before : Cuts} {hit : List Nat} :
      Pack cap g region before →
      Witness cap g (alive region before.flatten) hit →
      Pack cap g region (hit :: before)

theorem Pack.mem_witness {cap : Nat} {g : Edges} {region : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) {hit : List Nat} (there : hit ∈ pieces) :
    ∃ sub ⊆ region, Witness cap g sub hit := by
  induction pack with
  | nil => simp at there
  | push _ packet prior =>
    rcases List.mem_cons.mp there with rfl | rest
    · exact ⟨_,fun _ hx => (mem_alive.mp hx).1,packet⟩
    · exact prior rest

theorem Pack.width {cap : Nat} {g : Edges} {region : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) : pieces.flatten.length = pieces.length*(cap+1) := by
  induction pack with
  | nil => simp
  | push _ packet prior =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,packet.exactSize,prior,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem Pack.inside {cap : Nat} {g : Edges} {region : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) : pieces.flatten ⊆ region := by
  intro x hx
  obtain ⟨hit,there,mem⟩ := List.mem_flatten.mp hx
  obtain ⟨sub,inside,info⟩ := pack.mem_witness there
  exact inside (info.inside mem)

theorem Pack.nodup {cap : Nat} {g : Edges} {region : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) : pieces.flatten.Nodup := by
  induction pack with
  | nil => exact List.nodup_nil
  | push _ packet prior =>
    rw [List.flatten_cons,List.nodup_append]
    exact ⟨packet.unique,prior,fun x hx y hy eq => (mem_alive.mp (packet.inside hx)).2 (eq.symm ▸ hy)⟩

theorem Pack.lower_of_hits {cap : Nat} {g : Edges} {region : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) {cut : Finset Nat}
    (hits : ∀ hit ∈ pieces, ∃ x ∈ hit, x ∈ cut) : pieces.length ≤ cut.card := by
  induction pack generalizing cut with
  | nil => exact Nat.zero_le _
  | @push before hit _ packet prior =>
    obtain ⟨x,hx,hc⟩ := hits hit (List.mem_cons_self ..)
    have outside := (mem_alive.mp (packet.inside hx)).2
    have misses (h : List Nat) (there : h ∈ before) : ∃ y ∈ h, y ∈ cut.erase x := by
      obtain ⟨y,hy,member⟩ := hits h (List.mem_cons_of_mem _ there)
      have diff : y ≠ x := fun eq => outside (List.mem_flatten.mpr ⟨h,there,eq ▸ hy⟩)
      exact ⟨y,hy,Finset.mem_erase.mpr ⟨diff,member⟩⟩
    have lower := prior misses
    rw [Finset.card_erase_of_mem hc] at lower
    have positive := Finset.card_pos.mpr ⟨x,hc⟩
    simp only [List.length_cons]
    omega

theorem Pack.lower {cap : Nat} {g : Edges} {region cut : List Nat} {pieces : Cuts}
    (pack : Pack cap g region pieces) (valid : screen cap g region cut = true) :
    pieces.length ≤ cut.toFinset.card := by
  apply pack.lower_of_hits
  intro hit there
  obtain ⟨sub,inside,info⟩ := pack.mem_witness there
  obtain ⟨x,hx,member⟩ := witness_hits info inside valid
  exact ⟨x,hx,List.mem_toFinset.mpr member⟩

def addPacket (cap : Nat) (g : Edges) (region : List Nat) (pieces : Cuts) : Cuts :=
  (obstruction cap g (alive region pieces.flatten)).elim pieces (· :: pieces)

def collect (rounds cap : Nat) (g : Edges) (region : List Nat) : Cuts :=
  (addPacket cap g region)^[rounds] []

theorem collect_step (rounds cap : Nat) (g : Edges) (region : List Nat) :
    collect (rounds+1) cap g region = addPacket cap g region (collect rounds cap g region) := by
  simp only [collect,iterate_succ_apply']

theorem collect_pack (rounds cap : Nat) (g : Edges) (region : List Nat) :
    Pack cap g region (collect rounds cap g region) := by
  induction rounds with
  | zero => exact .nil
  | succ n prior =>
    rw [collect_step]
    unfold addPacket
    cases h : obstruction cap g (alive region (collect n cap g region).flatten) with
    | none => exact prior
    | some hit => exact .push prior (obstruction_some h)

theorem collect_count (rounds cap : Nat) (g : Edges) (region : List Nat) :
    (collect rounds cap g region).length ≤ rounds := by
  induction rounds with
  | zero => exact Nat.zero_le _
  | succ n prior =>
    rw [collect_step]
    unfold addPacket
    cases h : obstruction cap g (alive region (collect n cap g region).flatten) with
    | none => exact prior.trans (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ prior

theorem collect_full {rounds cap : Nat} {g : Edges} {region hit : List Nat}
    (next : obstruction cap g (alive region (collect rounds cap g region).flatten) = some hit) :
    (collect rounds cap g region).length = rounds := by
  induction rounds generalizing hit with
  | zero => rfl
  | succ n prior =>
    rw [collect_step] at next ⊢
    cases h : obstruction cap g (alive region (collect n cap g region).flatten) with
    | none =>
      simp [addPacket,h] at next
    | some p =>
      simp only [addPacket,h,Option.elim_some,List.length_cons,prior h]

def greedyCut (rounds cap : Nat) (g : Edges) (region : List Nat) : Option (List Nat) :=
  let cut := (collect rounds cap g region).flatten
  if screen cap g region cut then some cut else none

theorem greedyCut_some {rounds cap : Nat} {g : Edges} {region cut : List Nat}
    (found : greedyCut rounds cap g region = some cut) :
    cut.Nodup ∧ cut ⊆ region ∧ cut.length ≤ rounds*(cap+1) ∧ screen cap g region cut = true := by
  by_cases good : screen cap g region (collect rounds cap g region).flatten = true
  · have eq : (collect rounds cap g region).flatten = cut := by simpa [greedyCut,good] using found
    rw [← eq]
    have pack := collect_pack rounds cap g region
    exact ⟨pack.nodup,pack.inside,pack.width.le.trans (Nat.mul_le_mul_right _ (collect_count ..)),good⟩
  · simp [greedyCut,good] at found

theorem greedyCut_failure {rounds cap : Nat} {g : Edges} {region : List Nat}
    (failed : greedyCut rounds cap g region = none) :
    ∃ hit, obstruction cap g (alive region (collect rounds cap g region).flatten) = some hit ∧
      Pack cap g region (hit :: collect rounds cap g region) ∧
      (hit :: collect rounds cap g region).length = rounds+1 := by
  cases last : obstruction cap g (alive region (collect rounds cap g region).flatten) with
  | none =>
    have good := screen_obstruction.mpr last
    simp [greedyCut,good] at failed
  | some hit =>
    exact ⟨hit,rfl,.push (collect_pack ..) (obstruction_some last),congrArg Nat.succ (collect_full last)⟩

theorem greedyCut_lower {rounds cap : Nat} {g : Edges} {region cut : List Nat}
    (failed : greedyCut rounds cap g region = none) (valid : screen cap g region cut = true) :
    rounds+1 ≤ cut.toFinset.card := by
  obtain ⟨_,_,pack,count⟩ := greedyCut_failure failed
  exact count ▸ pack.lower valid

theorem greedyCut_vertex_lower {rounds cap : Nat} {g : Edges} {region : List Nat}
    (failed : greedyCut rounds cap g region = none) :
    (rounds+1)*(cap+1) ≤ region.dedup.length := by
  obtain ⟨_,_,pack,count⟩ := greedyCut_failure failed
  have size := pack.nodup.length_le_of_subset (fun _ h => List.mem_dedup.mpr (pack.inside h))
  rwa [pack.width,count] at size

theorem greedyCut_covers {rounds cap : Nat} {g : Edges} {region cut : List Nat}
    (small : cut.length ≤ rounds) (valid : screen cap g region cut = true) :
    (greedyCut rounds cap g region).isSome = true := by
  cases found : greedyCut rounds cap g region with
  | none =>
    have tooBig := greedyCut_lower found valid
    have cards := List.toFinset_card_le cut
    omega
  | some _ => rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness.Packing
