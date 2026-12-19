import ResidualProbeSharedSeedPairCoverComponentBandStall
import ResidualProbeSharedSeedPairCoverRookInducedClaw

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open DoubleCover.Tie.FixedPoint (Adjoins)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Arc Walk)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut (remove mem_remove)
open ComplementJoin (complement mem_complement)
open ComplementBridge (mirror withoutPair)
open TwinQuotient (WeightedQuery)

structure Reservoir (cap : Nat) (g : Edges) (bank : List Nat) : Prop where
  independent : ∀ x ∈ bank, ∀ y ∈ bank, x ≠ y → ¬ Adjoins g x y
  room : ∀ x ∈ vertices g, ∃ candidates : List Nat,
    candidates.Nodup ∧ cap+1 < candidates.length ∧
      ∀ z ∈ candidates, z ∈ bank ∧ (x,z) ∈ complement g

private def remaining (g : Edges) (cut : List Nat) : List Nat :=
  (vertices g).filter fun x => !cut.contains x

private theorem mem_remaining {g : Edges} {cut : List Nat} {x : Nat} :
    x ∈ remaining g cut ↔ x ∈ vertices g ∧ x ∉ cut := by simp [remaining]

private theorem walk_mono {a b : Nat} {es fs : Edges} (sub : es ⊆ fs) (walk : Walk es a b) : Walk fs a b := by
  induction walk with
  | refl => exact .refl
  | tail _ arc ih => exact ih.tail (arc.imp (fun h => sub h) (fun h => sub h))

private theorem fresh {cap : Nat} {g : Edges} {bank cut : List Nat} (r : Reservoir cap g bank)
    (short : cut.length ≤ cap+1) {x : Nat} (live : x ∈ vertices g) :
    ∃ z ∈ bank, (x,z) ∈ complement g ∧ z ∉ cut := by
  obtain ⟨choices,unique,large,usable⟩ := r.room x live
  by_contra missing
  have covered : choices ⊆ cut := by
    intro z hz
    by_contra outside
    exact missing ⟨z,(usable z hz).1,(usable z hz).2,outside⟩
  exact (Nat.not_lt_of_ge ((unique.length_le_of_subset covered).trans short)) large

private theorem edge_after_cut {cap : Nat} {g : Edges} {bank cut : List Nat} (r : Reservoir cap g bank)
    (short : cut.length ≤ cap+1) {x : Nat} (live : x ∈ remaining g cut) :
    ∃ z ∈ bank, z ∈ remaining g cut ∧ (x,z) ∈ CoverPlateau.inner (complement g) (remaining g cut) := by
  obtain ⟨z,inBank,edge,uncut⟩ := fresh r short (mem_remaining.mp live).1
  have zLive := mem_remaining.mpr ⟨(mem_complement.mp edge).2.1,uncut⟩
  exact ⟨z,inBank,zLive,CoverPlateau.mem_inner.mpr ⟨edge,live,zLive⟩⟩

theorem complement_walk {cap : Nat} {g : Edges} {bank cut : List Nat} (r : Reservoir cap g bank)
    (short : cut.length ≤ cap+1) {x y : Nat} (liveX : x ∈ vertices g) (liveY : y ∈ vertices g)
    (keepX : x ∉ cut) (keepY : y ∉ cut) :
    Walk (CoverPlateau.inner (complement g) (remaining g cut)) x y := by
  obtain ⟨a,aBank,aLive,xa⟩ := edge_after_cut r short (mem_remaining.mpr ⟨liveX,keepX⟩)
  obtain ⟨b,bBank,bLive,yb⟩ := edge_after_cut r short (mem_remaining.mpr ⟨liveY,keepY⟩)
  have piece : Walk (CoverPlateau.inner (complement g) (remaining g cut)) a b := by
    by_cases same : a = b
    · subst b; exact .refl
    · exact .single (.inl (CoverPlateau.mem_inner.mpr
        ⟨mem_complement.mpr ⟨(mem_remaining.mp aLive).1,(mem_remaining.mp bLive).1,same,
          r.independent a aBank b bBank same⟩,aLive,bLive⟩))
  exact (Relation.ReflTransGen.single (.inl xa)).trans (piece.trans (.single (.inr yb)))

private theorem all_remaining_active {cap : Nat} {g : Edges} {bank cut : List Nat} (r : Reservoir cap g bank)
    (short : cut.length ≤ cap+1) (x : Nat) :
    x ∈ vertices (CoverPlateau.inner (complement g) (remaining g cut)) ↔ x ∈ remaining g cut := by
  constructor
  · intro active
    obtain ⟨e,edge,side⟩ := vertices_iff.mp active
    obtain ⟨_,l,h⟩ := CoverPlateau.mem_inner.mp edge
    exact side.elim (· ▸ l) (· ▸ h)
  · intro live
    obtain ⟨z,_,_,xz⟩ := edge_after_cut r short live
    exact vertices_iff.mpr ⟨(x,z),xz,.inl rfl⟩

private theorem complement_parts_small {cap : Nat} {g : Edges} {bank cut : List Nat}
    (r : Reservoir cap g bank) (short : cut.length ≤ cap+1) :
    (CoverAdditive.parts (complement g) (remaining g cut)).length ≤ 1 := by
  let names := remaining g cut
  let h := CoverPlateau.inner (complement g) names
  by_cases empty : names = []
  · change (CoverAdditive.parts (complement g) names).length ≤ 1
    rw [empty]
    have filtered : CoverPlateau.inner (complement g) [] = [] := by simp [CoverPlateau.inner]
    change (CoverAdditive.partition (CoverPlateau.inner (complement g) []) []).length ≤ 1
    rw [filtered]
    decide +kernel
  · obtain ⟨seed,present⟩ := List.exists_mem_of_ne_nil names empty
    have connected : Components.split h = [h] := by
      apply RookInducedClaw.split_one (seed := seed) ((all_remaining_active r short seed).mpr present)
      intro x active
      have hx := mem_remaining.mp ((all_remaining_active r short x).mp active)
      have hs := mem_remaining.mp present
      exact complement_walk r short hs.1 hx.1 hs.2 hx.2
    have isolates : CoverAdditive.isolated h names = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨seen,absent⟩ := CoverAdditive.mem_isolated.mp hx
      exact absent ((all_remaining_active r short x).mpr seen)
    change ((Components.split h).map vertices ++ (CoverAdditive.isolated h names).map (fun x => [x])).length ≤ 1
    simp [connected,isolates]

theorem no_small_complement_lobes {cap : Nat} {g : Edges} {bank cut : List Nat}
    (r : Reservoir cap g bank) (short : cut.length ≤ cap) :
    (ComplementSeparator.lobes (ComplementSeparator.input g) cut).length ≤ 1 :=
  complement_parts_small r (short.trans (Nat.le_succ _))

theorem complement_blocks_small {cap : Nat} {g : Edges} {bank : List Nat} (r : Reservoir cap g bank) :
    (ComplementJoin.blocks g).length ≤ 1 := by
  simpa [ComplementJoin.blocks,remaining] using complement_parts_small (cut := []) r (by simp)

theorem no_complement_bridges {cap : Nat} {g : Edges} {bank : List Nat} (r : Reservoir cap g bank) :
    ComplementBridge.bridges (complement g) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e seen
  obtain ⟨present,_,blocked⟩ := ComplementBridge.mem_bridges.mp seen
  obtain ⟨left,right,different,_⟩ := mem_complement.mp present
  obtain ⟨z,_,first,freshY⟩ := fresh (cut := [e.2]) r (by simp) left
  have zInfo := mem_complement.mp first
  have zDiff : z ≠ e.2 := fun eq => freshY (List.mem_singleton.mpr eq)
  have pass : (e.1,z) ∈ withoutPair (complement g) e := by
    refine mem_remove.mpr ⟨first,?_⟩
    cases e
    simp [mirror,zDiff,different]
  have tail : Walk (CoverPlateau.inner (complement g) (remaining g [e.1])) z e.2 :=
    complement_walk r (by simp) zInfo.2.1 right
      (fun h => zInfo.2.2.1 (List.mem_singleton.mp h).symm)
      (fun h => different (List.mem_singleton.mp h).symm)
  have lifted : Walk (withoutPair (complement g) e) z e.2 := by
    apply walk_mono _ tail
    intro f hf
    obtain ⟨edge,x,y⟩ := CoverPlateau.mem_inner.mp hf
    have left := (mem_remaining.mp x).2
    have right := (mem_remaining.mp y).2
    apply mem_remove.mpr
    refine ⟨edge,?_⟩
    intro h
    rcases List.mem_cons.mp h with eq | remaining
    · exact left (by simp [eq])
    · have eq := List.mem_singleton.mp remaining
      exact right (by simp [eq,mirror])
  exact blocked ((Relation.ReflTransGen.single (.inl pass)).trans lifted)

theorem bridge_blocks_small {cap : Nat} {g : Edges} {bank : List Nat} (r : Reservoir cap g bank) :
    (ComplementBridge.blocks g).length ≤ 1 := by
  unfold ComplementBridge.blocks ComplementBridge.blocksAfter
  dsimp only
  rw [no_complement_bridges r]
  have retained : ComplementBridge.retained (complement g) [] = complement g := by
    simp [ComplementBridge.retained,ComplementBridge.marks,remove]
  rw [retained]
  exact complement_blocks_small r

theorem no_independent_join {cap : Nat} {g : Edges} {bank : List Nat}
    (r : Reservoir cap g bank) (nonempty : g ≠ []) : IndependentJoin.discover g = none := by
  cases found : IndependentJoin.discover g with
  | none => rfl
  | some side =>
    exfalso
    have valid := IndependentJoin.discover_valid found
    obtain ⟨a,chosen⟩ := List.exists_mem_of_ne_nil side valid.nonempty
    have same : ∀ x y, Arc (complement g) x y → side.contains x = side.contains y := by
      intro x y link
      have stable {u v : Nat} (e : (u,v) ∈ complement g) :
          side.contains u = side.contains v := by
        obtain ⟨liveU,liveV,_,missing⟩ := mem_complement.mp e
        by_cases insideU : u ∈ side <;> by_cases insideV : v ∈ side
        · simp [insideU,insideV]
        · exact (missing (valid.complete u insideU v
            (IndependentJoin.mem_outside.mpr ⟨liveV,insideV⟩))).elim
        · have cross := valid.complete v insideV u (IndependentJoin.mem_outside.mpr ⟨liveU,insideU⟩)
          exact (missing (cross.elim Or.inr Or.inl)).elim
        · simp [insideU,insideV]
      exact link.elim stable (fun rev => (stable rev).symm)
    have all (x : Nat) (hx : x ∈ vertices g) : x ∈ side := by
      have base := complement_walk (cut := []) r (by simp) (valid.active chosen) hx (by simp) (by simp)
      have lifted : Walk (complement g) a x :=
        walk_mono (fun _ h => (CoverPlateau.mem_inner.mp h).1) base
      have eq := ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.walk_eq
        side.contains same lifted
      exact List.contains_iff_mem.mp (eq ▸ List.contains_iff_mem.mpr chosen)
    obtain ⟨e,edge⟩ := List.exists_mem_of_ne_nil g nonempty
    exact valid.independent e edge
      ⟨all e.1 (vertices_iff.mpr ⟨e,edge,.inl rfl⟩),all e.2 (vertices_iff.mpr ⟨e,edge,.inr rfl⟩)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall
