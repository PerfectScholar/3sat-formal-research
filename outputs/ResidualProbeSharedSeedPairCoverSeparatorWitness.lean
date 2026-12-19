import ResidualProbeSharedSeedPairCoverSeparatorCoverage

/-! An oversized component yields a small connected set every valid cut must meet. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness

open Cslib.Logic.PL Cslib.Complexity Function
open DoubleCover.Tie.FixedPoint (Adjoins)
open CoverSeparator (remaining screen)
open CoverAdditive (Separated)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk Arc)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases representative)

inductive Tied (g : Edges) : List Nat → Prop
  | single (x : Nat) : Tied g [x]
  | attach {xs : List Nat} {x : Nat} : Tied g xs →
      (∃ y ∈ xs, Adjoins g y x) → Tied g (x :: xs)

theorem Tied.mono {g h : Edges} {xs : List Nat} (tied : Tied g xs) (sub : g ⊆ h) : Tied h xs := by
  induction tied with
  | single x => exact .single x
  | attach _ neighbor ih =>
    obtain ⟨y,hy,edge⟩ := neighbor
    exact .attach ih ⟨y,hy,edge.imp (sub ·) (sub ·)⟩

def chooseNeighbor (g : Edges) (seen : List Nat) : Option Nat :=
  (vertices g).find? fun x => !seen.contains x && seen.any (adjacent g x)

theorem chooseNeighbor_test {g : Edges} {seen : List Nat} {x : Nat} :
    (!seen.contains x && seen.any (adjacent g x)) = true ↔
      x ∉ seen ∧ ∃ y ∈ seen, Adjoins g y x := by
  have absent : (!seen.contains x) = true ↔ x ∉ seen := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  simp only [Bool.and_eq_true,absent,List.any_eq_true,WeightedTwins.adjacent_iff]
  exact and_congr_right fun _ => ⟨fun ⟨y,hy,edge⟩ => ⟨y,hy,edge.symm⟩,
    fun ⟨y,hy,edge⟩ => ⟨y,hy,edge.symm⟩⟩

theorem chooseNeighbor_some {g : Edges} {seen : List Nat} {x : Nat} (h : chooseNeighbor g seen = some x) :
    x ∈ vertices g ∧ x ∉ seen ∧ ∃ y ∈ seen, Adjoins g y x :=
  ⟨List.mem_of_find?_eq_some h,chooseNeighbor_test.mp
    (List.find?_some (p := fun x => !seen.contains x && seen.any (adjacent g x)) h)⟩

theorem chooseNeighbor_closed {g : Edges} {seen : List Nat} (h : chooseNeighbor g seen = none) :
    ∀ y ∈ seen, ∀ x, Adjoins g y x → x ∈ seen := by
  intro y hy x edge
  by_contra absent
  have active : x ∈ vertices g := vertices_iff.mpr
    (edge.elim (fun e => ⟨(y,x),e,.inr rfl⟩) (fun e => ⟨(x,y),e,.inl rfl⟩))
  exact (List.find?_eq_none.mp h x active) (chooseNeighbor_test.mpr ⟨absent,y,hy,edge⟩)

private theorem block_arc {g : Edges} {key u v : Nat}
    (here : u ∈ vertices (Components.block g (aliases g) key)) (edge : Arc g u v) :
    Arc (Components.block g (aliases g) key) u v := by
  have label := Components.block_vertex here
  rcases edge with h | h
  · exact .inl (Components.block_iff.mpr ⟨h,label⟩)
  · exact .inr (Components.block_iff.mpr ⟨h,(Components.edge_labels h).trans label⟩)

private theorem block_closed_all {g : Edges} {key root : Nat} {seen : List Nat}
    (subset : seen ⊆ vertices (Components.block g (aliases g) key)) (here : root ∈ seen)
    (closed : ∀ y ∈ seen, ∀ x, Adjoins (Components.block g (aliases g) key) y x → x ∈ seen) :
    vertices (Components.block g (aliases g) key) ⊆ seen := by
  have keeps {x : Nat} (path : Walk g root x) : x ∈ seen := by
    induction path with
    | refl => exact here
    | tail _ edge ih => exact closed _ ih _ (block_arc (subset ih) edge)
  exact fun _ hx => keeps (Components.block_connected (subset here) hx)

def extend (g : Edges) (seen : List Nat) : List Nat :=
  (chooseNeighbor g seen).elim seen (· :: seen)

def packet (cap : Nat) (g : Edges) : List Nat := (extend g)^[cap] ((vertices g).take 1)

private theorem packet_steps {g : Edges} {key : Nat} {cap : Nat}
    (large : cap < (vertices (Components.block g (aliases g) key)).length) :
    let h := Components.block g (aliases g) key
    let ans := packet cap h
    ans.length = cap+1 ∧ ans.Nodup ∧ ans ⊆ vertices h ∧ Tied h ans := by
  let h := Components.block g (aliases g) key
  have levels (i : Nat) (fit : i ≤ cap) :
      (packet i h).length = i+1 ∧ (packet i h).Nodup ∧ (packet i h) ⊆ vertices h ∧ Tied h (packet i h) := by
    induction i with
    | zero =>
      cases labels : vertices h with
      | nil =>
        rw [show (vertices (Components.block g (aliases g) key)).length = 0 from congrArg List.length labels] at large
        omega
      | cons x xs =>
        simp [packet,labels]
        exact Tied.single x
    | succ i ih =>
      obtain ⟨count,unique,within,linked⟩ := ih (by omega)
      let seen := packet i h
      change seen.length = i+1 at count
      have has : ∃ root, root ∈ seen := by
        cases board : seen with
        | nil => simp [board] at count
        | cons x xs => exact ⟨x,by simp⟩
      obtain ⟨root,there⟩ := has
      have equation : packet (i+1) h = extend h seen := by simp [packet,seen,iterate_succ_apply']
      rw [equation]
      cases found : chooseNeighbor h seen with
      | none =>
        have all := block_closed_all within there (chooseNeighbor_closed found)
        have long := (List.nodup_dedup _).length_le_of_subset all
        change (vertices h).length ≤ seen.length at long
        change cap < (vertices h).length at large
        omega
      | some x =>
        obtain ⟨here,absent,adj⟩ := chooseNeighbor_some found
        simpa only [extend,found,Option.elim_some,List.length_cons,count] using
          (show (x :: seen).length = (i+1)+1 ∧ (x :: seen).Nodup ∧
             (x :: seen) ⊆ vertices h ∧ Tied h (x :: seen) from
              ⟨by simp [count],List.nodup_cons.mpr ⟨absent,unique⟩,
                fun _ hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ here) (within ·),
                Tied.attach linked adj⟩)
  exact levels cap le_rfl

def largeBlock (cap : Nat) (g : Edges) : Option Edges :=
  (Components.split g).find? fun p => decide (cap < (vertices p).length)

def obstruction (cap : Nat) (g : Edges) (alive : List Nat) : Option (List Nat) :=
  if cap = 0 then alive.head?.map (fun x => [x])
  else (largeBlock cap (CoverPlateau.inner g alive)).map (packet cap)

structure Witness (cap : Nat) (g : Edges) (alive hit : List Nat) : Prop where
  exactSize : hit.length = cap+1
  unique : hit.Nodup
  inside : hit ⊆ alive
  connected : Tied g hit

theorem obstruction_some {cap : Nat} {g : Edges} {alive hit : List Nat}
    (h : obstruction cap g alive = some hit) : Witness cap g alive hit := by
  unfold obstruction at h
  split at h <;> rename_i zero
  · subst cap
    cases alive with
    | nil => simp at h
    | cons x tl =>
      have eq : [x] = hit := Option.some.inj h
      rw [← eq]
      exact ⟨rfl,by simp,fun _ mem => List.mem_cons.mpr (.inl (List.mem_singleton.mp mem)),Tied.single x⟩
  · let inner := CoverPlateau.inner g alive
    cases found : largeBlock cap inner with
    | none =>
      change (largeBlock cap inner).map (packet cap) = some hit at h
      simp [found] at h
    | some block =>
      change (largeBlock cap inner).map (packet cap) = some hit at h
      have eq : packet cap block = hit := by simpa [found] using h
      have insideBlock := List.mem_of_find?_eq_some found
      have large : cap < (vertices block).length :=
        of_decide_eq_true (List.find?_some
          (p := fun p : Edges => decide (cap < (vertices p).length)) found)
      obtain ⟨key,_,eqBlock⟩ := List.mem_map.mp insideBlock
      have blockShape : Components.block inner (aliases inner) key = block := eqBlock
      have exactPacket : (packet cap block).length = cap+1 ∧ (packet cap block).Nodup ∧
          (packet cap block) ⊆ vertices block ∧ Tied block (packet cap block) := by
        rw [← blockShape]
        exact packet_steps (blockShape.symm ▸ large)
      have sub : block ⊆ g := by
        intro e he
        rw [← blockShape] at he
        exact (CoverPlateau.mem_inner.mp (Components.block_iff.mp he).1).1
      rw [← eq]
      refine ⟨exactPacket.1,exactPacket.2.1,?_,exactPacket.2.2.2.mono sub⟩
      intro x hx
      obtain ⟨e,he,side⟩ := vertices_iff.mp (exactPacket.2.2.1 hx)
      rw [← blockShape] at he
      obtain ⟨_,a,b⟩ := CoverPlateau.mem_inner.mp (Components.block_iff.mp he).1
      rcases side with rfl | rfl
      · exact a
      · exact b

private theorem zero_parts {g : Edges} {alive : List Nat} :
    (CoverAdditive.parts g alive).all (fun p => decide (p.length ≤ 0)) = true ↔ alive = [] := by
  constructor
  · intro good
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have existsPart : x ∈ (CoverAdditive.parts g alive).flatten := by
      apply List.mem_toFinset.mp
      rw [CoverAdditive.parts_cover]
      exact List.mem_toFinset.mpr hx
    obtain ⟨part,member,there⟩ := List.mem_flatten.mp existsPart
    have empty : part = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
      (of_decide_eq_true (List.all_eq_true.mp good part member)))
    exact List.not_mem_nil (empty ▸ there)
  · rintro rfl
    have innerEmpty : CoverPlateau.inner g [] = [] := by simp [CoverPlateau.inner]
    rw [CoverAdditive.parts,innerEmpty]
    rfl

theorem obstruction_none {cap : Nat} {g : Edges} {alive : List Nat} :
    obstruction cap g alive = none ↔
      (CoverAdditive.parts g alive).all (fun p => decide (p.length ≤ cap)) = true := by
  by_cases zero : cap = 0
  · subst cap
    rw [zero_parts]
    cases alive <;> simp [obstruction]
  · have positive : 1 ≤ cap := Nat.one_le_iff_ne_zero.mpr zero
    rw [obstruction,ite_eq_right zero,Option.map_eq_none_iff,largeBlock,List.find?_eq_none]
    simp only [CoverAdditive.parts,CoverAdditive.partition,List.all_append,Bool.and_eq_true,
      List.all_map,List.all_eq_true,Function.comp_apply,decide_eq_true_eq]
    constructor
    · intro all
      exact ⟨fun p hp => Nat.le_of_not_gt (all p hp),
        fun _ _ => positive⟩
    · rintro ⟨all,_⟩ p hp test
      exact (Nat.not_lt_of_ge (all p hp)) test

private theorem parts_rel {g : Edges} {parts : List (List Nat)} {a b : List Nat}
    (apart : parts.Pairwise (Separated g)) (ha : a ∈ parts) (hb : b ∈ parts)
    (different : a ≠ b) : Separated g a b := by
  induction parts with
  | nil => simp at ha
  | cons x tail ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp ha with eq | here
    · subst a
      exact first b ((List.mem_cons.mp hb).resolve_left different.symm)
    · rcases List.mem_cons.mp hb with eq | later
      · subst b
        exact (first a here).symm
      · exact ih rest here later

theorem tied_part {g : Edges} {names xs : List Nat} (unique : names.Nodup)
    (connected : Tied g xs) (inside : xs ⊆ names) :
    ∃ p ∈ CoverAdditive.parts g names, xs ⊆ p := by
  have located {x : Nat} (hx : x ∈ names) :
      ∃ p ∈ CoverAdditive.parts g names, x ∈ p := by
    apply List.mem_flatten.mp
    apply List.mem_toFinset.mp
    rw [CoverAdditive.parts_cover]
    exact List.mem_toFinset.mpr hx
  induction connected with
  | single x =>
    obtain ⟨p,hp,hx⟩ := located (inside (List.mem_cons_self ..))
    exact ⟨p,hp,fun _ h => (List.mem_singleton.mp h).symm ▸ hx⟩
  | attach _ links ih =>
    obtain ⟨p,hp,sub⟩ := ih (fun _ h => inside (List.mem_cons_of_mem _ h))
    obtain ⟨q,hq,hx⟩ := located (inside (List.mem_cons_self ..))
    have same : q = p := by
      by_contra different
      obtain ⟨y,hy,edge⟩ := links
      exact (parts_rel (CoverAdditive.parts_separated unique) hp hq (Ne.symm different)).uncoupled
        y (sub hy) _ hx edge
    exact ⟨p,hp,fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ (same ▸ hx)) (sub ·)⟩

theorem witness_hits {cap : Nat} {g : Edges} {region alive xs cut : List Nat}
    (hit : Witness cap g alive xs) (inside : alive ⊆ region) (valid : screen cap g region cut = true) :
    ∃ x ∈ xs, x ∈ cut := by
  classical
  by_contra none
  let names := (remaining region cut.dedup).dedup
  have survives : xs ⊆ names := by
    intro x hx
    have away : x ∉ cut := fun h => none ⟨x,hx,h⟩
    change x ∈ (remaining region cut.dedup).dedup
    exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨inside (hit.inside hx),by simpa⟩)
  obtain ⟨p,hp,sub⟩ := tied_part (List.nodup_dedup _) hit.connected survives
  have big := hit.unique.length_le_of_subset sub
  have small := of_decide_eq_true (List.all_eq_true.mp valid p hp)
  have size := hit.exactSize
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SeparatorWitness
