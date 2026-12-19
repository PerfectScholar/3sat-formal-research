import ResidualSemanticSupportPrivateWitnessFusionHistoryTransport

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def blockKeys (bs : Block) : List Nat := bs.map Prod.snd

def sameKeys (xs ys : List Nat) : Bool :=
  xs.all ys.contains && ys.all xs.contains

private theorem same_keys_exact {xs ys : List Nat} :
    sameKeys xs ys = true ↔ ∀ k, k ∈ xs ↔ k ∈ ys := by
  simp only [sameKeys,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨a,b⟩ k => ⟨a k,b k⟩,fun h => ⟨fun k => (h k).mp,fun k => (h k).mpr⟩⟩

def sameEntry (a b : Entry) : Bool :=
  (key a == key b) && sameKeys (blockKeys a.1) (blockKeys b.1)

def sameLayout (es fs : Layout) : Bool :=
  (es.all fun a => fs.any (sameEntry a)) && (fs.all fun b => es.any (sameEntry b))

private theorem origin_live {ts : State} {es : Layout} {e : Entry} {c : Cell}
    (history : From ts es) (he : e ∈ es) (hc : c ∈ e.1) : c ∈ ts :=
  (origins_preserved history).mem_iff.mp (List.mem_flatMap.mpr ⟨e,he,hc⟩)

theorem same_entry_exact {ts : State} {es fs : Layout} {a b : Entry}
    (hs : From ts es) (ht : From ts fs) (ha : a ∈ es) (hb : b ∈ fs) :
    sameEntry a b = true ↔ Matches a b := by
  simp only [sameEntry,Bool.and_eq_true,beq_iff_eq,same_keys_exact]
  constructor
  · rintro ⟨leaders,origins⟩
    refine ⟨leaders,fun c => ?_⟩
    constructor
    · intro inA
      have seen : c.2 ∈ blockKeys a.1 := List.mem_map.mpr ⟨c,inA,rfl⟩
      obtain ⟨d,inB,keyed⟩ := List.mem_map.mp ((origins c.2).mp seen)
      have eq := root_cell_eq (root_keyed hs) (origin_live ht hb inB) (origin_live hs ha inA) keyed
      exact eq ▸ inB
    · intro inB
      have seen : c.2 ∈ blockKeys b.1 := List.mem_map.mpr ⟨c,inB,rfl⟩
      obtain ⟨d,inA,keyed⟩ := List.mem_map.mp ((origins c.2).mpr seen)
      have eq := root_cell_eq (root_keyed hs) (origin_live hs ha inA) (origin_live ht hb inB) keyed
      exact eq ▸ inA
  · intro paired
    refine ⟨paired.leader,fun k => ?_⟩
    simp only [blockKeys,List.mem_map]
    exact ⟨fun ⟨c,hc,eq⟩ => ⟨c,(paired.source c).mp hc,eq⟩,
      fun ⟨c,hc,eq⟩ => ⟨c,(paired.source c).mpr hc,eq⟩⟩

theorem same_layout_exact {ts : State} {es fs : Layout} (hs : From ts es) (ht : From ts fs) :
    sameLayout es fs = true ↔ SamePartition es fs := by
  simp only [sameLayout,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,SamePartition]
  constructor
  · rintro ⟨first,second⟩
    refine ⟨fun a ha => ?_,fun b hb => ?_⟩
    · obtain ⟨b,hb,m⟩ := first a ha
      exact ⟨b,hb,(same_entry_exact hs ht ha hb).mp m⟩
    · obtain ⟨a,ha,m⟩ := second b hb
      exact ⟨a,ha,(same_entry_exact ht hs hb ha).mp m⟩
  · rintro ⟨first,second⟩
    refine ⟨fun a ha => ?_,fun b hb => ?_⟩
    · obtain ⟨b,hb,m⟩ := first a ha
      exact ⟨b,hb,(same_entry_exact hs ht ha hb).mpr m⟩
    · obtain ⟨a,ha,m⟩ := second b hb
      exact ⟨a,ha,(same_entry_exact ht hs hb ha).mpr m⟩

theorem checked_routes {ts : State} {es fs : Layout} {cap : Nat} {b : Bool}
    (hs : From ts es) (ht : From ts fs) (checked : sameLayout es fs = true) :
    BoundedRoute cap es b ↔ BoundedRoute cap fs b :=
  partition_routes (history_valid hs) (history_valid ht) ((same_layout_exact hs ht).mp checked)

abbrev encEntry := encPair encState encCell
abbrev encLayout := encList encEntry

private theorem bits_append (a b : State) : bits (a ++ b) = bits a + bits b := by
  unfold bits
  simp only [length_encList,List.map_append,List.sum_append]

theorem layout_size (es : Layout) :
    (encLayout es).length = 4 * bits (origins es) + bits (state es) + 2 * es.length := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (encList encEntry (a :: es)).length =
      4 * bits (a.1 ++ origins es) + bits (a.2 :: state es) + 2 * (es.length + 1)
    simp only [encList_cons,List.length_append,length_frame,length_encPair,bits_append,bits_cons,weight]
    rw [show bits a.1 = (encState a.1).length from rfl, ih]
    omega

theorem history_size {ts : State} {es : Layout} (h : From ts es) :
    (encLayout es).length = 4 * bits ts + bits (state es) + 2 * es.length := by
  rw [layout_size,bits_perm (origins_preserved h)]

private abbrev U := encUnary
private abbrev S := encState
private abbrev T := encCell
private abbrev C := encEntry
private abbrev L := encLayout
private abbrev K := encList U
private abbrev P := encPair C C
private abbrev R := encPair L P

theorem state_poly : ComputableInPolyTime state L S := map (snd S T)

private theorem block_keys_poly : ComputableInPolyTime blockKeys S K :=
  map ((snd Join.encFactor U))

private theorem same_keys_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => sameKeys p.1 p.2) (encPair K K) encBool := by
  let source := fst K K
  let other := snd K K
  let ctx := fst (encPair K K) U
  let item := snd (encPair K K) U
  let one := allWithInput (test := fun (p : List Nat × List Nat) n => p.2.contains n)
    source (contains ctx.snd' item)
  let two := allWithInput (test := fun (p : List Nat × List Nat) n => p.1.contains n)
    other (contains ctx.fst' item)
  exact bool_and' one two

theorem same_entry_poly :
    ComputableInPolyTime (fun p : Entry × Entry => sameEntry p.1 p.2) P encBool := by
  let a := fst C C
  let b := snd C C
  let left := block_keys_poly.comp a.fst'
  let right := block_keys_poly.comp b.fst'
  exact bool_and' (beq a.snd'.snd' b.snd'.snd') (same_keys_poly.comp (left.prod right))

private theorem included_poly :
    ComputableInPolyTime (fun p : Layout × Layout => p.1.all (fun a => p.2.any (sameEntry a)))
      (encPair L L) encBool := by
  let outer := encPair L L
  let middle := encPair outer C
  let ctx := fst middle C
  let b := snd middle C
  let tests := same_entry_poly.comp (ctx.snd'.prod b)
  let row := anyWithInput (test := fun (p : (Layout × Layout) × Entry) e => sameEntry p.2 e)
    (fst outer C).snd' tests
  exact allWithInput (test := fun (p : Layout × Layout) a => p.2.any (sameEntry a)) (fst L L) row

theorem same_layout_poly :
    ComputableInPolyTime (fun p : Layout × Layout => sameLayout p.1 p.2) (encPair L L) encBool :=
  bool_and' included_poly (included_poly.comp ((snd L L).prod (fst L L)))

theorem seed_poly : ComputableInPolyTime seed S L :=
  map ((cons' (id' (encIn := T)) (const [])).prod id')

private theorem kept_poly :
    ComputableInPolyTime (fun p : Layout × (Entry × Entry) => kept p.1 p.2.1 p.2.2) R L := by
  let ctx := fst R C
  let item := snd R C
  let k := item.snd'.snd'
  let ends := ctx.snd'
  let off := bool_and' (bne k ends.fst'.snd'.snd') (bne k ends.snd'.snd'.snd')
  exact filterWithInput (test := fun (p : Layout × (Entry × Entry)) e =>
    (key e != key p.2.1) && (key e != key p.2.2)) (fst L P) off

theorem merge_poly :
    ComputableInPolyTime (fun p : Layout × (Entry × Entry) => merge p.1 p.2.1 p.2.2) R L := by
  let es := fst L P
  let ab := snd L P
  let all := listAppend' ab.fst'.fst' ab.snd'.fst'
  let current := state_poly.comp es
  let job := ab.fst'.snd'.prod ab.snd'.snd'
  let payload := summary_poly.comp (current.prod job)
  exact cons' (all.prod payload) kept_poly

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History
