import ResidualTransversalPaddingGadget

/-! Install one private forced-selection gadget for each added option. -/
namespace CanonicalResidual.ConflictTransversal.Padding

open CanonicalResidual.ConflictTransversal

abbrev Key := Nat × Bool
abbrev Lift (V : Type) := V ⊕ (Key × Nat)

def label (key : Key) (n : Nat) : Lift V := Sum.inr (key,n)

def missing (B : List V) : List Bool :=
  (if B.length < 2 then [false] else []) ++ (if B.length < 3 then [true] else [])

def missingKeys (p : List V × Nat) : List Key := (missing p.1).map (fun b => (p.2,b))

def keys (g : Instance V) : List Key := g.1.zipIdx.flatMap missingKeys

def padBlock (p : List V × Nat) : List (Lift V) :=
  p.1.map Sum.inl ++ (missingKeys p).map (fun key => label key 12)

def gadgetBlocks (k : Key) : List (List (Lift V)) := fourBlocks.map (List.map (label k))

def mapEdge (f : V → W) (e : V × V) : W × W := (f e.1,f e.2)

def gadgetEdgesWith (edges : Edges) (k : Key) : List (Lift V × Lift V) := edges.map (mapEdge (label k))

def gadgetEdges (k : Key) : List (Lift V × Lift V) := gadgetEdgesWith links k

def padWith (edges : Edges) (g : Instance V) : Instance (Lift V) :=
  (g.1.zipIdx.map padBlock ++ (keys g).flatMap gadgetBlocks,
    g.2.map (mapEdge Sum.inl) ++ (keys g).flatMap (gadgetEdgesWith edges))

def pad (g : Instance V) : Instance (Lift V) := padWith links g

theorem padWith_edge {g : Instance V} {edges : Edges} {e : Lift V × Lift V} : e ∈ (padWith edges g).2 ↔
    (∃ old ∈ g.2, mapEdge Sum.inl old = e) ∨
      ∃ k ∈ keys g, ∃ part ∈ edges, mapEdge (label k) part = e := by
  simp only [padWith,List.mem_append,List.mem_map,List.mem_flatMap,gadgetEdgesWith]

theorem pad_edge {g : Instance V} {e : Lift V × Lift V} : e ∈ (pad g).2 ↔
    (∃ old ∈ g.2, mapEdge Sum.inl old = e) ∨
      ∃ k ∈ keys g, ∃ part ∈ links, mapEdge (label k) part = e :=
  padWith_edge

theorem pad_original_block {g : Instance V} {p : List V × Nat} (used : p ∈ g.1.zipIdx) :
    padBlock p ∈ (pad g).1 := List.mem_append_left _ (List.mem_map_of_mem used)

theorem pad_gadget_block {g : Instance V} {k : Key} {B : List Nat} (active : k ∈ keys g)
    (used : B ∈ fourBlocks) : B.map (label (V := V) k) ∈ (pad g).1 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,active,List.mem_map_of_mem used⟩)

def RejectsDummy (edges : Edges) : Prop :=
  ∀ pick : Nat → Bool, Meets pick fourBlocks → Independent pick edges → pick 12 = false

private theorem pad_local_forbidden {g : Instance V} {edges : Edges} {pick : Lift V → Bool}
    (rejects : RejectsDummy edges) (hits : Meets pick (padWith edges g).1)
    (indep : Independent pick (padWith edges g).2) {k : Key} (active : k ∈ keys g) :
    pick (label k 12) = false := by
  apply rejects (fun n => pick (label k n))
  · intro B used
    obtain ⟨w,where_,on⟩ := hits _ (pad_gadget_block active used)
    obtain ⟨v,inBlock,rfl⟩ := List.mem_map.mp where_
    exact ⟨v,inBlock,on⟩
  · intro e used on
    exact indep _ (padWith_edge.mpr (Or.inr ⟨k,active,e,used,rfl⟩)) on

theorem padWith_exact (g : Instance V) (edges : Edges) (rejects : RejectsDummy edges)
    (localModel : HasTransversal (fourBlocks,edges)) : HasTransversal (padWith edges g) ↔ HasTransversal g := by
  constructor
  · rintro ⟨pick,hits,indep⟩
    refine ⟨fun v => pick (.inl v),?_,?_⟩
    · intro B used
      obtain ⟨i,location⟩ := List.mem_iff_getElem?.mp used
      have indexed : (B,i) ∈ g.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr location
      obtain ⟨v,where_,on⟩ := hits _ (pad_original_block indexed)
      rcases List.mem_append.mp where_ with original | extra
      · obtain ⟨w,inB,rfl⟩ := List.mem_map.mp original
        exact ⟨w,inB,on⟩
      · obtain ⟨k,needed,rfl⟩ := List.mem_map.mp extra
        have active : k ∈ keys g := List.mem_flatMap.mpr ⟨(B,i),indexed,needed⟩
        have off := pad_local_forbidden rejects hits indep active
        rw [on] at off
        cases off
    · intro e used on
      exact indep _ (padWith_edge.mpr (Or.inl ⟨e,used,rfl⟩)) on
  · rintro ⟨pick,hits,indep⟩
    obtain ⟨inside,insideHits,insideIndependent⟩ := localModel
    let extended : Lift V → Bool := fun x => x.elim pick (fun p => inside p.2)
    refine ⟨extended,?_,?_⟩
    · intro B used
      rcases List.mem_append.mp used with original | extra
      · obtain ⟨⟨r,i⟩,indexed,rfl⟩ := List.mem_map.mp original
        have inInput := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed)
        obtain ⟨v,inBlock,on⟩ := hits r inInput
        exact ⟨.inl v,List.mem_append_left _ (List.mem_map_of_mem inBlock),on⟩
      · obtain ⟨k,_,gadgets⟩ := List.mem_flatMap.mp extra
        obtain ⟨r,inGadget,rfl⟩ := List.mem_map.mp gadgets
        obtain ⟨v,inBlock,on⟩ := insideHits r inGadget
        exact ⟨label k v,List.mem_map_of_mem inBlock,on⟩
    · intro e used on
      rcases padWith_edge.mp used with ⟨old,seen,rfl⟩ | ⟨k,_,part,seen,rfl⟩
      · exact indep old seen on
      · exact insideIndependent part seen on

theorem pad_exact (g : Instance V) : HasTransversal (pad g) ↔ HasTransversal g :=
  padWith_exact g links (fun _ => padding_forbidden) ⟨witness,witness_meets,witness_independent⟩

theorem padBlock_width {B : List V} {i : Nat} (nonempty : 0 < B.length) (bound : B.length ≤ 3) :
    (padBlock (B,i)).length = 3 := by
  have shape : B.length = 1 ∨ B.length = 2 ∨ B.length = 3 := by omega
  rcases shape with h | h | h <;> simp [padBlock,missingKeys,missing,h]

theorem pad_width (g : Instance V) (nonempty : ∀ B ∈ g.1, 0 < B.length)
    (width : ∀ B ∈ g.1, B.length ≤ 3) : ∀ B ∈ (pad g).1, B.length = 3 := by
  intro B used
  rcases List.mem_append.mp used with original | extra
  · obtain ⟨⟨r,i⟩,indexed,rfl⟩ := List.mem_map.mp original
    have seen := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed)
    exact padBlock_width (nonempty r seen) (width r seen)
  · obtain ⟨k,_,gadgets⟩ := List.mem_flatMap.mp extra
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp gadgets
    simpa only [List.length_map] using local_width r seen

def conflictingSingletons : Instance Nat := ([[0],[1]],[(0,1)])

theorem bare_padding_loses_rejection :
    HasTransversal (conflictingSingletons.1.zipIdx.map padBlock,
      conflictingSingletons.2.map (mapEdge Sum.inl)) ∧ ¬ HasTransversal (pad conflictingSingletons) := by
  constructor
  · let pick : Lift Nat → Bool := fun v => v.elim (fun _ => false) (fun _ => true)
    refine ⟨pick,?_,?_⟩
    · change ∀ B ∈ ([[.inl 0,label (0,false) 12,label (0,true) 12],
        [.inl 1,label (1,false) 12,label (1,true) 12]] : List (List (Lift Nat))), ∃ v ∈ B, pick v = true
      decide
    · change ∀ e ∈ ([(.inl 0,.inl 1)] : List (Lift Nat × Lift Nat)), pick e.1 = true → pick e.2 = false
      decide
  · intro sat
    obtain ⟨s,hits,independent⟩ := (pad_exact _).mp sat
    obtain ⟨v,left,pickLeft⟩ := hits [0] (by decide)
    obtain ⟨w,right,pickRight⟩ := hits [1] (by decide)
    have l := List.mem_singleton.mp left
    have r := List.mem_singleton.mp right
    subst v
    subst w
    have cannot := independent (0,1) (by decide) pickLeft
    simp [pickRight] at cannot

end CanonicalResidual.ConflictTransversal.Padding

#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_exact
#print axioms CanonicalResidual.ConflictTransversal.Padding.padWith_exact
#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_width
#print axioms CanonicalResidual.ConflictTransversal.Padding.bare_padding_loses_rejection
