import ResidualColourDegreePaddingGirth

/-! Attach a fresh copy of the bipartite template at each source vertex, identifying only its root. -/
namespace CanonicalResidual.ColourApexFold.DegreeAttachment

open DegreePaddingTemplate (span span_pos)
open TwoPortProjection.Discovery (neighbours mem_neighbours)

def width (d : Nat) : Nat := 2*span d

theorem width_pos (d : Nat) : 0 < width d := by
  have := span_pos d
  simp only [width]
  omega

def privateName (g : Graph) (d root j : Nat) : Nat := ApexLift.bound g + (width d*root+(j-1))

def image (g : Graph) (d root j : Nat) : Nat := if j = 0 then root else privateName g d root j

theorem image_root (g : Graph) (d root : Nat) : image g d root 0 = root := rfl

def encodedRoot (g : Graph) (d x : Nat) : Nat := (x-ApexLift.bound g)/width d

def encodedLocal (g : Graph) (d x : Nat) : Nat := (x-ApexLift.bound g)%width d+1

theorem image_high {g : Graph} {d root j : Nat} (localNotRoot : j ≠ 0) :
    ApexLift.bound g ≤ image g d root j := by
  simp only [image,localNotRoot,ite_false,privateName]
  omega

theorem image_below_iff {g : Graph} {d root j : Nat} (listed : root ∈ g.1) :
    image g d root j < ApexLift.bound g ↔ j = 0 := by
  constructor
  · intro low
    by_contra offRoot
    exact (Nat.not_le_of_gt low) (image_high offRoot)
  · rintro rfl
    exact ApexLift.below_bound listed

private theorem image_difference {g : Graph} {d root j : Nat} (offRoot : j ≠ 0) :
    image g d root j-ApexLift.bound g = width d*root+(j-1) := by
  simp [image,offRoot,privateName]

theorem decode_image_root {g : Graph} {d root j : Nat} (offRoot : j ≠ 0) (inside : j < width d) :
    encodedRoot g d (image g d root j) = root := by
  have remainder : j-1 < width d := by omega
  simp only [encodedRoot,image_difference offRoot,Nat.mul_add_div (width_pos d),
    Nat.div_eq_of_lt remainder,Nat.add_zero]

theorem decode_image_local {g : Graph} {d root j : Nat} (offRoot : j ≠ 0) (inside : j < width d) :
    encodedLocal g d (image g d root j) = j := by
  have remainder : j-1 < width d := by omega
  simp only [encodedLocal,image_difference offRoot,Nat.mul_add_mod,Nat.mod_eq_of_lt remainder]
  omega

theorem image_private_unique {g : Graph} {d u v i j : Nat} (inV : v ∈ g.1)
    (hi : i < width d) (hj : j < width d) (privateI : i ≠ 0) (same : image g d u i = image g d v j) :
    u = v ∧ i = j := by
  have privateJ : j ≠ 0 := by
    intro atRoot
    have lower := image_high (g := g) (d := d) (root := u) privateI
    have upper := (image_below_iff (j := j) (d := d) inV).mpr atRoot
    exact (Nat.not_le_of_gt upper) (same ▸ lower)
  exact ⟨(decode_image_root privateI hi).symm.trans
      ((congrArg (encodedRoot g d) same).trans (decode_image_root privateJ hj)),
    (decode_image_local privateI hi).symm.trans
      ((congrArg (encodedLocal g d) same).trans (decode_image_local privateJ hj))⟩

theorem image_injective {g : Graph} {d root i j : Nat} (listed : root ∈ g.1)
    (hi : i < width d) (hj : j < width d) (eq : image g d root i = image g d root j) : i = j := by
  by_cases offRoot : i ≠ 0
  · exact (image_private_unique listed hi hj offRoot eq).2
  by_cases otherPrivate : j ≠ 0
  · exact (image_private_unique listed hj hi otherPrivate eq.symm).2.symm
  omega

def localNames (g : Graph) (d root : Nat) : List Nat :=
  (List.range (width d-1)).map fun j => privateName g d root (j+1)

def localEdges (g : Graph) (d root : Nat) : List Edge :=
  (DegreePaddingTemplate.graph d).2.map fun e => (image g d root e.1,image g d root e.2)

def attach (d : Nat) (g : Graph) : Graph :=
  (g.1 ++ g.1.flatMap (localNames g d),g.2 ++ g.1.flatMap (localEdges g d))

theorem mem_localNames {g : Graph} {d v x : Nat} : x ∈ localNames g d v ↔
    ∃ j,0 < j ∧ j < width d ∧ x = image g d v j := by
  constructor
  · intro present
    obtain ⟨i,listed,rfl⟩ := List.mem_map.mp present
    have bound := List.mem_range.mp listed
    exact ⟨i+1,by omega,by omega,by simp [image]⟩
  · rintro ⟨i,positive,bound,rfl⟩
    have offRoot : i ≠ 0 := by omega
    have recover : i-1+1 = i := by omega
    simp only [localNames,image,offRoot,ite_false]
    exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [recover]⟩

theorem source_vertex {g : Graph} {d x : Nat} (listed : x ∈ g.1) : x ∈ (attach d g).1 :=
  List.mem_append_left _ listed

theorem lifted_vertex {g : Graph} {d v j : Nat} (root : v ∈ g.1) (small : j < width d) :
    image g d v j ∈ (attach d g).1 := by
  by_cases rootIndex : j = 0
  · subst j
    exact source_vertex root
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨v,root,mem_localNames.mpr ⟨j,by omega,small,rfl⟩⟩)

theorem listed_image {g : Graph} {d x : Nat} (listed : x ∈ (attach d g).1) :
    ∃ v ∈ g.1,∃ j < width d,x = image g d v j := by
  rcases List.mem_append.mp listed with original | added
  · exact ⟨x,original,0,width_pos d,rfl⟩
  · obtain ⟨v,hv,used⟩ := List.mem_flatMap.mp added
    obtain ⟨i,_,hi,eq⟩ := mem_localNames.mp used
    exact ⟨v,hv,i,hi,eq⟩

theorem mem_lifted_edge {g : Graph} {d v : Nat} {p : Edge} (root : v ∈ g.1)
    (edge : p ∈ (DegreePaddingTemplate.graph d).2) :
    (image g d v p.1,image g d v p.2) ∈ (attach d g).2 :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,root,List.mem_map_of_mem edge⟩)

theorem edge_cases {g : Graph} {d : Nat} {p : Edge} (used : p ∈ (attach d g).2) :
    p ∈ g.2 ∨ ∃ v ∈ g.1,∃ e ∈ (DegreePaddingTemplate.graph d).2,
      p = (image g d v e.1,image g d v e.2) := by
  rcases List.mem_append.mp used with old | newEdge
  · exact .inl old
  · obtain ⟨v,hv,rel⟩ := List.mem_flatMap.mp newEdge
    obtain ⟨e,he,eq⟩ := List.mem_map.mp rel
    exact .inr ⟨v,hv,e,he,eq.symm⟩

theorem attach_scope {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g) :
    SquareParityPadding.Scoped (attach d g) := by
  intro e used
  rcases edge_cases used with old | ⟨v,hv,p,hp,rfl⟩
  · exact ⟨source_vertex (scope e old).1,source_vertex (scope e old).2⟩
  · obtain ⟨a,b⟩ := DegreePaddingTemplate.graph_scope d p hp
    exact ⟨lifted_vertex hv (List.mem_range.mp a),lifted_vertex hv (List.mem_range.mp b)⟩

theorem lifted_adjacent {g : Graph} {d v a b : Nat} (root : v ∈ g.1)
    (edge : adjacent (DegreePaddingTemplate.graph d) a b = true) :
    adjacent (attach d g) (image g d v a) (image g d v b) = true := by
  apply adjacent_iff.mpr
  rcases adjacent_iff.mp edge with first | second
  · exact .inl (mem_lifted_edge root first)
  · exact .inr (mem_lifted_edge root second)

theorem source_adjacent {g : Graph} {d a b : Nat} (edge : adjacent g a b = true) :
    adjacent (attach d g) a b = true := by
  exact adjacent_iff.mpr ((adjacent_iff.mp edge).imp (List.mem_append_left _) (List.mem_append_left _))

theorem adjacency_cases {g : Graph} {d a b : Nat} (link : adjacent (attach d g) a b = true) :
    adjacent g a b = true ∨ ∃ v ∈ g.1,∃ i j,i < width d ∧ j < width d ∧
      adjacent (DegreePaddingTemplate.graph d) i j = true ∧
        a = image g d v i ∧ b = image g d v j := by
  rcases adjacent_iff.mp link with front | back
  · rcases edge_cases front with source | ⟨v,hv,p,hp,eq⟩
    · exact .inl (adjacent_iff.mpr (.inl source))
    · obtain ⟨i,j⟩ := DegreePaddingTemplate.graph_scope d p hp
      obtain ⟨aEq,bEq⟩ := Prod.mk.inj eq
      exact .inr ⟨v,hv,p.1,p.2,List.mem_range.mp i,List.mem_range.mp j,adjacent_iff.mpr (.inl hp),aEq,bEq⟩
  · rcases edge_cases back with source | ⟨v,hv,p,hp,eq⟩
    · exact .inl (adjacent_iff.mpr (.inr source))
    · obtain ⟨i,j⟩ := DegreePaddingTemplate.graph_scope d p hp
      obtain ⟨bEq,aEq⟩ := Prod.mk.inj eq
      exact .inr ⟨v,hv,p.2,p.1,List.mem_range.mp j,List.mem_range.mp i,adjacent_iff.mpr (.inr hp),aEq,bEq⟩

def liftColour (g : Graph) (d : Nat) (paint : Nat → Fin 3) (x : Nat) : Fin 3 :=
  if x < ApexLift.bound g then paint x else
    if encodedLocal g d x < span d then paint (encodedRoot g d x) else paint (encodedRoot g d x)+1

theorem liftColour_source {g : Graph} {d x : Nat} (paint : Nat → Fin 3) (listed : x ∈ g.1) :
    liftColour g d paint x = paint x := ite_eq_left (ApexLift.below_bound listed)

theorem liftColour_local {g : Graph} {d root j : Nat} (paint : Nat → Fin 3)
    (listed : root ∈ g.1) (small : j < width d) :
    liftColour g d paint (image g d root j) = if j < span d then paint root else paint root+1 := by
  by_cases rootIndex : j = 0
  · subst j
    rw [image_root,liftColour_source paint listed,ite_eq_left (span_pos d)]
  · rw [liftColour,ite_eq_right (Nat.not_lt_of_ge (image_high rootIndex)),
      decode_image_local rootIndex small,decode_image_root rootIndex small]

theorem attach_models_exact {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g)
    (paint : Nat → Fin 3) : Proper g paint ↔
      ∃ f : Nat → Fin 3,Proper (attach d g) f ∧ ∀ x ∈ g.1,f x = paint x := by
  constructor
  · intro fit
    refine ⟨liftColour g d paint,?_,fun x used => liftColour_source paint used⟩
    intro a _ b _ link
    rcases adjacency_cases link with old | ⟨v,hv,i,j,hi,hj,localLink,rfl,rfl⟩
    · have ends : a ∈ g.1 ∧ b ∈ g.1 := (adjacent_iff.mp old).elim
        (fun h => scope _ h) (fun h => And.symm (scope _ h))
      rw [liftColour_source paint ends.1,liftColour_source paint ends.2]
      exact fit a ends.1 b ends.2 old
    · rw [liftColour_local paint hv hi,liftColour_local paint hv hj]
      exact DegreePaddingTemplate.proper_from_root d (paint v) i (List.mem_range.mpr hi)
        j (List.mem_range.mpr hj) localLink
  · rintro ⟨f,good,agrees⟩ a ha b hb edge
    rw [← agrees a ha,← agrees b hb]
    exact good a (source_vertex ha) b (source_vertex hb) (source_adjacent edge)

theorem attach_exact {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g) :
    Colourable (attach d g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,good⟩
    exact ⟨paint,(attach_models_exact scope paint).mpr ⟨paint,good,fun _ _ => rfl⟩⟩
  · rintro ⟨paint,good⟩
    obtain ⟨f,valid,_⟩ := (attach_models_exact scope paint).mp good
    exact ⟨f,valid⟩

theorem attach_min_degree (d : Nat) (g : Graph) :
    ∀ x ∈ (attach d g).1, d ≤ (neighbours (attach d g) x).length := by
  intro x listed
  obtain ⟨v,hv,i,hi,rfl⟩ := listed_image listed
  let ns := neighbours (DegreePaddingTemplate.graph d) i
  have nodup : ns.Nodup := (List.nodup_dedup _).filter _
  have liftNodup : (ns.map (image g d v)).Nodup := nodup.map_on (by
    intro a ha b hb eq
    exact image_injective hv (List.mem_range.mp (mem_neighbours.mp ha).1)
      (List.mem_range.mp (mem_neighbours.mp hb).1) eq)
  have subset : ns.map (image g d v) ⊆ neighbours (attach d g) (image g d v i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨inTemplate,different,edge⟩ := mem_neighbours.mp hj
    have small := List.mem_range.mp inTemplate
    exact mem_neighbours.mpr ⟨lifted_vertex hv small,fun eq => different (image_injective hv small hi eq),
      lifted_adjacent hv edge⟩
  have enough := DegreePaddingTemplate.min_degree d i (List.mem_range.mpr hi)
  have after := liftNodup.length_le_of_subset subset
  simpa only [List.length_map] using enough.trans (by simpa only [List.length_map] using after)

end CanonicalResidual.ColourApexFold.DegreeAttachment
