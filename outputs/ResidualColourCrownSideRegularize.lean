import ResidualColourCrownSideThresholdNative

/-! Mirrored regional vertices share the exterior. A missing edge of a complete bipartite
chamber supplies exactly one degree to each copy, with no constraint on their common colour. -/
namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open CrownRecovery (neighbours degree mem_neighbours neighbours_unique minimum mem_minimum)

set_option maxHeartbeats 1000000

abbrev Site := Nat × Nat × Nat × Bool × Nat

def root (v : Nat) (side : Bool) : Site := (0,v,0,side,0)
def outer (v : Nat) : Site := (1,v,0,false,0)
def chamber (v slot : Nat) (side : Bool) (j : Nat) : Site := (2,v,slot,side,j)
def ballast (v : Nat) (side : Bool) (j : Nat) : Site := (3,v,0,side,j)

private abbrev tag (s : Site) := s.1
private abbrev owner (s : Site) := s.2.1
private abbrev slot (s : Site) := s.2.2.1
private abbrev side (s : Site) := s.2.2.2.1
private abbrev position (s : Site) := s.2.2.2.2

def name (s : Site) : Nat := Nat.pair (tag s)
  (Nat.pair (owner s) (Nat.pair (slot s) (Nat.pair (if side s then 1 else 0) (position s))))

theorem name_injective : Function.Injective name := by
  rintro ⟨t,v,k,b,i⟩ ⟨t',v',k',b',i'⟩ h
  simp only [name,Nat.pair_eq_pair] at h
  obtain ⟨rfl,rfl,rfl,h,rfl⟩ := h
  cases b <;> cases b' <;> simp_all

def target (g : Graph) : Nat := g.1.length + 2
def deficit (g : Graph) (v : Nat) : Nat := target g - degree g v

theorem degree_le_input (g : Graph) (v : Nat) : degree g v ≤ g.1.length :=
  (neighbours_unique g v).length_le_of_subset (fun _ h => (mem_neighbours.mp h).1)

theorem deficit_positive (g : Graph) (v : Nat) : 0 < deficit g v := by
  have bound := degree_le_input g v
  unfold deficit target
  omega

def bands (d : Nat) (f : Bool → Nat → Site) : List Site :=
  (List.range d).flatMap fun j => [f false j,f true j]

theorem mem_bands {d : Nat} {f : Bool → Nat → Site} {x : Site} :
    x ∈ bands d f ↔ ∃ b j,j < d ∧ x = f b j := by
  simp only [bands,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨j,hj,h | h⟩
    · exact ⟨false,j,hj,h⟩
    · exact ⟨true,j,hj,h⟩
  · rintro ⟨b,j,hj,rfl⟩
    exact ⟨j,hj,by cases b <;> simp⟩

def internalSites (g : Graph) (r : List Nat) : List Site := r.dedup.flatMap fun v =>
  root v false :: root v true :: (List.range (deficit g v)).flatMap fun k => bands (target g) (chamber v k)

def externalSites (g : Graph) (r : List Nat) : List Site :=
  (g.1.dedup.filter fun v => !r.contains v).flatMap fun v => outer v :: bands (target g + 1) (ballast v)

def sites (g : Graph) (r : List Nat) : List Site := internalSites g r ++ externalSites g r
def region (g : Graph) (r : List Nat) : List Nat := (internalSites g r).map name

theorem mem_internal {g : Graph} {r : List Nat} {s : Site} : s ∈ internalSites g r ↔
    (∃ v ∈ r,∃ b,s = root v b) ∨
    (∃ v ∈ r,∃ k < deficit g v,∃ b j,j < target g ∧ s = chamber v k b j) := by
  simp only [internalSites,List.mem_flatMap,List.mem_dedup,List.mem_cons,List.mem_range,mem_bands]
  constructor
  · rintro ⟨v,hv,first | last | extra⟩
    · exact .inl ⟨v,hv,false,first⟩
    · exact .inl ⟨v,hv,true,last⟩
    · obtain ⟨k,hk,b,j,hj,eq⟩ := extra
      exact .inr ⟨v,hv,k,hk,b,j,hj,eq⟩
  · rintro (⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩)
    · exact ⟨v,hv,by cases b <;> simp⟩
    · exact ⟨v,hv,.inr (.inr ⟨k,hk,b,j,hj,rfl⟩)⟩

theorem mem_external {g : Graph} {r : List Nat} {s : Site} : s ∈ externalSites g r ↔
    (∃ v ∈ g.1,v ∉ r ∧ s = outer v) ∨
    (∃ v ∈ g.1,v ∉ r ∧ ∃ b j,j < target g + 1 ∧ s = ballast v b j) := by
  simp only [externalSites,List.mem_flatMap,List.mem_filter,List.mem_dedup,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.contains_iff_mem,List.mem_cons,mem_bands]
  constructor
  · rintro ⟨v,⟨live,out⟩,same | ⟨b,j,hj,same⟩⟩
    · exact .inl ⟨v,live,out,same⟩
    · exact .inr ⟨v,live,out,b,j,hj,same⟩
  · rintro (⟨v,live,out,same⟩ | ⟨v,live,out,b,j,hj,same⟩)
    · exact ⟨v,⟨live,out⟩,.inl same⟩
    · exact ⟨v,⟨live,out⟩,.inr ⟨b,j,hj,same⟩⟩

theorem live_cases {g : Graph} {r : List Nat} {s : Site} : s ∈ sites g r ↔
    (∃ v ∈ r,∃ b,s = root v b) ∨
    (∃ v ∈ r,∃ k < deficit g v,∃ b j,j < target g ∧ s = chamber v k b j) ∨
    (∃ v ∈ g.1,v ∉ r ∧ s = outer v) ∨
    (∃ v ∈ g.1,v ∉ r ∧ ∃ b j,j < target g + 1 ∧ s = ballast v b j) := by
  simp only [sites,List.mem_append,mem_internal,mem_external,or_assoc]

theorem root_live {g : Graph} {r : List Nat} {v : Nat} (h : v ∈ r) (b : Bool) : root v b ∈ sites g r :=
  live_cases.mpr (.inl ⟨v,h,b,rfl⟩)

theorem chamber_live {g : Graph} {r : List Nat} {v k j : Nat} (h : v ∈ r)
    (slotLive : k < deficit g v) (b : Bool) (index : j < target g) : chamber v k b j ∈ sites g r :=
  live_cases.mpr (.inr (.inl ⟨v,h,k,slotLive,b,j,index,rfl⟩))

theorem outer_live {g : Graph} {r : List Nat} {v : Nat} (live : v ∈ g.1) (out : v ∉ r) : outer v ∈ sites g r :=
  live_cases.mpr (.inr (.inr (.inl ⟨v,live,out,rfl⟩)))

theorem ballast_live {g : Graph} {r : List Nat} {v j : Nat} (live : v ∈ g.1) (out : v ∉ r)
    (b : Bool) (index : j < target g + 1) : ballast v b j ∈ sites g r :=
  live_cases.mpr (.inr (.inr (.inr ⟨v,live,out,b,j,index,rfl⟩)))

def sourceEdge (g : Graph) (a b : Site) : Bool :=
  (decide (tag a < 2) && decide (tag b < 2)) &&
    (tag a == 1 || tag b == 1 || side a == side b) && adjacent g (owner a) (owner b)

def chamberPort (a b : Site) : Bool :=
  tag a == 0 && tag b == 2 && owner a == owner b && side a == side b && position b == 0

def chamberEdge (a b : Site) : Bool :=
  tag a == 2 && tag b == 2 && owner a == owner b && slot a == slot b && side a != side b &&
    (position a != 0 || position b != 0)

def ballastPort (a b : Site) : Bool :=
  tag a == 1 && tag b == 3 && owner a == owner b && !side b

def ballastEdge (a b : Site) : Bool :=
  tag a == 3 && tag b == 3 && owner a == owner b && side a != side b

def joined (g : Graph) (a b : Site) : Bool :=
  sourceEdge g a b || chamberPort a b || chamberPort b a || chamberEdge a b ||
    ballastPort a b || ballastPort b a || ballastEdge a b

theorem joined_symm (g : Graph) (a b : Site) : joined g a b = joined g b a := by
  have old : sourceEdge g a b = sourceEdge g b a := by
    apply Bool.eq_iff_iff.mpr
    simp only [sourceEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,adjacent_symm g (owner b) (owner a)]
    tauto
  have inner : chamberEdge a b = chamberEdge b a := by
    apply Bool.eq_iff_iff.mpr
    simp only [chamberEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    tauto
  have outside : ballastEdge a b = ballastEdge b a := by
    apply Bool.eq_iff_iff.mpr
    simp only [ballastEdge,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    tauto
  simp only [joined,old,inner,outside,Bool.or_comm,Bool.or_left_comm]

section SiteAdjacency

attribute [local simp] joined sourceEdge chamberPort chamberEdge ballastPort ballastEdge root outer chamber ballast
  tag owner slot side position

theorem root_root {g : Graph} {a b : Nat} {i j : Bool} : joined g (root a i) (root b j) = true ↔
    i = j ∧ adjacent g a b = true := by simp

theorem root_outer {g : Graph} {a b : Nat} {i : Bool} : joined g (root a i) (outer b) = true ↔
    adjacent g a b = true := by simp

theorem outer_outer {g : Graph} {a b : Nat} : joined g (outer a) (outer b) = true ↔
    adjacent g a b = true := by simp

theorem root_chamber {g : Graph} {a b k j : Nat} {i u : Bool} : joined g (root a i) (chamber b k u j) = true ↔
    a = b ∧ i = u ∧ j = 0 := by simp [and_assoc]

theorem chamber_chamber {g : Graph} {a b k l i j : Nat} {u v : Bool} :
    joined g (chamber a k u i) (chamber b l v j) = true ↔
      a = b ∧ k = l ∧ u ≠ v ∧ (i ≠ 0 ∨ j ≠ 0) := by simp [and_assoc]

theorem outer_ballast {g : Graph} {a b j : Nat} {i : Bool} : joined g (outer a) (ballast b i j) = true ↔
    a = b ∧ i = false := by simp

theorem ballast_ballast {g : Graph} {a b i j : Nat} {u v : Bool} :
    joined g (ballast a u i) (ballast b v j) = true ↔ a = b ∧ u ≠ v := by simp

theorem root_ballast (g : Graph) (a b j : Nat) (u v : Bool) :
    joined g (root a u) (ballast b v j) = false := by simp

theorem outer_chamber (g : Graph) (a b k j : Nat) (u : Bool) :
    joined g (outer a) (chamber b k u j) = false := by simp

theorem chamber_ballast (g : Graph) (a b k i j : Nat) (u v : Bool) :
    joined g (chamber a k u i) (ballast b v j) = false := by simp

end SiteAdjacency

def edges (g : Graph) (ns : List Site) : List Edge :=
  ns.flatMap fun x => (ns.filter (joined g x)).map fun y => (name x,name y)

def build (g : Graph) (r : List Nat) : Graph :=
  let ns := sites g r
  (ns.map name,edges g ns)

theorem built_live {g : Graph} {r : List Nat} {x : Nat} :
    x ∈ (build g r).1 ↔ ∃ s ∈ sites g r,x = name s := by
  simp only [build,List.mem_map,eq_comm]

theorem built_edge {g : Graph} {r : List Nat} {e : Edge} : e ∈ (build g r).2 ↔
    ∃ a ∈ sites g r,∃ b ∈ sites g r,joined g a b = true ∧ e = (name a,name b) := by
  simp only [build,edges,List.mem_flatMap,List.mem_map,List.mem_filter,eq_comm]
  exact ⟨fun ⟨a,ha,b,⟨hb,hit⟩,eq⟩ => ⟨a,ha,b,hb,hit,eq⟩,
    fun ⟨a,ha,b,hb,hit,eq⟩ => ⟨a,ha,b,⟨hb,hit⟩,eq⟩⟩

theorem built_scoped (g : Graph) (r : List Nat) : PairQuotient.ScopedEdges (build g r) := by
  intro e used
  obtain ⟨a,ha,b,hb,_,rfl⟩ := built_edge.mp used
  exact ⟨built_live.mpr ⟨a,ha,rfl⟩,built_live.mpr ⟨b,hb,rfl⟩⟩

theorem joined_exact {g : Graph} {r : List Nat} {a b : Site} (ha : a ∈ sites g r) (hb : b ∈ sites g r) :
    adjacent (build g r) (name a) (name b) = true ↔ joined g a b = true := by
  constructor
  · intro edge
    have direct {u v : Site} (h : (name u,name v) ∈ (build g r).2) : joined g u v = true := by
      obtain ⟨a,_,b,_,edge,eq⟩ := built_edge.mp h
      have h₁ := name_injective (congrArg Prod.fst eq)
      have h₂ := name_injective (congrArg Prod.snd eq)
      simpa only [← h₁,← h₂] using edge
    exact (adjacent_iff.mp edge).elim direct (fun back => (joined_symm ..).trans (direct back))
  · intro edge
    exact adjacent_iff.mpr (.inl (built_edge.mpr ⟨a,ha,b,hb,edge,rfl⟩))

def mapped (r : List Nat) (b : Bool) (v : Nat) : Site := if v ∈ r then root v b else outer v

theorem mapped_live {g : Graph} {r : List Nat} {v : Nat} (hv : v ∈ g.1) (b : Bool) : mapped r b v ∈ sites g r := by
  by_cases inside : v ∈ r
  · simpa [mapped,inside] using root_live (g := g) inside b
  · simpa [mapped,inside] using outer_live hv inside

theorem mapped_adjacent {g : Graph} {r : List Nat} {v w : Nat} (hv : v ∈ g.1) (hw : w ∈ g.1) (b : Bool) :
    adjacent (build g r) (name (mapped r b v)) (name (mapped r b w)) = true ↔ adjacent g v w = true := by
  rw [joined_exact (mapped_live hv b) (mapped_live hw b)]
  by_cases a : v ∈ r <;> by_cases c : w ∈ r
  · simp [mapped,a,c,root_root]
  · simp [mapped,a,c,root_outer]
  · rw [joined_symm]
    simp [mapped,a,c,root_outer,adjacent_symm g w v]
  · simp [mapped,a,c,outer_outer]

private def raisedColour (c : Fin 3) (b : Bool) : Fin 3 := c + if b then 2 else 1

private theorem raised_ne (c : Fin 3) (b : Bool) : raisedColour c b ≠ c := by fin_cases c <;> cases b <;> decide

private theorem raised_injective (c : Fin 3) : Function.Injective (raisedColour c) := by
  intro b d
  fin_cases c <;> cases b <;> cases d <;> decide

def extendColour (paint : Nat → Fin 3) (s : Site) : Fin 3 :=
  if tag s < 2 then paint (owner s) else raisedColour (paint (owner s)) (side s)

private theorem extend_root (paint : Nat → Fin 3) (v : Nat) (b : Bool) : extendColour paint (root v b) = paint v := rfl
private theorem extend_outer (paint : Nat → Fin 3) (v : Nat) : extendColour paint (outer v) = paint v := rfl

theorem site_owner_live {g : Graph} {r : List Nat} (contained : r ⊆ g.1) {s : Site}
    (h : s ∈ sites g r) : owner s ∈ g.1 := by
  rcases live_cases.mp h with ⟨v,hv,_,rfl⟩ | ⟨v,hv,_,_,_,_,_,rfl⟩ | ⟨v,hv,_,rfl⟩ | ⟨v,hv,_,_,_,_,rfl⟩
  · exact contained hv
  · exact contained hv
  · exact hv
  · exact hv

theorem joined_colour_of_source {g : Graph} {paint : Nat → Fin 3} {a b : Site}
    (source : sourceEdge g a b = true → paint (owner a) ≠ paint (owner b)) (edge : joined g a b = true) :
    extendColour paint a ≠ extendColour paint b := by
  have noPort {x y : Site} (small : tag x < 2) (large : ¬ tag y < 2) (eq : owner x = owner y) :
      extendColour paint x ≠ extendColour paint y := by
    simp only [extendColour,ite_eq_left small,ite_eq_right large,eq]
    exact (raised_ne _ _).symm
  have noSame {x y : Site} (largeX : ¬ tag x < 2) (largeY : ¬ tag y < 2)
      (eq : owner x = owner y) (off : side x ≠ side y) : extendColour paint x ≠ extendColour paint y := by
    simp only [extendColour,ite_eq_right largeX,ite_eq_right largeY,eq]
    exact fun same => off (raised_injective _ same)
  have cp {x y : Site} (h : chamberPort x y = true) : extendColour paint x ≠ extendColour paint y := by
    simp only [chamberPort,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨st,tt⟩,eq⟩,_⟩,_⟩ := h
    exact noPort (by omega) (by omega) eq
  have bp {x y : Site} (h : ballastPort x y = true) : extendColour paint x ≠ extendColour paint y := by
    simp only [ballastPort,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨st,tt⟩,eq⟩,_⟩ := h
    exact noPort (by omega) (by omega) eq
  simp only [joined,Bool.or_eq_true] at edge
  rcases edge with (((((old | cp₁) | cp₂) | inner) | bp₁) | bp₂) | outer_
  · have distinct := source old
    simp only [sourceEdge,Bool.and_eq_true] at old
    obtain ⟨⟨⟨first,second⟩,_⟩,_⟩ := old
    simp only [extendColour,ite_eq_left (of_decide_eq_true first),ite_eq_left (of_decide_eq_true second)]
    exact distinct
  · exact cp cp₁
  · exact (cp cp₂).symm
  · simp only [chamberEdge,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at inner
    obtain ⟨⟨⟨⟨⟨st,tt⟩,eq⟩,_⟩,off⟩,_⟩ := inner
    exact noSame (by omega) (by omega) eq off
  · exact bp bp₁
  · exact (bp bp₂).symm
  · simp only [ballastEdge,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at outer_
    obtain ⟨⟨⟨st,tt⟩,eq⟩,off⟩ := outer_
    exact noSame (by omega) (by omega) eq off

theorem joined_colour {g : Graph} {r : List Nat} (regionLive : r ⊆ g.1) {paint : Nat → Fin 3}
    (proper : Proper g paint) {a b : Site} (ha : a ∈ sites g r) (hb : b ∈ sites g r) (edge : joined g a b = true) :
    extendColour paint a ≠ extendColour paint b := by
  refine joined_colour_of_source (fun source => ?_) edge
  exact proper _ (site_owner_live regionLive ha) _ (site_owner_live regionLive hb)
    (Bool.and_eq_true_iff.mp source).2

theorem build_exact {g : Graph} {r : List Nat} (regionLive : r ⊆ g.1) :
    Colourable (build g r) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨fun v => paint (name (mapped r false v)),?_⟩
    intro a ha b hb edge
    exact proper _ (built_live.mpr ⟨_,mapped_live ha false,rfl⟩)
      _ (built_live.mpr ⟨_,mapped_live hb false,rfl⟩) ((mapped_adjacent ha hb false).mpr edge)
  · rintro ⟨paint,proper⟩
    classical
    let filled := Function.extend name (extendColour paint) (fun _ => 0)
    have onSite (s : Site) : filled (name s) = extendColour paint s := name_injective.extend_apply _ _ _
    refine ⟨filled,?_⟩
    intro a ha b hb edge
    obtain ⟨x,hx,rfl⟩ := built_live.mp ha
    obtain ⟨y,hy,rfl⟩ := built_live.mp hb
    rw [onSite,onSite]
    exact joined_colour regionLive proper hx hy ((joined_exact hx hy).mp edge)

end CanonicalResidual.ColourApexFold.CrownSideRegularize
