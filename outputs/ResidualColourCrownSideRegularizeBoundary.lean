import ResidualColourCrownSideRegularizeReach
import ResidualColourCrownSideRegularizeNative

namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open CrownSideRepair (boundary stems interior misses erase mem_boundary mem_stems mem_interior mem_misses stems_nodup erase_adjacent)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)

private theorem region_name {g : Graph} {r : List Nat} {s : Site} : name s ∈ region g r ↔ s ∈ internalSites g r :=
  List.mem_map_of_injective name_injective

private theorem no_external_inside {g : Graph} {r : List Nat} {s : Site} (h : s ∈ externalSites g r) :
    s ∉ internalSites g r := by
  intro bad
  rcases mem_external.mp h with ⟨v,_,_,ext⟩ | ⟨v,_,_,b,j,_,ext⟩ <;>
    rcases mem_internal.mp bad with ⟨w,_,a,int⟩ | ⟨w,_,k,_,a,p,_,int⟩ <;>
    have clash := congrArg Prod.fst (ext.symm.trans int) <;> simp [outer,ballast,root,chamber] at clash

private theorem root_inside {g : Graph} {r : List Nat} {v : Nat} (hv : v ∈ r) (b : Bool) :
    name (root v b) ∈ region g r := region_name.mpr (mem_internal.mpr (.inl ⟨v,hv,b,rfl⟩))

private theorem chamber_inside {g : Graph} {r : List Nat} {v k j : Nat} (hv : v ∈ r) (hk : k < deficit g v)
    (b : Bool) (hj : j < target g) : name (chamber v k b j) ∈ region g r :=
  region_name.mpr (mem_internal.mpr (.inr ⟨v,hv,k,hk,b,j,hj,rfl⟩))

theorem boundary_shared {g : Graph} {r : List Nat} {x : Nat} : x ∈ boundary (build g r) (region g r) ↔
    ∃ v ∈ boundary g r,x = name (outer v) := by
  constructor
  · intro hb
    obtain ⟨live,out,y,near,hit⟩ := mem_boundary.mp hb
    obtain ⟨a,ha,rfl⟩ := built_live.mp live
    obtain ⟨b,hbInside,rfl⟩ := List.mem_map.mp near
    have onlyExternal := (List.mem_append.mp ha).resolve_left (fun h => out (region_name.mpr h))
    have knows := (joined_exact ha (List.mem_append_left _ hbInside)).mp hit
    rcases mem_external.mp onlyExternal with ⟨v,hv,off,rfl⟩ | ⟨v,hv,off,i,j,hj,rfl⟩ <;>
      rcases mem_internal.mp hbInside with ⟨w,hw,b,rfl⟩ | ⟨w,hw,k,hk,b,p,hp,rfl⟩
    · have old := root_outer.mp ((joined_symm ..).trans knows)
      exact ⟨v,mem_boundary.mpr ⟨hv,off,w,hw,(adjacent_symm ..).trans old⟩,rfl⟩
    · rw [outer_chamber] at knows
      contradiction
    · have reversed := (joined_symm ..).trans knows
      rw [root_ballast] at reversed
      contradiction
    · have reversed := (joined_symm ..).trans knows
      rw [chamber_ballast] at reversed
      contradiction
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨live,out,w,hw,hit⟩ := mem_boundary.mp hv
    have a := outer_live live out
    have b := root_live (g := g) hw false
    have external : outer v ∈ externalSites g r := mem_external.mpr (.inl ⟨v,live,out,rfl⟩)
    refine mem_boundary.mpr ⟨built_live.mpr ⟨_,a,rfl⟩,fun bad => no_external_inside external (region_name.mp bad),
      name (root w false),root_inside hw false,?_⟩
    exact (joined_exact a b).mpr ((joined_symm ..).trans (root_outer.mpr ((adjacent_symm ..).trans hit)))

theorem stems_doubled {g : Graph} {r : List Nat} {x : Nat} : x ∈ stems (build g r) (region g r) ↔
    ∃ v ∈ stems g r,∃ b,x = name (root v b) := by
  constructor
  · intro hx
    obtain ⟨local_,y,atPort,hit⟩ := mem_stems.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp local_
    obtain ⟨v,hv,rfl⟩ := boundary_shared.mp atPort
    obtain ⟨live,out,_,_,_⟩ := mem_boundary.mp hv
    have joined := (joined_exact (List.mem_append_left _ ha) (outer_live live out)).mp hit
    rcases mem_internal.mp ha with ⟨w,hw,b,rfl⟩ | ⟨w,hw,k,hk,b,j,hj,rfl⟩
    · exact ⟨w,mem_stems.mpr ⟨hw,v,hv,root_outer.mp joined⟩,b,rfl⟩
    · have reversed := (joined_symm ..).trans joined
      rw [outer_chamber] at reversed
      contradiction
  · rintro ⟨v,hv,b,rfl⟩
    obtain ⟨inside,y,hy,hit⟩ := mem_stems.mp hv
    have p := mem_boundary.mp hy
    refine mem_stems.mpr ⟨root_inside inside b,name (outer y),boundary_shared.mpr ⟨y,hy,rfl⟩,?_⟩
    exact (joined_exact (root_live inside b) (outer_live p.1 p.2.1)).mpr (root_outer.mpr hit)

theorem root_interior {g : Graph} {r : List Nat} {v : Nat} {b : Bool} : name (root v b) ∈ interior (build g r) (region g r) ↔
    v ∈ interior g r := by
  rw [mem_interior,mem_interior]
  constructor
  · rintro ⟨near,notStem⟩
    have live : v ∈ r := by
      rcases mem_internal.mp (region_name.mp near) with ⟨w,hw,i,eq⟩ | ⟨w,hw,k,_,i,j,_,eq⟩
      · have same : v = w := congrArg (fun s : Site => s.2.1) eq
        exact same ▸ hw
      · have clash : (0 : Nat) = 2 := congrArg Prod.fst eq
        contradiction
    exact ⟨live,fun forbidden => notStem (stems_doubled.mpr ⟨v,forbidden,b,rfl⟩)⟩
  · rintro ⟨inside,notStem⟩
    refine ⟨root_inside inside b,?_⟩
    intro wrong
    obtain ⟨w,hw,i,eq⟩ := stems_doubled.mp wrong
    have same : v = w := congrArg (fun s : Site => s.2.1) (name_injective eq)
    exact notStem (same ▸ hw)

theorem chamber_interior {g : Graph} {r : List Nat} {v k j : Nat} (hv : v ∈ r) (hk : k < deficit g v)
    (b : Bool) (hj : j < target g) : name (chamber v k b j) ∈ interior (build g r) (region g r) := by
  refine mem_interior.mpr ⟨chamber_inside hv hk b hj,?_⟩
  intro wrong
  obtain ⟨w,_,i,eq⟩ := stems_doubled.mp wrong
  have clash : (2 : Nat) = 0 := congrArg Prod.fst (name_injective eq)
  contradiction

theorem interior_cases {g : Graph} {r : List Nat} {x : Nat} : x ∈ interior (build g r) (region g r) ↔
    (∃ v ∈ interior g r,∃ b,x = name (root v b)) ∨
    (∃ v ∈ r,∃ k < deficit g v,∃ b j,j < target g ∧ x = name (chamber v k b j)) := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (mem_interior.mp h).1
    rcases mem_internal.mp hs with ⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩
    · exact .inl ⟨v,root_interior.mp h,b,rfl⟩
    · exact .inr ⟨v,hv,k,hk,b,j,hj,rfl⟩
  · rintro (⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩)
    · exact root_interior.mpr hv
    · exact chamber_interior hv hk b hj

theorem stems_stay_independent {g : Graph} {r : List Nat}
    (before : ∀ a ∈ stems g r,∀ b ∈ stems g r,adjacent g a b = false) :
    ∀ x ∈ stems (build g r) (region g r),∀ y ∈ stems (build g r) (region g r),adjacent (build g r) x y = false := by
  intro x hx y hy
  obtain ⟨a,ha,i,rfl⟩ := stems_doubled.mp hx
  obtain ⟨b,hb,j,rfl⟩ := stems_doubled.mp hy
  apply Bool.eq_false_iff.mpr
  intro bad
  have join := (joined_exact (root_live (mem_stems.mp ha).1 i) (root_live (mem_stems.mp hb).1 j)).mp bad
  have tie := (root_root.mp join).2
  rw [before a ha b hb] at tie
  contradiction

private def doubled (xs : List Nat) : List Nat :=
  (xs.map fun v => name (root v false)) ++ (xs.map fun v => name (root v true))

private theorem mem_doubled {xs : List Nat} {x : Nat} : x ∈ doubled xs ↔ ∃ v ∈ xs,∃ b,x = name (root v b) := by
  simp only [doubled,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
    · exact ⟨v,hv,false,rfl⟩
    · exact ⟨v,hv,true,rfl⟩
  · rintro ⟨v,hv,b,rfl⟩
    cases b
    · exact .inl ⟨v,hv,rfl⟩
    · exact .inr ⟨v,hv,rfl⟩

private theorem doubled_unique {xs : List Nat} (unique : xs.Nodup) : (doubled xs).Nodup := by
  have injective (b : Bool) : Function.Injective (fun v => name (root v b)) :=
    fun _ _ eq => congrArg (fun s : Site => s.2.1) (name_injective eq)
  refine List.nodup_append.mpr ⟨unique.map (injective false),unique.map (injective true),?_⟩
  intro a ha b hb eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact Bool.false_ne_true (congrArg (fun s : Site => s.2.2.2.1) (name_injective eq))

private theorem doubled_count {a xs : List Nat} (one : a.Nodup) (two : xs.Nodup)
    (same : ∀ x,x ∈ a ↔ x ∈ doubled xs) : a.length = 2*xs.length := by
  have both := doubled_unique two
  have masses := Nat.le_antisymm (one.length_le_of_subset (fun x h => (same x).mp h))
    (both.length_le_of_subset (fun x h => (same x).mpr h))
  simpa only [doubled,List.length_append,List.length_map,two_mul] using masses

theorem stems_count_doubles (g : Graph) (r : List Nat) :
    (stems (build g r) (region g r)).length = 2*(stems g r).length :=
  doubled_count (stems_nodup ..) (stems_nodup ..) (fun _ => stems_doubled.trans mem_doubled.symm)

theorem missing_count_doubles {g : Graph} {r : List Nat} {v : Nat} (port : v ∈ boundary g r) :
    (misses (build g r) (stems (build g r) (region g r)) (name (outer v))).length =
      2*(misses g (stems g r) v).length := by
  have old := mem_boundary.mp port
  have absence {w : Nat} {b : Bool} (hw : w ∈ stems g r) :
      adjacent (build g r) (name (outer v)) (name (root w b)) = false ↔ adjacent g v w = false := by
    have equal := (joined_exact (outer_live old.1 old.2.1) (root_live (mem_stems.mp hw).1 b)).trans
      (show joined g (outer v) (root w b) = true ↔ adjacent g v w = true by
        rw [joined_symm,root_outer,adjacent_symm g w v])
    rw [Bool.eq_false_iff,Bool.eq_false_iff,ne_eq,ne_eq,equal]
  apply doubled_count ((stems_nodup ..).filter _) ((stems_nodup ..).filter _)
  intro x
  change x ∈ misses (build g r) (stems (build g r) (region g r)) (name (outer v)) ↔
    x ∈ doubled (misses g (stems g r) v)
  rw [mem_misses,mem_doubled]
  constructor
  · rintro ⟨atStem,no⟩
    obtain ⟨w,hw,b,rfl⟩ := stems_doubled.mp atStem
    exact ⟨w,mem_misses.mpr ⟨hw,(absence hw).mp no⟩,b,rfl⟩
  · rintro ⟨w,hw,b,rfl⟩
    obtain ⟨h,no⟩ := mem_misses.mp hw
    exact ⟨stems_doubled.mpr ⟨w,h,b,rfl⟩,(absence h).mpr no⟩

theorem density_equality_preserved {g : Graph} {r : List Nat}
    (before : ∀ v ∈ boundary g r,3*(misses g (stems g r) v).length = (stems g r).length) :
    ∀ x ∈ boundary (build g r) (region g r),3*(misses (build g r) (stems (build g r) (region g r)) x).length =
      (stems (build g r) (region g r)).length := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := boundary_shared.mp hx
  have rule := before v hv
  rw [missing_count_doubles hv,stems_count_doubles]
  omega

theorem strict_density_rejects {g : Graph} {r candidate : List Nat} {x : Nat}
    (same : ∀ w,w ∈ candidate ↔ w ∈ r) (port : x ∈ boundary g r)
    (equal : 3*(misses g (stems g r) x).length = (stems g r).length) :
    CrownSideRepair.valid g candidate = false := by
  have boundarySame (w : Nat) : w ∈ boundary g candidate ↔ w ∈ boundary g r := by
    simp only [mem_boundary,same]
  have stemsSame (w : Nat) : w ∈ stems g candidate ↔ w ∈ stems g r := by
    simp only [mem_stems,same,boundarySame]
  have missesSame (w : Nat) : w ∈ misses g (stems g candidate) x ↔ w ∈ misses g (stems g r) x := by
    simp only [mem_misses,stemsSame]
  have stemsCount : (stems g candidate).length = (stems g r).length := Nat.le_antisymm
    ((stems_nodup ..).length_le_of_subset (fun w h => (stemsSame w).mp h))
    ((stems_nodup ..).length_le_of_subset (fun w h => (stemsSame w).mpr h))
  have missesCount : (misses g (stems g candidate) x).length = (misses g (stems g r) x).length := Nat.le_antisymm
    (((stems_nodup ..).filter _).length_le_of_subset (fun w h => (missesSame w).mp h))
    (((stems_nodup ..).filter _).length_le_of_subset (fun w h => (missesSame w).mpr h))
  apply Bool.eq_false_iff.mpr
  intro good
  have strict := (CrownSideRepair.valid_iff.mp good).2.2.2 x ((boundarySame x).mpr port)
  rw [missesCount,stemsCount,equal] at strict
  exact (Nat.lt_irrefl _) strict

private def opposite (paint : Nat → Bool) (s : Site) : Bool :=
  let c := paint s.2.1 != s.2.2.2.1
  if s.1 = 2 then !c else c

theorem interior_stays_bipartite {g : Graph} {r : List Nat} (before : Bipartite (induce g (interior g r)).2) :
    Bipartite (induce (build g r) (interior (build g r) (region g r))).2 := by
  classical
  obtain ⟨paint,two⟩ := before
  let result := Function.extend name (opposite paint) (fun _ => false)
  have atName (s : Site) : result (name s) = opposite paint s := name_injective.extend_apply _ _ _
  have original {a b : Nat} (ha : a ∈ interior g r) (hb : b ∈ interior g r)
      (edge : adjacent g a b = true) : paint a ≠ paint b := by
    have inside := (induced_adjacent (g := g) ha hb).trans edge
    exact (adjacent_iff.mp inside).elim (two (a,b)) (fun h => (two (b,a) h).symm)
  have byEdge {x y : Nat} (hx : x ∈ interior (build g r) (region g r)) (hy : y ∈ interior (build g r) (region g r))
      (edge : adjacent (build g r) x y = true) : result x ≠ result y := by
    have rootPaint (v : Nat) (b : Bool) : result (name (root v b)) = (paint v != b) := by
      rw [atName]
      rfl
    have chamberPaint (v k : Nat) (b : Bool) (j : Nat) : result (name (chamber v k b j)) = !(paint v != b) := by
      rw [atName]
      rfl
    rcases interior_cases.mp hx with ⟨a,ha,i,rfl⟩ | ⟨a,ha,k,hk,i,h,hj,rfl⟩ <;>
      rcases interior_cases.mp hy with ⟨b,hb,j,rfl⟩ | ⟨b,hb,l,hl,j,p,hp,rfl⟩
    · have hit := (joined_exact (root_live (mem_interior.mp ha).1 i) (root_live (mem_interior.mp hb).1 j)).mp edge
      obtain ⟨rfl,old⟩ := root_root.mp hit
      have differs := original ha hb old
      rw [rootPaint,rootPaint]
      cases i <;> cases ap : paint a <;> cases bp : paint b <;> simp_all
    · have hit := (joined_exact (root_live (mem_interior.mp ha).1 i) (chamber_live hb hl j hp)).mp edge
      obtain ⟨rfl,rfl,rfl⟩ := root_chamber.mp hit
      rw [rootPaint,chamberPaint]
      cases (paint a != i) <;> decide
    · have hit := (joined_exact (chamber_live ha hk i hj) (root_live (mem_interior.mp hb).1 j)).mp edge
      obtain ⟨rfl,rfl,rfl⟩ := root_chamber.mp ((joined_symm ..).trans hit)
      rw [rootPaint,chamberPaint]
      cases (paint b != j) <;> decide
    · have hit := (joined_exact (chamber_live ha hk i hj) (chamber_live hb hl j hp)).mp edge
      obtain ⟨rfl,rfl,off,_⟩ := chamber_chamber.mp hit
      rw [chamberPaint,chamberPaint]
      cases i <;> cases j <;> cases paint a <;> simp_all
  refine ⟨result,?_⟩
  intro e used
  have ends := OnePortPeel.induced_scope (build g r) (interior (build g r) (region g r)) e used
  have edge : adjacent (build g r) e.1 e.2 = true := adjacent_iff.mpr (.inl (List.mem_filter.mp used).1)
  exact byEdge ends.1 ends.2 edge

private theorem inside_if_original_inside {g : Graph} {r : List Nat} {s : Site}
    (live : s ∈ sites g r) (oldTag : s.1 < 2) (orig : s.2.1 ∈ interior g r) :
    name s ∈ interior (build g r) (region g r) := by
  rcases live_cases.mp live with ⟨v,_,b,rfl⟩ | ⟨v,_,k,_,b,j,_,rfl⟩ | ⟨v,_,outside,rfl⟩ | ⟨v,_,_,b,j,_,rfl⟩
  · exact root_interior.mpr orig
  · exact ((by decide : ¬ (2 : Nat) < 2) oldTag).elim
  · exact (outside (mem_interior.mp orig).1).elim
  · exact ((by decide : ¬ (3 : Nat) < 2) oldTag).elim

theorem relaxed_preserved {g : Graph} {r : List Nat} (contained : r ⊆ g.1)
    (before : Colourable (erase g (interior g r)) 3) :
    Colourable (erase (build g r) (interior (build g r) (region g r))) 3 := by
  classical
  obtain ⟨paint,fit⟩ := before
  let result := Function.extend name (extendColour paint) (fun _ => 0)
  have atName (s : Site) : result (name s) = extendColour paint s := name_injective.extend_apply _ _ _
  refine ⟨result,?_⟩
  intro x hx y hy edge
  obtain ⟨a,ha,rfl⟩ := built_live.mp hx
  obtain ⟨b,hb,rfl⟩ := built_live.mp hy
  obtain ⟨old,kept⟩ := erase_adjacent.mp edge
  rw [atName,atName]
  apply joined_colour_of_source (edge := (joined_exact ha hb).mp old)
  intro plain
  simp only [sourceEdge,Bool.and_eq_true] at plain
  obtain ⟨⟨⟨smallA,smallB⟩,_⟩,original⟩ := plain
  refine fit _ (site_owner_live contained ha) _ (site_owner_live contained hb) (erase_adjacent.mpr ⟨original,?_⟩)
  rintro ⟨intA,intB⟩
  exact kept ⟨inside_if_original_inside ha (of_decide_eq_true smallA) intA,
    inside_if_original_inside hb (of_decide_eq_true smallB) intB⟩

end CanonicalResidual.ColourApexFold.CrownSideRegularize

namespace CanonicalResidual.ColourApexFold.CrownSideRegularize

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open CrownSideRepair (leastRegion boundary stems interior erase misses)
open CrownRecovery (minimum)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)

def ObservedThreshold (g : Graph) (seed : Nat) : Prop :=
  seed ∈ minimum g ∧ PairQuotient.ScopedEdges g ∧
  ∃ r : List Nat,(∀ x,x ∈ leastRegion g seed ↔ x ∈ r) ∧
    (∀ a ∈ stems g r,∀ b ∈ stems g r,adjacent g a b = false) ∧
    Bipartite (induce g (interior g r)).2 ∧ (stems g r).length = 6 ∧
    (∀ x,x ∈ boundary g r ↔ ∃ c : CrownSideThreshold.Hue,x = name (outer (CrownSideThreshold.name (.anchor c)))) ∧
    (∀ x ∈ boundary g r,3*(misses g (stems g r) x).length = (stems g r).length) ∧
    Colourable (erase g (interior g r)) 3

def start : Nat := CrownSideThreshold.name (.stem 0)

def observedInput (f : CNF Nat) : Graph × Nat :=
  let p := CrownSideThreshold.thresholdInput f
  (build p.1 p.2,name (root start false))

private theorem start_live (g : Graph) : start ∈ CrownSideThreshold.region g :=
  List.mem_map_of_mem (List.mem_append_left _ (CrownSideThreshold.stem_sites_iff.mpr trivial))

private theorem compact_nonempty (f : CNF Nat) : SAT.paletteVertex 0 ∈ (compactAttack f).1 := by
  change SAT.paletteVertex 0 ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2])
  exact List.mem_flatMap.mpr ⟨(SAT.paletteVertex 0,SAT.paletteVertex 1),List.mem_cons_self,List.mem_cons_self⟩

theorem observed_qualifies (f : CNF Nat) : ObservedThreshold (observedInput f).1 (observedInput f).2 := by
  let base := compactAttack f
  let h := CrownSideThreshold.wrapped base
  let r := CrownSideThreshold.region base
  have contained : r ⊆ h.1 := CrownSideThreshold.region_live _
  have scope : PairQuotient.ScopedEdges base := SquareParityPadding.fromStandard_scoped _
  have located : name (root start false) ∈ minimum (build h r) :=
    (minimum_region contained (start_live base)).mpr (root_inside (g := h) (start_live base) false)
  have connects := CrownSideThreshold.region_connected (compact_nonempty f)
  have found (x : Nat) := discovered_region (x := x) contained (start_live base) connects
  refine ⟨located,built_scoped h r,region h r,found,stems_stay_independent (CrownSideThreshold.independent_stems _),
    interior_stays_bipartite (CrownSideThreshold.interior_bipartite _),?_,?_,
    density_equality_preserved (fun _ => CrownSideThreshold.exact_one_third),
    relaxed_preserved contained (CrownSideThreshold.relaxed_colourable scope)⟩
  · change (stems (build h r) (region h r)).length = 6
    rw [stems_count_doubles]
    change 2*(CrownSideRepair.stems (CrownSideThreshold.wrapped base) (CrownSideThreshold.region base)).length = 6
    rw [CrownSideThreshold.stems_count]
  · intro x
    change x ∈ boundary (build h r) (region h r) ↔ ∃ c : CrownSideThreshold.Hue,
      x = name (outer (CrownSideThreshold.name (.anchor c)))
    rw [boundary_shared]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨c,rfl⟩ := CrownSideThreshold.boundary_is_anchors.mp hv
      exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨_,CrownSideThreshold.boundary_is_anchors.mpr ⟨c,rfl⟩,rfl⟩

theorem observed_exact (f : CNF Nat) : Colourable (observedInput f).1 3 ↔ f.Satisfiable :=
  (build_exact (CrownSideThreshold.region_live _)).trans (CrownSideThreshold.threshold_input_exact f)

private abbrev G := encPair (encList encNat) (encList (encPair encNat encNat))
private abbrev I := encPair G encNat

theorem observed_poly : ComputableInPolyTime observedInput encCNF I :=
  (build_poly.comp CrownSideThreshold.threshold_input_poly).prod (const (encOut := encNat) (name (root start false)))

theorem observed_rejected_by_strict_repair (f : CNF Nat) : CrownSideRepair.tryRepair (observedInput f).1 = none := by
  let base := compactAttack f
  let h := CrownSideThreshold.wrapped base
  let r := CrownSideThreshold.region base
  have contained : r ⊆ h.1 := CrownSideThreshold.region_live _
  have connects := CrownSideThreshold.region_connected (compact_nonempty f)
  let a := name (outer (CrownSideThreshold.name (.anchor 0)))
  have oldPort : CrownSideThreshold.name (.anchor 0) ∈ boundary h r := CrownSideThreshold.boundary_is_anchors.mpr ⟨0,rfl⟩
  have newPort : a ∈ boundary (build h r) (region h r) := boundary_shared.mpr ⟨_,oldPort,rfl⟩
  have equal := density_equality_preserved (fun _ => CrownSideThreshold.exact_one_third) a newPort
  change (minimum (build h r)).findSome? (fun s => CrownSideRepair.offer (build h r) (leastRegion (build h r) s)) = none
  apply List.findSome?_eq_none_iff.mpr
  intro s picked
  have same (w : Nat) := discovered_from_minimum (x := w) contained (start_live base) connects picked
  have rejected := strict_density_rejects same newPort equal
  simp [CrownSideRepair.offer,rejected]

theorem observed_threshold_np_hard : NPHard I {p | ObservedThreshold p.1 p.2 ∧ Colourable p.1 3} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨observedInput,observed_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (observed_qualifies f)).trans (observed_exact f)).symm

theorem observed_nonstrict_failure :
    let p := observedInput [[]]
    ObservedThreshold p.1 p.2 ∧ ¬ Colourable p.1 3 := by
  refine ⟨observed_qualifies _,?_⟩
  intro colour
  obtain ⟨a,fit⟩ := (observed_exact _).mp colour
  simp [CNF.eval_cons] at fit

theorem P_eq_NP_of_observed_threshold_solver (solve : Graph × Nat → Bool) (poly : ComputableInPolyTime solve I encBool)
    (correct : ∀ p,ObservedThreshold p.1 p.2 → (solve p = true ↔ Colourable p.1 3)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ observedInput,poly.comp observed_poly,fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (observed_qualifies f)).trans (observed_exact f)).symm

end CanonicalResidual.ColourApexFold.CrownSideRegularize
