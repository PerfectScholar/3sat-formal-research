import ResidualColourPairedRetractionDiscovery
import ResidualColourCrownSideRegularizeBoundary

namespace CanonicalResidual.ColourApexFold.PairedRetraction

open CrownSideRegularize (Site build sites target deficit root outer chamber ballast mapped live_cases built_live built_scoped
  joined_symm joined_exact root_live outer_live chamber_live ballast_live root_chamber chamber_chamber outer_ballast ballast_ballast
  root_ballast outer_chamber chamber_ballast)
open OpenTwinQuotient (collapse representative representatives_equal_iff collapsed_vertices collapse_adjacency)
open ColourDomain (initialise)
open ColourDomain.HallPeel (neighbourhood mem_neighbourhood full_iff_low_degree initialise_is_full)

open CrownSideRegularize renaming name -> siteName

set_option maxHeartbeats 1000000

theorem chamber_twins {g : Graph} {r : List Nat} {v k i j : Nat} {b : Bool} (hv : v ∈ r)
    (hk : k < deficit g v) (hi : i < target g) (hj : j < target g) (ni : i ≠ 0) (nj : j ≠ 0) :
    representative (build g r) (siteName (chamber v k b i)) = representative (build g r) (siteName (chamber v k b j)) := by
  have uLive := chamber_live hv hk b hi
  have vLive := chamber_live hv hk b hj
  apply (representatives_equal_iff (built_live.mpr ⟨_,uLive,rfl⟩) (built_live.mpr ⟨_,vLive,rfl⟩)).mpr
  intro x live
  obtain ⟨s,hs,rfl⟩ := built_live.mp live
  apply Bool.eq_iff_iff.mpr
  rw [joined_exact uLive hs,joined_exact vLive hs]
  rcases live_cases.mp hs with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
  · rw [joined_symm g (chamber v k b i) (root w c),joined_symm g (chamber v k b j) (root w c),root_chamber,root_chamber]
    simp [ni,nj]
  · rw [chamber_chamber,chamber_chamber]
    exact ⟨fun ⟨sameV,sameSlot,apart,_⟩ => ⟨sameV,sameSlot,apart,.inl nj⟩,
      fun ⟨sameV,sameSlot,apart,_⟩ => ⟨sameV,sameSlot,apart,.inl ni⟩⟩
  · rw [joined_symm g (chamber v k b i) (outer w),joined_symm g (chamber v k b j) (outer w),outer_chamber,outer_chamber]
  · rw [chamber_ballast,chamber_ballast]

theorem ballast_twins {g : Graph} {r : List Nat} {v i j : Nat} {b : Bool} (hv : v ∈ g.1) (out : v ∉ r)
    (hi : i < target g + 1) (hj : j < target g + 1) :
    representative (build g r) (siteName (ballast v b i)) = representative (build g r) (siteName (ballast v b j)) := by
  have uLive := ballast_live hv out b hi
  have vLive := ballast_live hv out b hj
  apply (representatives_equal_iff (built_live.mpr ⟨_,uLive,rfl⟩) (built_live.mpr ⟨_,vLive,rfl⟩)).mpr
  intro x live
  obtain ⟨s,hs,rfl⟩ := built_live.mp live
  apply Bool.eq_iff_iff.mpr
  rw [joined_exact uLive hs,joined_exact vLive hs]
  rcases live_cases.mp hs with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
  · rw [joined_symm g (ballast v b i) (root w c),joined_symm g (ballast v b j) (root w c),root_ballast,root_ballast]
  · rw [joined_symm g (ballast v b i) (chamber w l c p),joined_symm g (ballast v b j) (chamber w l c p),
      chamber_ballast,chamber_ballast]
  · rw [joined_symm g (ballast v b i) (outer w),joined_symm g (ballast v b j) (outer w),outer_ballast,outer_ballast]
  · rw [ballast_ballast,ballast_ballast]

private theorem opposite {a b : Bool} (off : a ≠ b) : b = !a := by cases a <;> cases b <;> simp_all

private theorem keep_excludes {g : Graph} {v : Nat} (loopless : adjacent g v v = false)
    (little : (neighbourhood g v).length ≤ 2) : v ∉ kept g := by
  intro member
  obtain ⟨live,no⟩ := List.mem_filter.mp member
  have eligible := (full_iff_low_degree (initialise_is_full g) live).mpr ⟨loopless,Nat.lt_of_le_of_lt little (by decide)⟩
  have yes : (!ColourDomain.HallPeel.removable (g,initialise g) v) = true := no
  rw [eligible] at yes
  contradiction

theorem chamber_removed {g : Graph} {r : List Nat} {v k j : Nat} {b : Bool} (hv : v ∈ r)
    (hk : k < deficit g v) (hj : j < target g) :
    siteName (chamber v k b j) ∉ kept (collapse (build g r)) := by
  let old := build g r
  let new := collapse old
  let x := siteName (chamber v k b j)
  by_cases still : x ∈ new.1
  · have source := chamber_live hv hk b hj
    have one : 1 < target g := by unfold target; omega
    have loopless : adjacent new x x = false := by
      rw [collapse_adjacency (built_scoped g r) still still]
      apply Bool.eq_false_iff.mpr
      intro edge
      exact (chamber_chamber.mp ((joined_exact source source).mp edge)).2.2.1 rfl
    let first := if j = 0 then representative old (siteName (root v b))
      else representative old (siteName (chamber v k (!b) 0))
    let second := representative old (siteName (chamber v k (!b) 1))
    have contains : neighbourhood new x ⊆ [first,second] := by
      intro y near
      obtain ⟨live,edge⟩ := mem_neighbourhood.mp near
      have ⟨inOld,fixed⟩ := collapsed_vertices.mp live
      obtain ⟨s,hs,rfl⟩ := built_live.mp inOld
      have hit := (joined_exact source hs).mp ((collapse_adjacency (built_scoped g r) still live).symm.trans edge)
      rcases live_cases.mp hs with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
      · obtain ⟨rfl,rfl,zero⟩ := root_chamber.mp ((joined_symm ..).trans hit)
        exact List.mem_pair.mpr (.inl (by simpa [first,zero] using fixed.symm))
      · obtain ⟨rfl,rfl,off,nz⟩ := chamber_chamber.mp hit
        have mirror := opposite off
        subst c
        by_cases atPort : p = 0
        · subst p
          have jn := nz.resolve_right (fun impossible => impossible rfl)
          exact List.mem_pair.mpr (.inl (by simpa [first,jn] using fixed.symm))
        · have same := chamber_twins (b := !b) hv hk hp one atPort (by decide : (1 : Nat) ≠ 0)
          exact List.mem_pair.mpr (.inr (fixed.symm.trans same))
      · have forbidden := (joined_symm ..).trans hit
        rw [outer_chamber] at forbidden
        contradiction
      · rw [chamber_ballast] at hit
        contradiction
    exact keep_excludes loopless ((List.nodup_dedup _).length_le_of_subset contains)
  · exact fun h => still (List.mem_filter.mp h).1

theorem ballast_removed {g : Graph} {r : List Nat} {v j : Nat} {b : Bool} (hv : v ∈ g.1) (out : v ∉ r)
    (hj : j < target g+1) : siteName (ballast v b j) ∉ kept (collapse (build g r)) := by
  let old := build g r
  let new := collapse old
  let x := siteName (ballast v b j)
  by_cases still : x ∈ new.1
  · have source := ballast_live hv out b hj
    have zero : 0 < target g + 1 := by omega
    have loopless : adjacent new x x = false := by
      rw [collapse_adjacency (built_scoped g r) still still]
      apply Bool.eq_false_iff.mpr
      intro edge
      exact (ballast_ballast.mp ((joined_exact source source).mp edge)).2 rfl
    let first := representative old (siteName (outer v))
    let second := representative old (siteName (ballast v (!b) 0))
    have contains : neighbourhood new x ⊆ [first,second] := by
      intro y near
      obtain ⟨live,edge⟩ := mem_neighbourhood.mp near
      have ⟨inOld,fixed⟩ := collapsed_vertices.mp live
      obtain ⟨s,hs,rfl⟩ := built_live.mp inOld
      have hit := (joined_exact source hs).mp ((collapse_adjacency (built_scoped g r) still live).symm.trans edge)
      rcases live_cases.mp hs with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
      · have forbidden := (joined_symm ..).trans hit
        rw [root_ballast] at forbidden
        contradiction
      · have forbidden := (joined_symm ..).trans hit
        rw [chamber_ballast] at forbidden
        contradiction
      · obtain ⟨eq,_⟩ := outer_ballast.mp ((joined_symm ..).trans hit)
        have same := congrArg (fun v => representative old (siteName (outer v))) eq
        exact List.mem_pair.mpr (.inl (fixed.symm.trans same))
      · have ⟨rfl,off⟩ := ballast_ballast.mp hit
        have mirror := opposite off
        subst c
        have same := ballast_twins (b := !b) hv out hp zero
        exact List.mem_pair.mpr (.inr (fixed.symm.trans same))
    exact keep_excludes loopless ((List.nodup_dedup _).length_le_of_subset contains)
  · exact fun h => still (List.mem_filter.mp h).1

theorem strip_regularization_names {g : Graph} {r : List Nat} {x : Nat} (live : x ∈ (strip (build g r)).1) :
    (∃ v ∈ r,∃ b,x = siteName (root v b)) ∨ (∃ v ∈ g.1,v ∉ r ∧ x = siteName (outer v)) := by
  let q := collapse (build g r)
  let core := induce q (kept q)
  let input : Input := (core,discover (q,kept q))
  unfold strip at live
  rw [OnePortPeel.induce_self (built_scoped g r)] at live
  change x ∈ ((tryFold input).getD core).1 at live
  have h : x ∈ kept q := by
    cases attempt : tryFold input with
    | none => simpa [attempt,core,induce] using live
    | some out => exact try_fold_names attempt (by simpa [attempt] using live)
  have rawName := (collapsed_vertices.mp (List.mem_filter.mp h).1).1
  obtain ⟨s,hs,rfl⟩ := built_live.mp rawName
  rcases live_cases.mp hs with ⟨v,hv,b,eq⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩ | ⟨v,hv,out,eq⟩ | ⟨v,hv,out,b,j,hj,rfl⟩
  · exact .inl ⟨v,hv,b,congrArg siteName eq⟩
  · exact (chamber_removed hv hk hj h).elim
  · exact .inr ⟨v,hv,out,congrArg siteName eq⟩
  · exact (ballast_removed hv out hj h).elim

theorem strip_regularization_size {g : Graph} {r : List Nat} (contained : r ⊆ g.1) :
    (strip (build g r)).1.length ≤ 2*g.1.length := by
  let raw := g.1.flatMap (fun v => [siteName (mapped r false v),siteName (mapped r true v)])
  have sub : (strip (build g r)).1 ⊆ raw := by
    intro x used
    rcases strip_regularization_names used with ⟨v,hv,b,rfl⟩ | ⟨v,hv,out,rfl⟩
    · apply List.mem_flatMap.mpr
      refine ⟨v,contained hv,?_⟩
      cases b <;> simp [mapped,hv]
    · exact List.mem_flatMap.mpr ⟨v,hv,by simp [mapped,out]⟩
  have size := (strip_unique (build g r)).length_le_of_subset sub
  have length : raw.length = 2*g.1.length := by
    simp [raw,List.length_flatMap,Nat.mul_comm]
  exact size.trans_eq length

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph

private abbrev EncGraph := encPair (encList encNat) (encList (encPair encNat encNat))

def strippedObserved (f : CNF Nat) : Graph := strip (CrownSideRegularize.observedInput f).1

theorem stripped_observed_exact (f : CNF Nat) : Colourable (strippedObserved f) 3 ↔ f.Satisfiable :=
  (strip_exact _).trans (CrownSideRegularize.observed_exact f)

theorem stripped_observed_size (f : CNF Nat) :
    (strippedObserved f).1.length ≤ 2*(CrownSideThreshold.thresholdInput f).1.1.length :=
  strip_regularization_size (CrownSideThreshold.region_live _)

attribute [local irreducible] ComputableInPolyTime encPair encList strip CrownSideRegularize.observedInput in
theorem stripped_observed_poly : ComputableInPolyTime strippedObserved encCNF EncGraph := by
  have raw : ComputableInPolyTime (fun f => (CrownSideRegularize.observedInput f).1) encCNF EncGraph :=
    (fst EncGraph encNat).comp CrownSideRegularize.observed_poly
  unfold strippedObserved
  exact strip_poly.comp raw

theorem stripped_observed_np_hard : NPHard EncGraph {g | (∃ f,g = strippedObserved f) ∧ Colourable g 3} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨strippedObserved,stripped_observed_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right ⟨f,rfl⟩).trans (stripped_observed_exact f)).symm

end CanonicalResidual.ColourApexFold.PairedRetraction
