import ResidualColourHallSolve
import ResidualColourHallMatching
import ResidualColourDomainBarrier
import ResidualColourDominatedBarrier

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.Controls

theorem tripod_peels : peelGraph ColourDomain.Barrier.tripod = ([],[]) := by decide +kernel

theorem tripod_accepted_before_pair_search : solveGraph ColourDomain.Barrier.tripod = some true := by
  rw [solveGraph,tripod_peels]
  decide +kernel

theorem short_cycle_free_starts_fixed :
    survivors (LargeGirthPiece.closed,initialise LargeGirthPiece.closed) = LargeGirthPiece.closed.1 := by
  have once : step (LargeGirthPiece.closed,initialise LargeGirthPiece.closed) LargeGirthPiece.closed.1 =
      LargeGirthPiece.closed.1 := by decide +kernel
  exact Function.iterate_fixed once _

def biclique : Graph :=
  (List.range 6, (List.range 3).flatMap fun x => [3,4,5].map (x,·))

private abbrev anchors : Edge := (0,1)

private def pinnedInput : State := (biclique,seeded (initialise biclique) anchors true)

private def paint (c : Fin 3) (x : Nat) : Fin 3 :=
  if x = 2 then c else if x < 3 then 0 else if c = 1 then 2 else 1

private theorem proper (c : Fin 3) : Proper biclique (paint c) := by
  have checked : ∀ colour : Fin 3,biclique.2.all (fun e => paint colour e.1 != paint colour e.2) = true :=
    by decide +kernel
  intro a _ b _ linked
  rcases adjacent_iff.mp linked with forward | backward
  · exact bne_iff_ne.mp (List.all_eq_true.mp (checked c) _ forward)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp (checked c) _ backward)).symm

theorem biclique_degree : ∀ v : Fin 6,(neighbourhood biclique v.val).length = 3 := by decide +kernel

theorem biclique_old_same_phase_undecided :
    ColourDomain.atPhase (biclique,initialise biclique) anchors true = none := by
  change decideState pinnedInput = none
  apply full_domain_remains_undecided (v := 2) (by decide +kernel)
  intro shade
  have first : (paint shade 0).val = 0 := by simp [paint]
  have second : (paint shade 1).val = 0 := by simp [paint]
  have all := (initialise_exact biclique (paint shade)).mpr (proper shade)
  have pinned := (pin_exact (g := biclique) (p := (0,0)) (by decide +kernel) (paint shade)).mpr ⟨all,first⟩
  have both := (pin_exact (g := biclique) (p := (1,0)) (by decide +kernel) (paint shade)).mpr ⟨pinned,second⟩
  exact ⟨paint shade,both,by simp [paint]⟩

theorem biclique_same_phase_peels_before_probes :
    shrink (biclique,forced pinnedInput) = (([],[]),[]) := by decide +kernel

theorem biclique_same_phase_accepted :
    HallPeel.atPhase (biclique,initialise biclique) anchors true = some true := by
  change afterProbes (shrink (biclique,forced pinnedInput)) = some true
  rw [biclique_same_phase_peels_before_probes]
  decide +kernel

private def leaves (n : Nat) : List Nat := (List.range (n+3)).map (·+2)

private theorem leaf_large {n v : Nat} (hit : v ∈ leaves n) : 2 ≤ v := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  omega

def star (n : Nat) : State :=
  let ns := 1::leaves n
  ((0::ns,ns.map (0,·)),[(0,0),(0,1),(0,2),(1,0),(1,1)] ++ (leaves n).map (·,2))

private theorem mem_star_neighbour {n u : Nat} :
    u ∈ neighbourhood (star n).1 0 ↔ u ∈ 1::leaves n := by
  have noZero : 0 ∉ 1::leaves n := by
    intro named
    rcases List.mem_cons.mp named with h | h
    · omega
    · have bad := leaf_large h
      omega
  have adj : adjacent (star n).1 0 u = true ↔ u ∈ 1::leaves n := by
    rw [adjacent_iff]
    constructor
    · rintro (p | p)
      · obtain ⟨v,listed,equal⟩ := List.mem_map.mp p
        have label : v = u := congrArg Prod.snd equal
        exact label ▸ listed
      · obtain ⟨v,listed,equal⟩ := List.mem_map.mp p
        have label : v = 0 := congrArg Prod.snd equal
        exact (noZero (label ▸ listed)).elim
    · exact fun h => .inl (List.mem_map_of_mem h)
  exact ⟨fun h => adj.mp (mem_neighbourhood.mp h).2,
    fun h => mem_neighbourhood.mpr ⟨List.mem_cons_of_mem _ h,adj.mpr h⟩⟩

theorem star_unbounded_degree (n : Nat) : (neighbourhood (star n).1 0).length = n+4 := by
  have distinct : (1::leaves n).Nodup := List.nodup_cons.mpr
    ⟨fun h => by have bad := leaf_large h; omega,
      List.Nodup.map (fun _ _ eq => Nat.add_right_cancel eq) List.nodup_range⟩
  have setEq : (neighbourhood (star n).1 0).toFinset = (1::leaves n).toFinset := by
    ext u
    simp only [List.mem_toFinset,mem_star_neighbour]
  have counts := congrArg Finset.card setEq
  have unique : (neighbourhood (star n).1 0).Nodup := List.nodup_dedup _
  rwa [List.toFinset_card_of_nodup unique, List.toFinset_card_of_nodup distinct,
    List.length_cons,leaves,List.length_map,List.length_range] at counts

private theorem two_candidates_at_one_neighbour {n u c : Nat} (near : u ∈ neighbourhood (star n).1 0)
    (colour : c ∈ [0,1]) (offer : (u,c) ∈ (star n).2) : u = 1 := by
  have nonzero : u ≠ 0 := by
    rcases List.mem_cons.mp (mem_star_neighbour.mp near) with h | h
    · omega
    · have ge := leaf_large h
      omega
  rcases List.mem_append.mp offer with fixed | copied
  · have ucase : u = 0 ∨ u = 1 := by
      have occurs := List.mem_map_of_mem (f := Prod.fst) fixed
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at occurs
      tauto
    exact ucase.resolve_left nonzero
  · obtain ⟨leaf,_,same⟩ := List.mem_map.mp copied
    have readC : c = 2 := (congrArg Prod.snd same).symm
    simp [readC] at colour

theorem star_pair_deficit (n : Nat) :
    deficient ((star n).2,neighbourhood (star n).1 0) 0 [0,1] = true := by
  have short : (offers ((star n).2,neighbourhood (star n).1 0) [0,1]).toFinset ⊆ ({1} : Finset Nat) := by
    intro u here
    obtain ⟨near,c,hc,fit⟩ := mem_offers.mp (List.mem_toFinset.mp here)
    exact Finset.mem_singleton.mpr (two_candidates_at_one_neighbour near hc fit)
  have count := Finset.card_le_card short
  rw [List.toFinset_card_of_nodup (offers_nodup (star n) 0 [0,1]),Finset.card_singleton] at count
  refine deficient_exact.mpr ⟨fun c h => ?_,by simpa using Nat.lt_succ_of_le count⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp [star]

theorem star_all_single_colours_offered (n : Nat) :
    ∀ c ∈ palette, (offers ((star n).2,neighbourhood (star n).1 0) [c]).length ≥ 1 := by
  intro c listed
  have near1 : 1 ∈ neighbourhood (star n).1 0 := mem_star_neighbour.mpr (List.mem_cons_self ..)
  have leaf2 : 2 ∈ leaves n := List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  have near2 : 2 ∈ neighbourhood (star n).1 0 := mem_star_neighbour.mpr (List.mem_cons_of_mem _ leaf2)
  have offered : ∃ u,u ∈ offers ((star n).2,neighbourhood (star n).1 0) [c] := by
    simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨1,mem_offers.mpr ⟨near1,0,by simp,by simp [star]⟩⟩
    · exact ⟨1,mem_offers.mpr ⟨near1,1,by simp,by simp [star]⟩⟩
    · exact ⟨2,mem_offers.mpr ⟨near2,2,by simp,
        List.mem_append_right _ (List.mem_map_of_mem leaf2)⟩⟩
  exact List.length_pos_of_mem offered.choose_spec

theorem star_removes_centre (n : Nat) : removable (star n) 0 = true := by
  have noLoop : adjacent (star n).1 0 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro loop
    have h := mem_star_neighbour.mp (mem_neighbourhood.mpr ⟨List.mem_cons_self ..,loop⟩)
    rcases List.mem_cons.mp h with same | leaf
    · omega
    · have ge := leaf_large leaf
      omega
  exact removable_exact.mpr ⟨noLoop,[0,1],by decide,(deficient_exact.mp (star_pair_deficit n))⟩

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.Controls
