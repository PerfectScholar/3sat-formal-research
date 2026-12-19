import ResidualColourPairedRetractionPadding

namespace CanonicalResidual.ColourApexFold.PairedRetraction.Regularized

open CrownSideRegularize (Site build sites target deficit root outer chamber ballast mapped live_cases built_live built_scoped
  joined_symm joined_exact root_live outer_live chamber_live ballast_live root_outer root_chamber chamber_chamber outer_ballast ballast_ballast
  root_ballast outer_chamber chamber_ballast mapped_live mapped_adjacent deficit_positive)
open CrownSideRegularize renaming name -> siteName
open OpenTwinQuotient (collapse representative representatives_equal_iff representative_spec representative_survives
  representatives_adjacency collapsed_vertices collapse_adjacency)
open ColourDomain (initialise)
open ColourDomain.HallPeel (neighbourhood mem_neighbourhood full_iff_low_degree initialise_is_full)

set_option maxHeartbeats 1000000

def TwoNeighbours (g : Graph) : Prop := ∀ v ∈ g.1,∃ x ∈ g.1,∃ y ∈ g.1,
  x ≠ y ∧ adjacent g v x = true ∧ adjacent g v y = true

structure Layout (g : Graph) (r : List Nat) : Prop where
  contained : r ⊆ g.1
  degree : TwoNeighbours g

abbrev quotient (g : Graph) (r : List Nat) : Graph := collapse (build g r)
abbrev mark (g : Graph) (r : List Nat) (s : Site) := representative (build g r) (siteName s)
abbrev core (g : Graph) (r : List Nat) : Graph := induce (quotient g r) (kept (quotient g r))
abbrev low (g : Graph) (r : List Nat) : Graph := lower (quotient g r,kept (quotient g r))

theorem quotient_live {g : Graph} {r : List Nat} {s : Site} (h : s ∈ sites g r) : mark g r s ∈ (quotient g r).1 :=
  representative_survives (built_live.mpr ⟨s,h,rfl⟩)

theorem quotient_adjacency {g : Graph} {r : List Nat} {s t : Site} (hs : s ∈ sites g r) (ht : t ∈ sites g r) :
    adjacent (quotient g r) (mark g r s) (mark g r t) = true ↔ CrownSideRegularize.joined g s t = true := by
  rw [representatives_adjacency (built_scoped g r) (built_live.mpr ⟨s,hs,rfl⟩) (built_live.mpr ⟨t,ht,rfl⟩)]
  exact joined_exact hs ht

theorem raw_of_quotient {g : Graph} {r : List Nat} {x : Nat} (live : x ∈ (quotient g r).1) :
    ∃ s ∈ sites g r,x = siteName s ∧ x = mark g r s := by
  obtain ⟨old,same⟩ := collapsed_vertices.mp live
  obtain ⟨s,hs,rfl⟩ := built_live.mp old
  exact ⟨s,hs,rfl,same.symm⟩

private theorem same_joined {g : Graph} {r : List Nat} {a b w : Site} (aLive : a ∈ sites g r) (bLive : b ∈ sites g r)
    (wLive : w ∈ sites g r) (same : mark g r a = mark g r b) :
    CrownSideRegularize.joined g a w = true ↔ CrownSideRegularize.joined g b w = true := by
  rw [← quotient_adjacency aLive wLive,← quotient_adjacency bLive wLive,same]

theorem root_twin_shape {g : Graph} {r : List Nat} {v : Nat} {b : Bool} {x : Site}
    (hv : v ∈ r) (hx : x ∈ sites g r) (same : mark g r (root v b) = mark g r x) : x = root v b := by
  have positive : 0 < target g := by simp [target]
  have two : 1 < deficit g v := by
    have cap := CrownSideRegularize.degree_le_input g v
    unfold deficit target
    omega
  have both {k : Nat} (hk : k < deficit g v) : CrownSideRegularize.joined g x (chamber v k b 0) = true :=
    (same_joined (root_live hv b) hx (chamber_live hv hk b positive) same).mp (root_chamber.mpr ⟨rfl,rfl,rfl⟩)
  have first := both (show 0 < deficit g v by omega)
  have second := both two
  rcases live_cases.mp hx with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,j,hj,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,j,hj,rfl⟩
  · obtain ⟨rfl,rfl,_⟩ := root_chamber.mp first
    rfl
  · have a := (chamber_chamber.mp first).2.1
    have b := (chamber_chamber.mp second).2.1
    omega
  · rw [outer_chamber] at first
    contradiction
  · have back := (joined_symm ..).trans first
    rw [chamber_ballast] at back
    contradiction

theorem ballast_twin_shape {g : Graph} {r : List Nat} (layout : Layout g r) {v j : Nat} {b : Bool} {x : Site}
    (hv : v ∈ g.1) (notIn : v ∉ r) (hj : j < target g+1) (hx : x ∈ sites g r)
    (same : mark g r (ballast v b j) = mark g r x) : ∃ p,x = ballast v b p := by
  have src := ballast_live hv notIn b hj
  have z : 0 < target g+1 := by omega
  have off : b ≠ !b := by cases b <;> decide
  have atOther := (same_joined src hx (ballast_live hv notIn (!b) z) same).mp (ballast_ballast.mpr ⟨rfl,off⟩)
  rcases live_cases.mp hx with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
  · rw [root_ballast] at atOther
    contradiction
  · rw [chamber_ballast] at atOther
    contradiction
  · obtain ⟨owner,which⟩ := outer_ballast.mp atOther
    subst w
    have bTrue : b = true := by cases b <;> simp_all
    subst b
    obtain ⟨u,hu,_,_,_,neighbour,_⟩ := layout.degree v hv
    have needed : CrownSideRegularize.joined g (outer v) (mapped r false u) = true := by
      by_cases inside : u ∈ r
      · rw [mapped,ite_eq_left inside,joined_symm g (outer v) (root u false)]
        exact root_outer.mpr ((adjacent_symm ..).trans neighbour)
      · rw [mapped,ite_eq_right inside]
        exact CrownSideRegularize.outer_outer.mpr neighbour
    have impossible := (same_joined src hx (mapped_live hu false) same).mpr needed
    by_cases inside : u ∈ r
    · rw [mapped,ite_eq_left inside,joined_symm g (ballast v true j) (root u false),root_ballast] at impossible
      contradiction
    · rw [mapped,ite_eq_right inside,joined_symm g (ballast v true j) (outer u),outer_ballast] at impossible
      exact ((by decide : true ≠ false) impossible.2).elim
  · obtain ⟨owner,off'⟩ := ballast_ballast.mp atOther
    have side : c = b := by cases b <;> cases c <;> simp_all
    exact ⟨p,by rw [owner,side]⟩

theorem outer_twin_shape {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} {x : Site}
    (hv : v ∈ g.1) (notIn : v ∉ r) (hx : x ∈ sites g r) (same : mark g r (outer v) = mark g r x) : x = outer v := by
  have a : 0 < target g+1 := by omega
  have port := (same_joined (outer_live hv notIn) hx (ballast_live hv notIn false a) same).mp (outer_ballast.mpr ⟨rfl,rfl⟩)
  rcases live_cases.mp hx with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
  · rw [root_ballast] at port
    contradiction
  · rw [chamber_ballast] at port
    contradiction
  · obtain ⟨rfl,_⟩ := outer_ballast.mp port
    rfl
  · obtain ⟨j,found⟩ := ballast_twin_shape layout hw out hp (outer_live hv notIn) same.symm
    have clash := congrArg Prod.fst found
    exact (by decide : (1 : Nat) ≠ 3) clash |>.elim

theorem chamber_twin_shape {g : Graph} {r : List Nat} {v k j : Nat} {b : Bool} {x : Site}
    (hv : v ∈ r) (hk : k < deficit g v) (hj : j < target g) (hx : x ∈ sites g r)
    (same : mark g r (chamber v k b j) = mark g r x) : ∃ p,x = chamber v k b p ∧ (p = 0 ↔ j = 0) := by
  have one : 1 < target g := by unfold target; omega
  have off : b ≠ !b := by cases b <;> decide
  have good := chamber_live hv hk b hj
  have probe := (same_joined good hx (chamber_live hv hk (!b) one) same).mp
    (chamber_chamber.mpr ⟨rfl,rfl,off,.inr (by decide : (1 : Nat) ≠ 0)⟩)
  rcases live_cases.mp hx with ⟨w,hw,c,rfl⟩ | ⟨w,hw,l,hl,c,p,hp,rfl⟩ | ⟨w,hw,out,rfl⟩ | ⟨w,hw,out,c,p,hp,rfl⟩
  · obtain ⟨_,_,bad⟩ := root_chamber.mp probe
    omega
  · obtain ⟨owner,slot,off',_⟩ := chamber_chamber.mp probe
    have side : c = b := by cases c <;> cases b <;> simp_all
    subst w
    subst l
    subst c
    have test := same_joined good hx (root_live hv b) same
    rw [joined_symm g (chamber v k b j) (root v b),joined_symm g (chamber v k b p) (root v b),root_chamber,root_chamber] at test
    exact ⟨p,rfl,by simpa using test.symm⟩
  · rw [outer_chamber] at probe
    contradiction
  · have back := (joined_symm ..).trans probe
    rw [chamber_ballast] at back
    contradiction

theorem root_mark {g : Graph} {r : List Nat} {v : Nat} (hv : v ∈ r) (b : Bool) : mark g r (root v b) = siteName (root v b) := by
  have live := representative_spec (built_live.mpr ⟨_,root_live (g := g) hv b,rfl⟩)
  obtain ⟨s,hs,eq⟩ := built_live.mp live.1
  have same : mark g r (root v b) = mark g r s := by
    change representative (build g r) (siteName (root v b)) = representative (build g r) (siteName s)
    rw [← eq,OpenTwinQuotient.representative_idem]
  exact eq.trans (congrArg siteName (root_twin_shape hv hs same))

theorem outer_mark {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (hv : v ∈ g.1) (out : v ∉ r) :
    mark g r (outer v) = siteName (outer v) := by
  have live := representative_spec (built_live.mpr ⟨_,outer_live hv out,rfl⟩)
  obtain ⟨s,hs,eq⟩ := built_live.mp live.1
  have same : mark g r (outer v) = mark g r s := by
    change representative (build g r) (siteName (outer v)) = representative (build g r) (siteName s)
    rw [← eq,OpenTwinQuotient.representative_idem]
  exact eq.trans (congrArg siteName (outer_twin_shape layout hv out hs same))

theorem mapped_mark {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (hv : v ∈ g.1) (b : Bool) :
    mark g r (mapped r b v) = siteName (mapped r b v) := by
  by_cases inside : v ∈ r
  · simpa only [mapped,ite_eq_left inside] using root_mark (g := g) inside b
  · simpa only [mapped,ite_eq_right inside] using outer_mark layout hv inside

theorem mapped_quotient {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (hv : v ∈ g.1) (b : Bool) :
    siteName (mapped r b v) ∈ (quotient g r).1 := by
  exact (mapped_mark layout hv b) ▸ (quotient_live (mapped_live hv b))

theorem mapped_edges {g : Graph} {r : List Nat} (layout : Layout g r) {v w : Nat} (hv : v ∈ g.1) (hw : w ∈ g.1) (b : Bool) :
    adjacent (quotient g r) (siteName (mapped r b v)) (siteName (mapped r b w)) = true ↔ adjacent g v w = true := by
  rw [collapse_adjacency (built_scoped g r) (mapped_quotient layout hv b) (mapped_quotient layout hw b)]
  exact mapped_adjacent hv hw b

theorem mapped_name_injective (r : List Nat) (b : Bool) : Function.Injective (fun v => siteName (mapped r b v)) := by
  intro v w same
  have id (v : Nat) : (mapped r b v).2.1 = v := by by_cases h : v ∈ r <;> simp [mapped,h,root,outer]
  have eq := congrArg (fun s : Site => s.2.1) (CrownSideRegularize.name_injective same)
  rwa [id,id] at eq

theorem mark_padding_ne_mapped {g : Graph} {r : List Nat} (layout : Layout g r) {s : Site}
    (live : s ∈ sites g r) (padding : s.1 = 2 ∨ s.1 = 3) {v : Nat} (hv : v ∈ g.1) (b : Bool) :
    mark g r s ≠ siteName (mapped r b v) := by
  rw [← mapped_mark layout hv b]
  intro same
  have eq : s = mapped r b v := by
    by_cases inside : v ∈ r
    · rw [mapped,ite_eq_left inside] at same ⊢
      exact root_twin_shape inside live same.symm
    · rw [mapped,ite_eq_right inside] at same ⊢
      exact outer_twin_shape layout hv inside live same.symm
  rw [eq] at padding
  by_cases inside : v ∈ r <;> simp [mapped,inside,root,outer] at padding

theorem mapped_kept {g : Graph} {r : List Nat} (layout : Layout g r) {v : Nat} (hv : v ∈ g.1) (b : Bool) :
    siteName (mapped r b v) ∈ kept (quotient g r) := by
  let q := quotient g r
  let here := siteName (mapped r b v)
  obtain ⟨a,ha,c,hc,apart,toA,toC⟩ := layout.degree v hv
  let left := siteName (mapped r b a)
  let right := siteName (mapped r b c)
  have leftNear : left ∈ neighbourhood q here := mem_neighbourhood.mpr
    ⟨mapped_quotient layout ha b,(mapped_edges layout hv ha b).mpr toA⟩
  have rightNear : right ∈ neighbourhood q here := mem_neighbourhood.mpr
    ⟨mapped_quotient layout hc b,(mapped_edges layout hv hc b).mpr toC⟩
  have privateNeighbour : ∃ s ∈ sites g r,(s.1 = 2 ∨ s.1 = 3) ∧ CrownSideRegularize.joined g (mapped r b v) s = true := by
    by_cases atRoot : v ∈ r
    · have pos : 0 < target g := by simp [target]
      exact ⟨chamber v 0 b 0,chamber_live atRoot (deficit_positive g v) b pos,.inl rfl,by
        rw [mapped,ite_eq_left atRoot]
        exact root_chamber.mpr ⟨rfl,rfl,rfl⟩⟩
    · have pos : 0 < target g+1 := by omega
      exact ⟨ballast v false 0,ballast_live hv atRoot false pos,.inr rfl,by
        rw [mapped,ite_eq_right atRoot]
        exact outer_ballast.mpr ⟨rfl,rfl⟩⟩
  obtain ⟨s,hs,pad,attaches⟩ := privateNeighbour
  let third := mark g r s
  have thirdNear : third ∈ neighbourhood q here := by
    change third ∈ neighbourhood q (siteName (mapped r b v))
    rw [← mapped_mark layout hv b]
    exact mem_neighbourhood.mpr ⟨quotient_live hs,(quotient_adjacency (mapped_live hv b) hs).mpr attaches⟩
  have three : ([left,right,third] : List Nat).Nodup := by
    have ab : left ≠ right := fun eq => apart (mapped_name_injective r b eq)
    have ac : third ≠ left := mark_padding_ne_mapped layout hs pad ha b
    have bc : third ≠ right := mark_padding_ne_mapped layout hs pad hc b
    simp [ab,ac.symm,bc.symm]
  have count : 3 ≤ (neighbourhood q here).length := three.length_le_of_subset (by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact leftNear
    rcases List.mem_pair.mp h with rfl | rfl
    · exact rightNear
    · exact thirdNear)
  have alive := mapped_quotient layout hv b
  refine List.mem_filter.mpr ⟨alive,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro remove
  exact (Nat.not_lt_of_ge count) ((full_iff_low_degree (initialise_is_full q) alive).mp remove).2

theorem kept_names {g : Graph} {r : List Nat} (layout : Layout g r) {x : Nat} :
    x ∈ kept (quotient g r) ↔ ∃ v ∈ g.1,∃ b,x = siteName (mapped r b v) := by
  constructor
  · intro high
    obtain ⟨s,hs,rfl,_⟩ := raw_of_quotient (List.mem_filter.mp high).1
    rcases live_cases.mp hs with ⟨v,hv,b,rfl⟩ | ⟨v,hv,k,hk,b,j,hj,rfl⟩ | ⟨v,hv,out,rfl⟩ | ⟨v,hv,out,b,j,hj,rfl⟩
    · exact ⟨v,layout.contained hv,b,by simp [mapped,hv]⟩
    · exact (chamber_removed hv hk hj high).elim
    · exact ⟨v,hv,false,by simp [mapped,out]⟩
    · exact (ballast_removed hv out hj high).elim
  · rintro ⟨v,hv,b,rfl⟩
    exact mapped_kept layout hv b

end CanonicalResidual.ColourApexFold.PairedRetraction.Regularized
