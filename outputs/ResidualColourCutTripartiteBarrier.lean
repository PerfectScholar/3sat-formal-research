import ResidualColourCutTripartite

namespace CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite

open ColourDomain ColourDomain.HallPeel

private def witnesses (k : Nat) : List Nat := if k < 5 then [5,6,7] else [2,3,4]

private theorem witness_shape (k : Nat) :
    (witnesses k).Nodup ∧ (witnesses k).length = 3 := by
  unfold witnesses
  split <;> decide

private theorem witness_roles {k x : Nat} (hk : k < 8) (used : x ∈ witnesses k) :
    2 ≤ x ∧ x < 8 ∧ role k ≠ role x := by
  have cert : ∀ a : Fin 8,(witnesses a.val).all
      (fun v => decide (2 ≤ v ∧ v < 8 ∧ role a.val ≠ role v)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (cert ⟨k,hk⟩) x used)

private theorem three_neighbours {g : Graph} {v : Nat} {ws : List Nat}
    (unique : ws.Nodup) (len : ws.length = 3) (sub : ws ⊆ neighbourhood g v) :
    3 ≤ (neighbourhood g v).length := by
  have sets : ws.toFinset ⊆ (neighbourhood g v).toFinset := fun _ used =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp used))
  have bigger := Finset.card_le_card sets
  have nodup : (neighbourhood g v).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup nodup,len] at bigger
  exact bigger

private theorem mapped_witnesses (i : Fin 3) {k : Nat} (hk : k < 8) :
    ((witnesses k).map (vertex i)).Nodup ∧
    ((witnesses k).map (vertex i)).length = 3 ∧
    ∀ v ∈ (witnesses k).map (vertex i),v ∈ body i ∧ adjacent joined (vertex i k) v = true := by
  obtain ⟨distinct,three⟩ := witness_shape k
  have inject : Function.Injective (vertex i) := by intro a b same; unfold vertex at same; omega
  refine ⟨distinct.map inject,by simpa using three,?_⟩
  intro u used
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
  obtain ⟨a,b,c⟩ := witness_roles hk hx
  exact ⟨body_view.mpr ⟨x,a,b,rfl⟩,adjacent_offsets i hk b c⟩

theorem body_degree_core (i : Fin 3) : DegreeCore joined (body i) := by
  refine ⟨fun v used => ?_,fun v used => ?_⟩
  · obtain ⟨k,_,hi,rfl⟩ := body_view.mp used
    exact offset_live i hi
  · obtain ⟨k,_,hi,rfl⟩ := body_view.mp used
    obtain ⟨distinct,n,w⟩ := mapped_witnesses i hi
    refine three_neighbours distinct n (fun x use => mem_neighbourhood.mpr ?_)
    obtain ⟨inside,edge⟩ := w x use
    exact ⟨inside,(induced_adjacent (g := joined) used inside).trans edge⟩

theorem joined_degree_core : DegreeCore joined joined.1 := by
  refine ⟨fun _ used => used,fun v live => ?_⟩
  rw [OnePortPeel.induce_self joined_scope]
  by_cases root : v = 0
  · subst v
    apply three_neighbours (ws := [1,9,17]) (by decide) rfl
    intro u used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact mem_neighbourhood.mpr ⟨by decide,root_edge (0 : Fin 3)⟩
    · exact mem_neighbourhood.mpr ⟨by decide,root_edge (1 : Fin 3)⟩
    · exact mem_neighbourhood.mpr ⟨by decide,root_edge (2 : Fin 3)⟩
  · obtain ⟨i,k,hk,rfl⟩ := vertex_view live root
    obtain ⟨distinct,n,good⟩ := mapped_witnesses i hk
    apply three_neighbours distinct n
    intro u used
    obtain ⟨h,edge⟩ := good u used
    exact mem_neighbourhood.mpr ⟨(body_degree_core i).1 h,edge⟩

private def avoid (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private def coloursBy (target root wanted group : Fin 3) : Fin 3 :=
  if group = 0 then avoid root wanted
  else if group = target then wanted else avoid (avoid root wanted) wanted

private theorem colours_injective (target root wanted : Fin 3) (nonzero : target ≠ 0) :
    Function.Injective (coloursBy target root wanted) := by
  have checked : ∀ t r c a b : Fin 3,t ≠ 0 → a ≠ b → coloursBy t r c a ≠ coloursBy t r c b :=
    by decide +kernel
  intro a b equal
  by_contra different
  exact checked target root wanted a b nonzero different equal

private theorem colours_root (t r c : Fin 3) : coloursBy t r c 0 ≠ r := by
  have checked : ∀ x y : Fin 3,avoid x y ≠ x := by decide +kernel
  simpa [coloursBy] using checked r c

private theorem colours_target (t r c : Fin 3) (notZero : t ≠ 0) :
    coloursBy t r c t = c := by simp [coloursBy,notZero]

theorem recolour_arm {before : Nat → Fin 3} (fit : Proper joined before)
    (i : Fin 3) {v : Nat} (free : v ∈ body i) (wanted : Fin 3) :
    ∃ paint : Nat → Fin 3,Proper joined paint ∧ paint v = wanted ∧
      ∀ x ∉ arm i,paint x = before x := by
  obtain ⟨k,lower,upper,rfl⟩ := body_view.mp free
  let target := role k
  have nz : target ≠ 0 := by
    have a : ¬ k < 2 := by omega
    by_cases b : k < 5 <;> simp [target,role,a,b]
  let colour := coloursBy target (before 0) wanted
  let paint (x : Nat) := if x ∈ arm i then colour (role ((x-1)%8)) else before x
  have keep (x : Nat) (off : x ∉ arm i) : paint x = before x := ite_eq_right off
  have read (l : Nat) (hl : l < 8) : paint (vertex i l) = colour (role l) := by
    change (if vertex i l ∈ arm i then colour (role ((vertex i l-1)%8)) else before (vertex i l)) = _
    rw [ite_eq_left (arm_offset i hl),index_of i hl]
  have other (j : Fin 3) (apart : i ≠ j) (l : Nat) (hl : l < 8) :
      paint (vertex j l) = before (vertex j l) :=
    keep _ (fun here => apart (unique_arm here (arm_offset j hl)))
  have good {a b : Nat} (ha : a ∈ joined.1) (hb : b ∈ joined.1) (used : (a,b) ∈ joined.2) :
      paint a ≠ paint b := by
    have original := fit a ha b hb (adjacent_iff.mpr (.inl used))
    rcases edge_view used with ⟨j,rfl,rfl⟩ | ⟨j,l,r,h,rfl,rfl⟩
    · rw [keep 0 (root_outside i)]
      by_cases same : i = j
      · subst j
        rw [read 0 (by decide)]
        exact (colours_root target (before 0) wanted).symm
      · rw [other j same 0 (by decide)]
        exact original
    · obtain ⟨h₁,h₂,diff⟩ := links_roles h
      by_cases same : i = j
      · subst j
        rw [read l h₁,read r h₂]
        exact fun same => diff (colours_injective target (before 0) wanted nz same)
      · rw [other j same l h₁, other j same r h₂]
        exact original
  refine ⟨paint,fun a ha b hb edge => ?_,(read k upper).trans (colours_target target (before 0) wanted nz),keep⟩
  exact (adjacent_iff.mp edge).elim (good ha hb) (fun h => (good hb ha h).symm)

private theorem nonempty_body (i : Fin 3) : body i ≠ [] :=
  List.ne_nil_of_mem (body_view.mpr ⟨2,by decide,by decide,rfl⟩)

private theorem missed_arm (e : Edge) : ∃ i : Fin 3,e.1 ∉ arm i ∧ e.2 ∉ arm i := by
  have off {x : Nat} {i j : Fin 3} (used : x ∈ arm i) (apart : i ≠ j) : x ∉ arm j :=
    fun twice => apart (unique_arm used twice)
  by_cases a : e.1 ∈ arm 0
  · by_cases b : e.2 ∈ arm 1
    · exact ⟨2,off a (by decide),off b (by decide)⟩
    · exact ⟨1,off a (by decide),b⟩
  · by_cases b : e.2 ∈ arm 0
    · by_cases c : e.1 ∈ arm 1
      · exact ⟨2,off c (by decide),off b (by decide)⟩
      · exact ⟨1,c,off b (by decide)⟩
    · exact ⟨0,a,b⟩

theorem joined_colourable : Colourable joined 3 := ⟨baseline,baseline_proper⟩

theorem joined_flexible_phases : FlexiblePhases joined := by
  intro e a b same has
  obtain ⟨f,proper,first,second⟩ := has
  obtain ⟨i,offA,offB⟩ := missed_arm e
  refine ⟨body i,nonempty_body i,body_degree_core i,
    fun v used => joined_loopless v ((body_degree_core i).1 used),fun v used c => ?_⟩
  obtain ⟨new,fit,colour,stable⟩ := recolour_arm proper i used c
  have one := (initialise_exact joined new).mpr fit
  have pinA := (pin_exact (g := joined) (p := (e.1,0)) a new).mpr
    ⟨one,congrArg Fin.val ((stable e.1 offA).trans first)⟩
  have pinB := (pin_exact (g := joined) (p := (e.2,(TwoPortProjection.phaseColour same).val)) b new).mpr
    ⟨pinA,congrArg Fin.val ((stable e.2 offB).trans second)⟩
  exact ⟨new,pinB,colour⟩

theorem joined_undecided_without_factor : HallPeel.solveGraph joined = none := by
  rw [HallPeel.solveGraph,peel_graph_fixed_of_degree_core joined_scope joined_loopless joined_degree_core]
  have free : FlexibleCore (joined,initialise joined) (body 0) := by
      refine ⟨body_degree_core 0,fun v used => joined_loopless v ((body_degree_core 0).1 used),fun v used c => ?_⟩
      obtain ⟨f,fit,shade,_⟩ := recolour_arm baseline_proper 0 used c
      exact ⟨f,(initialise_exact joined f).mpr fit,shade⟩
  exact solve_core_misses_flexible_phases (nonempty_body 0) free joined_colourable joined_flexible_phases

end CanonicalResidual.ColourApexFold.CutFactor.JoinedTripartite
