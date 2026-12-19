import ResidualScopeQuadraticMomentPatches

/-! A leaf edge adds two free classes of moments and one uniquely determined product. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

private def scatter (a : Point) (u v : Nat) : Point :=
  Function.update (Function.update a u false) v true

private theorem scatter_preserves {base : Hypergraph} {d : Finset Nat} {a : Point}
    (cover : base.biUnion id ⊆ d) (model : Coloring base a) {p u v : Nat}
    (ou : u ∉ d) (ov : v ∉ d) (uv : u ≠ v) :
    Coloring (insert ({p,u,v} : Finset Nat) base) (scatter a u v) := by
  intro e used
  rcases Finset.mem_insert.mp used with rfl | old
  · refine ⟨v,by simp,u,by simp,?_ ,?_⟩
    · simp [scatter]
    · simp [scatter,Function.update_of_ne uv]
  · apply mixed_transfer (model e old)
    intro x hx
    have inD := cover (Finset.mem_biUnion.mpr ⟨e,old,hx⟩)
    have xu : x ≠ u := fun h => ou (h ▸ inD)
    have xv : x ≠ v := fun h => ov (h ▸ inD)
    simp [scatter,Function.update_of_ne xu,Function.update_of_ne xv]

private def plant (a : Point) (p spare : Nat) : Point := Function.update a spare (!(a p))

private theorem leaf_flip_valid {base : Hypergraph} {d : Finset Nat}
    (cover : base.biUnion id ⊆ d) {p : Nat} (hp : p ∈ d) {u v : Nat}
    (ou : u ∉ d) (ov : v ∉ d) (uv : u ≠ v) {a : Point} (old : Coloring base a) :
    Valid (insert ({p,u,v} : Finset Nat) base) (flip (plant a p v) u) := by
  intro b hb
  have form : ∃ bit : Bool, b = Function.update (plant a p v) u bit := by
    simp only [flip,List.mem_cons,List.not_mem_nil,or_false] at hb
    exact hb.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨bit,rfl⟩ := form
  intro e used
  rcases Finset.mem_insert.mp used with rfl | rest
  · have pu : p ≠ u := fun h => ou (h ▸ hp)
    have pv : p ≠ v := fun h => ov (h ▸ hp)
    have atP : Function.update (plant a p v) u bit p = a p := by
      simp [plant,Function.update_of_ne pu,Function.update_of_ne pv]
    have atV : Function.update (plant a p v) u bit v = !(a p) := by
      simp [plant,Function.update_of_ne (Ne.symm uv)]
    cases shade : a p
    · exact ⟨v,by simp,p,by simp,by simpa [shade] using atV,atP.trans shade⟩
    · exact ⟨p,by simp,v,by simp,atP.trans shade,by simpa [shade] using atV⟩
  · apply mixed_transfer (old e rest)
    intro x hx
    have inD := cover (Finset.mem_biUnion.mpr ⟨e,rest,hx⟩)
    have xu : x ≠ u := fun h => ou (h ▸ inD)
    have xv : x ≠ v := fun h => ov (h ▸ inD)
    simp [plant,Function.update_of_ne xu,Function.update_of_ne xv]

private theorem planted_read {d : Finset Nat} {a : Point} {p v x : Nat} (hv : v ∉ d) (hx : x ∈ d) :
    plant a p v x = a x := by
  have ne : x ≠ v := by intro same; subst x; exact hv hx
  exact Function.update_of_ne ne _ _

private theorem diag_patch {base : Hypergraph} {d : Finset Nat} (cover : base.biUnion id ⊆ d)
    {p : Nat} (hp : p ∈ d) {u v : Nat} (ou : u ∉ d) (ov : v ∉ d) (uv : u ≠ v)
    {a : Point} (old : Coloring base a) :
    let ws := flip (plant a p v) u
    charge ws = false ∧ Valid (insert ({p,u,v} : Finset Nat) base) ws ∧
      (∀ q ∈ d ×ˢ d, moment ws q = false) ∧
      ∀ q ∈ ({(u,u),(v,v)} : Finset Coord), moment ws q = decide (q = (u,u)) := by
  refine ⟨flip_charge _ _,leaf_flip_valid cover hp ou ov uv old,?_,?_⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact flip_away _ (fun eq => ou (eq ▸ hi)) (fun eq => ou (eq ▸ hj))
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | tail
    · simp [flip_self]
    · obtain rfl := Finset.mem_singleton.mp tail
      rw [flip_away _ (Ne.symm uv) (Ne.symm uv)]
      simp [Ne.symm uv]

private theorem cross_patch {base : Hypergraph} {d : Finset Nat} (cover : base.biUnion id ⊆ d)
    {p : Nat} (hp : p ∈ d) {u v : Nat} (ou : u ∉ d) (ov : v ∉ d) (uv : u ≠ v)
    {a : Point} (x : Nat) (colors : ∀ bit, Coloring base (Function.update a x bit)) :
    let ws := rectangles (plant (Function.update a x false) p v) (plant (Function.update a x true) p v) u
    charge ws = false ∧ Valid (insert ({p,u,v} : Finset Nat) base) ws ∧
      (∀ q ∈ (d ×ˢ d) ∪ ({(u,u),(v,v)} : Finset Coord), moment ws q = false) ∧
      ∀ q ∈ ({u,v} : Finset Nat) ×ˢ d, moment ws q = decide (q = (u,x)) := by
  refine ⟨rectangles_charge ..,valid_append (leaf_flip_valid cover hp ou ov uv (colors false))
    (leaf_flip_valid cover hp ou ov uv (colors true)),?_,?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with kept | diag
    · rcases q with ⟨i,j⟩
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp kept
      exact rectangles_away _ _ (fun eq => ou (eq ▸ hi)) (fun eq => ou (eq ▸ hj))
    · rcases Finset.mem_insert.mp diag with rfl | other
      · exact rectangles_self _ _ _
      · obtain rfl := Finset.mem_singleton.mp other
        exact rectangles_away _ _ (Ne.symm uv) (Ne.symm uv)
  · rintro ⟨c,y⟩ used
    obtain ⟨left,right⟩ := Finset.mem_product.mp used
    have yu : y ≠ u := fun h => ou (h ▸ right)
    rcases Finset.mem_insert.mp left with rfl | second
    · rw [rectangles_cross _ _ yu,planted_read ov right,planted_read ov right]
      by_cases atX : y = x
      · subst y
        simp
        decide
      · simp [atX]
        cases a y <;> rfl
    · obtain rfl := Finset.mem_singleton.mp second
      rw [rectangles_away _ _ (Ne.symm uv) yu]
      simp [Ne.symm uv]

private theorem pivot_moment {p u v : Nat} (pu : p ≠ u) (pv : p ≠ v) (uv : u ≠ v)
    {m : Nat → Bool} (target : (edgeEquation ({p,u,v} : Finset Nat)).Holds m)
    {ws : Points} (odd : charge ws = true) (ok : ∀ a ∈ ws, Mixed ({p,u,v} : Finset Nat) a)
    (pp : moment ws (p,p) = m (atom p)) (uu : moment ws (u,u) = m (atom u))
    (vv : moment ws (v,v) = m (atom v)) (up : moment ws (u,p) = m (pair u p))
    (vp : moment ws (v,p) = m (pair v p)) : moment ws (u,v) = m (pair u v) := by
  let e : Finset Nat := {p,u,v}
  have size : e.card = 3 := by simp [e,pu,pv,uv]
  have single : ThreeUniform {e} := fun g hg => (Finset.mem_singleton.mp hg).symm ▸ size
  let g (i : Nat) : Bool := (ws.map (fun a => interpret a i)).sum
  have samples : FullHull {e} g := by
    refine ⟨ws,odd,fun a ha q hq => (Finset.mem_singleton.mp hq).symm ▸ ok a ha,?_⟩
    intro x _ y _
    simp only [g,interpret_pair]
  have law := (edge_eqs single).mp (equations_of_full_hull single samples) e (by simp)
  have left := read_edge size (x := p) (y := u) (z := v) rfl law
  have right := read_edge size (x := p) (y := u) (z := v) rfl target
  have mono (i : Nat) : g (atom i) = moment ws (i,i) := by simp only [g,moment,interpret_atom,Bool.and_self]
  have bi (i j : Nat) : g (pair i j) = moment ws (i,j) := by simp only [g,moment,interpret_pair]
  have reorder (a b c d e f : Bool) : a+b+c+d+e+f = (a+b+d+e+f)+c := by abel
  unfold addSix at left right
  rw [bi,bi,bi,mono,mono,mono,moment_symm ws p u,moment_symm ws p v,up,vp,pp,uu,vv,
    pair_comm u p,pair_comm v p,reorder] at left
  rw [reorder] at right
  exact add_left_cancel (left.trans right.symm)

theorem leaf_extension {base : Hypergraph} {d : Finset Nat} (cover : base.biUnion id ⊆ d)
    {p u v : Nat} (hp : p ∈ d) (ou : u ∉ d) (ov : v ∉ d) (uv : u ≠ v)
    (directions : ∀ x ∈ d, ∃ a : Point, ∀ b, Coloring base (Function.update a x b))
    {m : Nat → Bool} (old : DomainHull base d m)
    (target : (edgeEquation ({p,u,v} : Finset Nat)).Holds m) :
    DomainHull (insert ({p,u,v} : Finset Nat) base) (insert u (insert v d)) m := by
  classical
  obtain ⟨xs,odd,good,match_⟩ := old
  have live : xs ≠ [] := by intro gone; simp [gone,charge] at odd
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ live
  let seed := xs.map (fun q => scatter q u v)
  let keep := d ×ˢ d
  let diag : Finset Coord := {(u,u),(v,v)}
  let across := ({u,v} : Finset Nat) ×ˢ d
  have reverseEdge : ({p,v,u} : Finset Nat) = {p,u,v} := by rw [Finset.pair_comm v u]
  have reverseDiag : ({(v,v),(u,u)} : Finset Coord) = diag := Finset.pair_comm _ _
  have reverseAcross : ({v,u} : Finset Nat) ×ˢ d = across := by rw [Finset.pair_comm v u]
  have seedOdd : charge seed = true := by simpa only [charge,seed,List.map_map,Function.comp_def] using odd
  have seedOk : Valid (insert ({p,u,v} : Finset Nat) base) seed := by
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact scatter_preserves cover (good b hb) ou ov uv
  have seedRead : ReadsOn seed keep m := by
    rintro ⟨i,j⟩ seen
    obtain ⟨idom,jdom⟩ := Finset.mem_product.mp seen
    have iu : i ≠ u := fun h => ou (h ▸ idom)
    have iv : i ≠ v := fun h => ov (h ▸ idom)
    have ju : j ≠ u := fun h => ou (h ▸ jdom)
    have jv : j ≠ v := fun h => ov (h ▸ jdom)
    simpa only [seed,moment,List.map_map,Function.comp_def,scatter,
      Function.update_of_ne iu,Function.update_of_ne iv,Function.update_of_ne ju,Function.update_of_ne jv]
      using match_ (i,j) seen
  obtain ⟨mid,midOdd,midOk,midReads⟩ := extend_moments seed seedOdd seedOk keep diag m seedRead (by
    intro col seen
    rcases Finset.mem_insert.mp seen with rfl | tail
    · exact ⟨flip (plant a p v) u,diag_patch cover hp ou ov uv (good a ha)⟩
    · obtain rfl := Finset.mem_singleton.mp tail
      have other := diag_patch (u := v) (v := u) cover hp ov ou uv.symm (good a ha)
      exact ⟨flip (plant a p u) v,by simpa only [keep,reverseEdge,reverseDiag] using other⟩)
  obtain ⟨ws,parity,model,values⟩ := extend_moments mid midOdd midOk (keep ∪ diag) across m midReads (by
    rintro ⟨root,x⟩ seen
    obtain ⟨allowed,xd⟩ := Finset.mem_product.mp seen
    rcases Finset.mem_insert.mp allowed with atLeft | rest
    · change root = u at atLeft
      subst root
      obtain ⟨b,can⟩ := directions x xd
      exact ⟨rectangles (plant (Function.update b x false) p v)
        (plant (Function.update b x true) p v) u,cross_patch cover hp ou ov uv x can⟩
    · have atRight := Finset.mem_singleton.mp rest
      change root = v at atRight
      subst root
      obtain ⟨b,can⟩ := directions x xd
      have other := cross_patch (u := v) (v := u) cover hp ov ou uv.symm x can
      exact ⟨rectangles (plant (Function.update b x false) p u)
        (plant (Function.update b x true) p u) v,
        by simpa only [keep,reverseEdge,reverseDiag,reverseAcross] using other⟩)
  have kept (i j : Nat) (hi : i ∈ d) (hj : j ∈ d) : moment ws (i,j) = m (pair i j) :=
    values _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi,hj⟩)))
  have left : moment ws (u,u) = m (pair u u) :=
    values _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [diag])))
  have right : moment ws (v,v) = m (pair v v) :=
    values _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [diag])))
  have joined (i j : Nat) (hi : i ∈ ({u,v} : Finset Nat)) (hj : j ∈ d) : moment ws (i,j) = m (pair i j) :=
    values _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hi,hj⟩))
  have middle := pivot_moment (p := p) (u := u) (v := v)
    (fun h => ou (h ▸ hp)) (fun h => ov (h ▸ hp)) uv target parity
    (fun a ha => model a ha _ (Finset.mem_insert_self _ _))
    (by simpa only [pair,ite_true] using kept p p hp hp)
    (by simpa only [pair,ite_true] using left) (by simpa only [pair,ite_true] using right)
    (joined u p (by simp) hp) (joined v p (by simp) hp)
  refine ⟨ws,parity,model,?_⟩
  rintro ⟨i,j⟩ seen
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp seen
  simp only [Finset.mem_insert] at hi hj
  rcases hi with iu | iv | hi
  · subst i
    rcases hj with ju | jv | hj
    · subst j; exact left
    · subst j; exact middle
    · exact joined u j (by simp) hj
  · subst i
    rcases hj with ju | jv | hj
    · subst j; rw [moment_symm,pair_comm]; exact middle
    · subst j; exact right
    · exact joined v j (by simp) hj
  · rcases hj with ju | jv | hj
    · subst j; rw [moment_symm,pair_comm]; exact joined u i (by simp) hi
    · subst j; rw [moment_symm,pair_comm]; exact joined v i (by simp) hi
    · exact kept i j hi hj

end CanonicalResidual.NAE.QuadraticMoments
