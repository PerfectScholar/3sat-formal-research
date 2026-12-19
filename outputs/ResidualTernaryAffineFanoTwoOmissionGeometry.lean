import ResidualTernaryAffineFanoTwoOmission

/-! Three small-hole colorings recover the two remaining large color classes. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

abbrev SafeHoles (h : Names) : Prop := ∀ L ∈ fanoTriples, ¬ (∀ v ∈ L, v ∈ h)

def recolor (b : Bool) (h : Names) : Assignment := fun v => if v ∈ h then !b else b

private theorem recolor_original (a : Assignment) (b : Bool) {v : Nat} (used : v ∈ activeNames) :
    recolor b (holes a b) v = a v := by
  cases h : a v <;> cases b <;> simp [recolor,mem_holes,used,h]

private theorem pair_safe (u v : Nat) : SafeHoles [u,v] := by
  have data : ∀ L ∈ fanoTriples, L.Nodup ∧ L.length = 3 := by decide +kernel
  intro L used all
  obtain ⟨distinct,len⟩ := data L used
  have size := distinct.length_le_of_subset (l₂ := [u,v]) (fun v hv => all v hv)
  simp [len] at size

private def free (p q : Nat) : Names := activeNames.filter fun v => (v != p) && (v != q)

private def triangle (p q : Nat) : Nat × Nat × Nat :=
  ((free p q).getD 0 0,(free p q).getD 1 0,(free p q).getD 2 0)

private def adjacentDrops (p q t : Nat) : Nat × Nat :=
  let u := ((free p q).find? (· != t)).getD 0
  let v := ((free p q).find? (fun v => !(lineOf t u).contains v)).getD 0
  (u,v)

private theorem triangle_data : ∀ p ∈ activeNames, ∀ q ∈ activeNames,
    let (u,v,w) := triangle p q
    u ∈ free p q ∧ v ∈ free p q ∧ w ∈ free p q ∧ u ≠ v ∧ v ≠ w ∧ w ≠ u := by decide +kernel

set_option synthInstance.maxSize 440 in
private theorem adjacent_data : ∀ p ∈ activeNames, ∀ q ∈ activeNames, ∀ t ∈ activeNames,
    let (u,v) := adjacentDrops p q t
    u ∈ free p q ∧ v ∈ free p q ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ SafeHoles [t,u,v] := by
  decide +kernel

private theorem mem_free {p q v : Nat} : v ∈ free p q ↔ v ∈ activeNames ∧ v ≠ p ∧ v ≠ q := by
  simp [free]

def GoodPoint (a : Assignment) (p q : Nat) (s : Entry) : Prop :=
  s ∈ samples ∧ paint s p = a p ∧ paint s q = a q ∧
    ∀ r ∈ fano, r.eval a = true → r.eval (paint s) = true

private theorem false_of_monochrome {d : Entry} {a : Assignment}
    (mono : ∀ v ∈ d.1, a v = !d.2) : (clause d).eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,listed,eq⟩ := (Clause.eval_eq_true_iff ..).mp hit
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp listed
  have different := (mono v used).symm.trans eq
  cases h : d.2 <;> simp [h] at different

private theorem safe_color {h : Names} (safe : SafeHoles h) {d : Entry} (source : d ∈ entries)
    {b : Bool} (bad : (clause d).eval (recolor b h) = false) : (!d.2) = b := by
  by_contra other
  apply safe d.1 (entry_mem.mp source)
  intro v member
  by_contra outside
  apply other
  have equal : b = !d.2 := by
    simpa only [recolor,ite_eq_right outside] using false_row_color bad member
  exact equal.symm

private theorem recolor_good {a : Assignment} {b : Bool} {h : Names} {p q : Nat}
    (scopeP : p ∈ activeNames) (scopeQ : q ∈ activeNames)
    (inside : h ⊆ activeNames) (unique : h.Nodup) (enough : 2 ≤ h.length)
    (safe : SafeHoles h) (covers : holes a b ⊆ h)
    (guardP : (p ∈ h ↔ p ∈ holes a b)) (guardQ : (q ∈ h ↔ q ∈ holes a b)) :
    ∃ s, GoodPoint a p q s ∧ ∀ v ∈ activeNames, paint s v = recolor b h v := by
  obtain ⟨d,used,bad⟩ := a_violation (recolor b h)
  have sameColor := safe_color safe used bad
  have captured : h ⊆ holes (recolor b h) b := by
    intro v present
    exact mem_holes.mpr ⟨inside present,by cases b <;> simp [recolor,present]⟩
  have size := enough.trans (unique.length_le_of_subset captured)
  obtain ⟨s,listed,agree⟩ := small_has_sample used bad (by simpa only [sameColor] using size)
  have pinP : paint s p = a p := by
    rw [agree p scopeP]
    simpa only [recolor,guardP] using recolor_original a b scopeP
  have pinQ : paint s q = a q := by
    rw [agree q scopeQ]
    simpa only [recolor,guardQ] using recolor_original a b scopeQ
  refine ⟨s,⟨listed,pinP,pinQ,?_⟩,agree⟩
  intro r hr hit
  rw [points_agree_on_rows agree hr]
  by_contra failed
  rw [← entries_rows] at hr
  obtain ⟨k,listedK,rfl⟩ := List.mem_map.mp hr
  have falseK := Bool.eq_false_iff.mpr failed
  have kMatch := safe_color safe listedK falseK
  have colors : ∀ v ∈ k.1, a v = !k.2 := by
    intro v used
    have outside : v ∉ h := by
      intro isHole
      have eq := false_row_color falseK used
      cases b <;> simp [recolor,isHole,kMatch] at eq
    rw [kMatch]
    have src : clause k ∈ fano := by rw [← entries_rows]; exact List.mem_map_of_mem listedK
    have domain : v ∈ activeNames := row_inside src (by simpa [clause] using used)
    by_contra other
    exact outside (covers (mem_holes.mpr ⟨domain,other⟩))
  exact Bool.noConfusion ((false_of_monochrome colors).symm.trans hit)

private theorem xor_triangle (b : Bool) {u v w : Nat} (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u)
    (x : Nat) : recolor b [u,v] x + recolor b [v,w] x + recolor b [w,u] x = b := by
  by_cases eu : x = u
  · subst x
    cases b <;> simp [recolor,uv,Ne.symm wu,Bool.add_eq_xor]
  by_cases ev : x = v
  · subst x
    cases b <;> simp [recolor,vw,eu,Bool.add_eq_xor]
  by_cases ew : x = w
  · subst x
    cases b <;> simp [recolor,eu,ev,Bool.add_eq_xor]
  cases b <;> simp [recolor,eu,ev,ew,Bool.add_eq_xor]

private theorem xor_adjacent (b : Bool) {t u v : Nat} (uv : u ≠ v)
    (x : Nat) :
    recolor b [t,u] x + recolor b [t,v] x + recolor b [t,u,v] x = recolor b [t] x := by
  by_cases et : x = t
  · subst x
    cases b <;> simp [recolor,Bool.add_eq_xor]
  by_cases eu : x = u
  · subst x
    cases b <;> simp [recolor,et,uv,Bool.add_eq_xor]
  by_cases ev : x = v
  · subst x
    cases b <;> simp [recolor,et,eu,Bool.add_eq_xor]
  cases b <;> simp [recolor,et,eu,ev,Bool.add_eq_xor]

/-- Every coloring of a two-pin slice is an odd sum of three admitted samples on the source labels. -/
theorem triple_cover (a : Assignment) {p q : Nat} (scopeP : p ∈ activeNames) (scopeQ : q ∈ activeNames) :
    ∃ x y z, GoodPoint a p q x ∧ GoodPoint a p q y ∧ GoodPoint a p q z ∧
      ∀ v ∈ activeNames, a v = paint x v + paint y v + paint z v := by
  obtain ⟨d,source,bad⟩ := a_violation a
  let b := !d.2
  by_cases many : 2 ≤ (holes a b).length
  · obtain ⟨s,used,same⟩ := small_has_sample source bad many
    have good : GoodPoint a p q s := ⟨used,same p scopeP,same q scopeQ,fun r hr hit =>
      (points_agree_on_rows same hr).trans hit⟩
    refine ⟨s,s,s,good,good,good,fun v hv => ?_⟩
    rw [same v hv]
    cases h : a v <;> decide
  cases shape : holes a b with
  | nil =>
    obtain ⟨hu,hv,hw,uv,vw,wu⟩ := triangle_data p scopeP q scopeQ
    obtain ⟨uDom,up,uq⟩ := mem_free.mp hu
    obtain ⟨vDom,vp,vq⟩ := mem_free.mp hv
    obtain ⟨wDom,wp,wq⟩ := mem_free.mp hw
    have pair (i j : Nat) (iDom : i ∈ activeNames) (jDom : j ∈ activeNames) (ij : i ≠ j)
        (ip : i ≠ p) (iq : i ≠ q) (jp : j ≠ p) (jq : j ≠ q) :
        ∃ s, GoodPoint a p q s ∧ ∀ k ∈ activeNames, paint s k = recolor b [i,j] k := by
      apply recolor_good scopeP scopeQ (h := [i,j]) (by simpa using And.intro iDom jDom)
        (by simp [ij]) (by simp) (pair_safe i j)
      · simp [shape]
      · simp [shape,Ne.symm ip,Ne.symm jp]
      · simp [shape,Ne.symm iq,Ne.symm jq]
    obtain ⟨x,hx,readX⟩ := pair _ _ uDom vDom uv up uq vp vq
    obtain ⟨y,hy,readY⟩ := pair _ _ vDom wDom vw vp vq wp wq
    obtain ⟨z,hz,readZ⟩ := pair _ _ wDom uDom wu wp wq up uq
    refine ⟨x,y,z,hx,hy,hz,fun k hk => ?_⟩
    rw [readX k hk,readY k hk,readZ k hk,xor_triangle b uv vw wu]
    simpa [shape,recolor] using (recolor_original a b hk).symm
  | cons t tail =>
    cases tail with
    | cons n rest => simp [shape] at many
    | nil =>
      have tHole : t ∈ holes a b := by rw [shape]; simp
      have tDom : t ∈ activeNames := (mem_holes.mp tHole).1
      let u := (adjacentDrops p q t).1
      let v := (adjacentDrops p q t).2
      have data : u ∈ free p q ∧ v ∈ free p q ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ SafeHoles [t,u,v] :=
        adjacent_data p scopeP q scopeQ t tDom
      obtain ⟨hu,hv,tu,tv,uv,avoids⟩ := data
      obtain ⟨uDom,up,uq⟩ := mem_free.mp hu
      obtain ⟨vDom,vp,vq⟩ := mem_free.mp hv
      have pair (i : Nat) (iDom : i ∈ activeNames) (ti : t ≠ i) (ip : i ≠ p) (iq : i ≠ q) :
          ∃ s, GoodPoint a p q s ∧ ∀ k ∈ activeNames, paint s k = recolor b [t,i] k := by
        apply recolor_good scopeP scopeQ (h := [t,i]) (by simpa using And.intro tDom iDom)
          (by simp [ti]) (by simp) (pair_safe t i)
        · simp [shape]
        · simp [shape,Ne.symm ip]
        · simp [shape,Ne.symm iq]
      obtain ⟨x,hx,readX⟩ := pair _ uDom tu up uq
      obtain ⟨y,hy,readY⟩ := pair _ vDom tv vp vq
      have three : ∃ s, GoodPoint a p q s ∧ ∀ k ∈ activeNames, paint s k = recolor b [t,u,v] k := by
        apply recolor_good scopeP scopeQ (h := [t,u,v])
          (by simpa using And.intro tDom (And.intro uDom vDom))
          (by simp [tu,tv,uv]) (by simp) avoids
        · simp [shape]
        · simp [shape,Ne.symm up,Ne.symm vp]
        · simp [shape,Ne.symm uq,Ne.symm vq]
      obtain ⟨z,hz,readZ⟩ := three
      refine ⟨x,y,z,hx,hy,hz,fun k hk => ?_⟩
      rw [readX k hk,readY k hk,readZ k hk,xor_adjacent b uv]
      simpa only [shape] using (recolor_original a b hk).symm

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission
