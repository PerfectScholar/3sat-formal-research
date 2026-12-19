import ResidualColourLargeGirthPadding

namespace CanonicalResidual.ColourApexFold.LargeGirthPadding

open SquareParityPadding (Scoped Loopless)

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

private def common (a b : Nat) : List Nat := (shadows fragment a).filter (adjacent fragment b)

private def shortCheck (a b : Nat) : Bool :=
  (a == b) || decide ((common a b).length ≤ if adjacent fragment a b then 0 else 1)

private theorem template_certificate : fragment.1.all (fun a => fragment.1.all (shortCheck a)) = true := by
  decide +kernel

private theorem template_count {a b : Nat} (ha : a < 23) (hb : b < 23) (different : a ≠ b) :
    (common a b).length ≤ if adjacent fragment a b then 0 else 1 := by
  have outcome := List.all_eq_true.mp
    (List.all_eq_true.mp template_certificate a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp outcome).resolve_left
    (fun same => different (beq_iff_eq.mp same)))

private theorem common_mem {a b x : Nat} (hx : x < 23)
    (ax : adjacent fragment a x = true) (bx : adjacent fragment b x = true) : x ∈ common a b :=
  List.mem_filter.mpr ⟨mem_shadows.mpr ⟨List.mem_range.mpr hx,ax⟩,bx⟩

private theorem template_triangle {a b c : Nat} (ha : a < 23) (hb : b < 23) (hc : c < 23)
    (distinct : a ≠ b) (ab : adjacent fragment a b = true)
    (bc : adjacent fragment b c = true) (ca : adjacent fragment c a = true) : False := by
  have limit : (common a b).length ≤ 0 := by
    simpa [ab] using template_count ha hb distinct
  obtain ⟨i,inside,_⟩ := List.mem_iff_getElem.mp
    (common_mem hc ((adjacent_symm fragment _ _).trans ca) bc)
  omega

private theorem template_square {a b c d : Nat} (ha : a < 23) (hb : b < 23) (hc : c < 23) (hd : d < 23)
    (ac : a ≠ c) (bd : b ≠ d) (eab : adjacent fragment a b = true) (ebc : adjacent fragment b c = true)
    (ecd : adjacent fragment c d = true) (eda : adjacent fragment d a = true) : False := by
  have upper := template_count ha hc ac
  have limit : (common a c).length ≤ 1 := upper.trans (by split <;> omega)
  obtain ⟨i,bi,valB⟩ := List.mem_iff_getElem.mp
    (common_mem hb eab ((adjacent_symm fragment _ _).trans ebc))
  obtain ⟨j,dj,valD⟩ := List.mem_iff_getElem.mp
    (common_mem hd ((adjacent_symm fragment _ _).trans eda) ecd)
  have same : i = j := by omega
  subst j
  exact bd (valB.symm.trans valD)

private theorem template_no_loops (j : Nat) (valid : j < 23) : adjacent fragment j j = false := by
  have cert : fragment.1.all (fun v => !adjacent fragment v v) = true := by decide +kernel
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp cert j (List.mem_range.mpr valid)

private theorem template_ports_not_linked {a b : Nat} (pa : a = 0 ∨ a = 22) (pb : b = 0 ∨ b = 22) :
    adjacent fragment a b = false := by
  rcases pa with rfl | rfl <;> rcases pb with rfl | rfl <;> decide +kernel

private theorem template_ports_end_disjoint {v : Nat} (valid : v < 23)
    (first : adjacent fragment 0 v = true) (second : adjacent fragment 22 v = true) : False := by
  have cert : fragment.1.all (fun x => !(adjacent fragment 0 x && adjacent fragment 22 x)) = true := by
    decide +kernel
  have no := List.all_eq_true.mp cert v (List.mem_range.mpr valid)
  simp [first,second] at no

private theorem low_not_linked {g : Graph} (scope : Scoped g) {a b : Nat}
    (lowA : a < ApexLift.bound g) (lowB : b < ApexLift.bound g)
    (link : adjacent (pad g) a b = true) : False := by
  obtain ⟨i,hi,u,v,hu,hv,edge,ea,eb⟩ := link_cases link
  have portA := image_low_port scope hi hu (ea ▸ lowA)
  have portB := image_low_port scope hi hv (eb ▸ lowB)
  exact Bool.false_ne_true ((template_ports_not_linked portA portB).symm.trans edge)

private theorem low_no_common {g : Graph} (scope : Scoped g) {a b w : Nat}
    (diff : a ≠ b) (ha : a < ApexLift.bound g) (hb : b < ApexLift.bound g)
    (first : adjacent (pad g) a w = true) (second : adjacent (pad g) b w = true) : False := by
  have high : ApexLift.bound g ≤ w := Nat.le_of_not_gt (fun low => low_not_linked scope ha low first)
  obtain ⟨i,hi,ap,apex,ai,wi,firstLocal,aEq,wEq⟩ := link_cases first
  obtain ⟨j,hj,bp,apex',bi,wi',secondLocal,bEq,wEq'⟩ := link_cases second
  obtain ⟨rfl,rfl⟩ := image_high_unique scope hi hj wi wi' (wEq ▸ high) (wEq.symm.trans wEq')
  have aPort := image_low_port scope hi ai (aEq ▸ ha)
  have bPort := image_low_port scope hi bi (bEq ▸ hb)
  rcases aPort with rfl | rfl <;> rcases bPort with rfl | rfl
  · exact diff (aEq.trans bEq.symm)
  · exact template_ports_end_disjoint wi firstLocal secondLocal
  · exact template_ports_end_disjoint wi secondLocal firstLocal
  · exact diff (aEq.trans bEq.symm)

private theorem linked_at {g : Graph} (scope : Scoped g) {i a x y : Nat} (hi : i < g.2.length)
    (ha : a < 23) (imageX : x = image g i a) (high : ApexLift.bound g ≤ x)
    (edge : adjacent (pad g) x y = true) :
    ∃ b < 23, adjacent fragment a b = true ∧ y = image g i b := by
  obtain ⟨j,hj,p,q,hp,hq,link,xf,yf⟩ := link_cases edge
  obtain ⟨rfl,rfl⟩ := image_high_unique scope hi hj ha hp (imageX ▸ high) (imageX.symm.trans xf)
  exact ⟨q,hq,link,yf⟩

private theorem triangle_lift {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c : Nat}
    (ha : ApexLift.bound g ≤ a) (hb : ApexLift.bound g ≤ b) (distinct : a ≠ b)
    (eab : adjacent (pad g) a b = true) (ebc : adjacent (pad g) b c = true)
    (eca : adjacent (pad g) c a = true) : False := by
  obtain ⟨i,hi,x,y,hx,hy,ab,ax,by'⟩ := link_cases eab
  obtain ⟨z,hz,bc,cz⟩ := linked_at scope hi hy by' hb ebc
  obtain ⟨z',hz',ac,cz'⟩ := linked_at scope hi hx ax ha ((adjacent_symm (pad g) _ _).trans eca)
  obtain rfl := image_injective scope noLoop hi hz hz' (cz.symm.trans cz')
  have xy : x ≠ y := fun h => distinct (ax.trans ((congrArg (image g i) h).trans by'.symm))
  exact template_triangle hx hy hz xy ab bc ((adjacent_symm fragment _ _).trans ac)

private theorem no_triangle {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c : Nat}
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (eab : adjacent (pad g) a b = true) (ebc : adjacent (pad g) b c = true)
    (eca : adjacent (pad g) c a = true) : False := by
  by_cases ha : ApexLift.bound g ≤ a
  · by_cases hb : ApexLift.bound g ≤ b
    · exact triangle_lift scope noLoop ha hb ab eab ebc eca
    · have hc := Nat.le_of_not_gt (fun low => low_not_linked scope (Nat.lt_of_not_ge hb) low ebc)
      exact triangle_lift scope noLoop hc ha ca eca eab ebc
  · have hb := Nat.le_of_not_gt (fun low => low_not_linked scope (Nat.lt_of_not_ge ha) low eab)
    have hc := Nat.le_of_not_gt (fun low => low_not_linked scope low (Nat.lt_of_not_ge ha) eca)
    exact triangle_lift scope noLoop hb hc bc ebc eca eab

private theorem square_lift {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c d : Nat}
    (ha : ApexLift.bound g ≤ a) (hb : ApexLift.bound g ≤ b) (hc : ApexLift.bound g ≤ c)
    (ac : a ≠ c) (bd : b ≠ d)
    (eab : adjacent (pad g) a b = true) (ebc : adjacent (pad g) b c = true)
    (ecd : adjacent (pad g) c d = true) (eda : adjacent (pad g) d a = true) : False := by
  obtain ⟨i,hi,x,y,hx,hy,ab,ax,by'⟩ := link_cases eab
  obtain ⟨z,hz,bc,cz⟩ := linked_at scope hi hy by' hb ebc
  obtain ⟨w,hw,cd,dw⟩ := linked_at scope hi hz cz hc ecd
  obtain ⟨w',hw',ad,dw'⟩ := linked_at scope hi hx ax ha ((adjacent_symm (pad g) _ _).trans eda)
  obtain rfl := image_injective scope noLoop hi hw hw' (dw.symm.trans dw')
  have xz : x ≠ z := fun h => ac (ax.trans ((congrArg (image g i) h).trans cz.symm))
  have yw : y ≠ w := fun h => bd (by'.trans ((congrArg (image g i) h).trans dw.symm))
  exact template_square hx hy hz hw xz yw ab bc cd ((adjacent_symm fragment _ _).trans ad)

private theorem no_square {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c d : Nat}
    (ac : a ≠ c) (bd : b ≠ d)
    (eab : adjacent (pad g) a b = true) (ebc : adjacent (pad g) b c = true)
    (ecd : adjacent (pad g) c d = true) (eda : adjacent (pad g) d a = true) : False := by
  by_cases ha : ApexLift.bound g ≤ a
  · by_cases hb : ApexLift.bound g ≤ b
    · by_cases hc : ApexLift.bound g ≤ c
      · exact square_lift scope noLoop ha hb hc ac bd eab ebc ecd eda
      · have hd := Nat.le_of_not_gt (fun low => low_not_linked scope (Nat.lt_of_not_ge hc) low ecd)
        exact square_lift scope noLoop hd ha hb bd.symm ac eda eab ebc ecd
    · have lowB := Nat.lt_of_not_ge hb
      have hc := Nat.le_of_not_gt (fun low => low_not_linked scope lowB low ebc)
      have hd := Nat.le_of_not_gt (fun low => low_no_common scope bd lowB low
        ((adjacent_symm (pad g) _ _).trans eab) eda)
      exact square_lift scope noLoop hc hd ha ac.symm bd.symm ecd eda eab ebc
  · have lowA := Nat.lt_of_not_ge ha
    have hb := Nat.le_of_not_gt (fun low => low_not_linked scope lowA low eab)
    have hd := Nat.le_of_not_gt (fun low => low_not_linked scope low lowA eda)
    have hc := Nat.le_of_not_gt (fun low => low_no_common scope ac lowA low eab
      ((adjacent_symm (pad g) _ _).trans ebc))
    exact square_lift scope noLoop hb hc hd bd ac.symm ebc ecd eda eab

private theorem normalize_twice (g : Graph) : PairQuotient.normalize (PairQuotient.normalize g) =
    PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e used
  have members := PairQuotient.mem_pool.mp used
  exact PairQuotient.normalize_adjacent members.1 members.2.1

private theorem normalized_link (g : Graph) {a b : Nat}
    (ha : a ∈ (PairQuotient.normalize g).1) (hb : b ∈ (PairQuotient.normalize g).1)
    (e : adjacent (PairQuotient.normalize g) a b = true) : adjacent g a b = true :=
  (PairQuotient.normalize_adjacent (g := g) ha hb).symm.trans e

theorem normalized_no_loops {g : Graph} (scope : Scoped g) (noLoop : Loopless g) :
    DiamondReduction.looped (PairQuotient.normalize (pad g)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,ha,link⟩ := List.any_eq_true.mp yes
  obtain ⟨i,hi,u,v,hu,hv,edge,au,av⟩ := link_cases (normalized_link (pad g) ha ha link)
  obtain rfl := image_injective scope noLoop hi hu hv (au.symm.trans av)
  exact Bool.false_ne_true ((template_no_loops u hu).symm.trans edge)

theorem normalized_no_triangles {g : Graph} (scope : Scoped g) (noLoop : Loopless g) :
    OrientationFeedback.triangles (PairQuotient.normalize (pad g)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,b,c⟩ used
  obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  obtain ⟨bMem,ab⟩ := List.mem_filter.mp hv
  obtain ⟨cMem,ac⟩ := List.mem_filter.mp hw
  obtain ⟨cNear,bc⟩ := List.mem_filter.mp cMem
  have hB := mem_shadows.mp bMem
  have hC := mem_shadows.mp cNear
  have eab := normalized_link (pad g) hu hB.1 hB.2
  have ebc := normalized_link (pad g) hB.1 hC.1 hC.2
  have eac := normalized_link (pad g) hu hC.1 ac
  have ab' := of_decide_eq_true ab
  have bc' := of_decide_eq_true bc
  exact no_triangle scope noLoop ab'.ne bc'.ne (ab'.trans bc').ne.symm eab ebc
    ((adjacent_symm (pad g) _ _).trans eac)

private theorem opposite_distinct {g : Graph} {a b c d : Nat}
    (used : (a,b,c,d) ∈ SquareParity.squares g) : a ≠ c ∧ b ≠ d := by
  obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨z,hz,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have xz : x < z := of_decide_eq_true (List.mem_filter.mp hz).2
  have last := (List.mem_filter.mp hq).2
  simp only [SquareParity.closes,Bool.and_eq_true_iff] at last
  exact ⟨xz.ne,(of_decide_eq_true last.1.1.1).ne⟩

theorem normalized_no_squares {g : Graph} (scope : Scoped g) (noLoop : Loopless g) :
    SquareParity.squares (PairQuotient.normalize (pad g)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,b,c,d⟩ used
  obtain ⟨ha,hb,hc,hd,ab,bc,cd,da⟩ := SquareParity.square_facts used
  obtain ⟨ac,bd⟩ := opposite_distinct used
  exact no_square scope noLoop ac bd (normalized_link (pad g) ha hb ab)
    (normalized_link (pad g) hb hc bc) (normalized_link (pad g) hc hd cd) (normalized_link (pad g) hd ha da)

theorem normalized_fixed {g : Graph} (scope : Scoped g) (noLoop : Loopless g) :
    let out := PairQuotient.normalize (pad g)
    OrientationFeedback.run out = some out :=
  OrientationFeedback.fixed_without_faces _ (normalize_twice (pad g))
    (normalized_no_loops scope noLoop) (normalized_no_triangles scope noLoop)
    (normalized_no_squares scope noLoop)

theorem raw_loopless {g : Graph} (scope : Scoped g) (noLoop : Loopless g) : Loopless (pad g) := by
  rintro ⟨a,b⟩ edge same
  change a = b at same
  subst b
  have inPad := (pad_scoped scope (a,a) edge).1
  have appears : adjacent (PairQuotient.normalize (pad g)) a a = true :=
    ((PairQuotient.normalize_adjacent (g := pad g) inPad inPad).trans
      (adjacent_iff.mpr (.inl edge)))
  exact Bool.false_ne_true ((normalized_no_loops scope noLoop).symm.trans
    (List.any_eq_true.mpr ⟨a,inPad,appears⟩))

theorem raw_no_triangle {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c : Nat}
    (ab : adjacent (pad g) a b = true) (bc : adjacent (pad g) b c = true)
    (ca : adjacent (pad g) c a = true) : False := by
  have distinct {x y : Nat} (link : adjacent (pad g) x y = true) : x ≠ y := by
    rintro rfl
    exact raw_loopless scope noLoop _ ((adjacent_iff.mp link).elim id id) rfl
  exact no_triangle scope noLoop (distinct ab) (distinct bc) (distinct ca) ab bc ca

theorem raw_no_square {g : Graph} (scope : Scoped g) (noLoop : Loopless g) {a b c d : Nat}
    (ac : a ≠ c) (bd : b ≠ d) (ab : adjacent (pad g) a b = true) (bc : adjacent (pad g) b c = true)
    (cd : adjacent (pad g) c d = true) (da : adjacent (pad g) d a = true) : False :=
  no_square scope noLoop ac bd ab bc cd da

end CanonicalResidual.ColourApexFold.LargeGirthPadding
