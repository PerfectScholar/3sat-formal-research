import ResidualScopeGuardStarQuietFrame

/-! Linear exact-three inputs with no Berge triangle have quiet two-pin cofactors. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

open Cslib.Logic.PL
open Cslib.Complexity
open DistinctSupports (support support_mem)
open QuietFrame (Touch Layout)

def NoTriangle (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ s ∈ f, ∀ t ∈ f, r ≠ s → s ≠ t → t ≠ r →
    ∀ x ∈ support r ∩ support s, ∀ y ∈ support s ∩ support t, ∀ z ∈ support t ∩ support r,
    x = y ∨ y = z ∨ z = x

private def trim (pins : Finset Nat) (c : Clause Nat) : Clause Nat :=
  c.filter (fun l => decide (l.1 ∉ pins))

private structure Origin (f : CNF Nat) (pins : Finset Nat) (r : Clause Nat) where
  parent : Clause Nat
  listed : parent ∈ f
  clipped : r = trim pins parent

private theorem origin {f : CNF Nat} {u v : Nat} {a b : Bool} {r : Clause Nat}
    (hr : r ∈ (f.restrict u a).restrict v b) : Nonempty (Origin f {u,v} r) := by
  obtain ⟨q,hq,eq⟩ := HornPair.restrictList_view (pins := [(u,a),(v,b)]) hr
  rw [HornPair.pins_pair] at eq
  exact ⟨⟨q,hq,eq⟩⟩

private theorem Origin.view {f : CNF Nat} {pins : Finset Nat} {r : Clause Nat} (p : Origin f pins r) :
    support r = support p.parent \ pins := by
  calc
    support r = support (trim pins p.parent) := congrArg support p.clipped
    _ = support p.parent \ pins := ?_
  ext v
  simp only [Finset.mem_sdiff,trim,support_mem,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨l,⟨hl,free⟩,rfl⟩
    exact ⟨⟨l,hl,rfl⟩,free⟩
  · rintro ⟨⟨l,hl,rfl⟩,free⟩
    exact ⟨l,⟨hl,free⟩,rfl⟩

private theorem Origin.live {f : CNF Nat} {pins : Finset Nat} {r : Clause Nat} (p : Origin f pins r)
    {v : Nat} (hv : v ∈ support r) : v ∈ support p.parent ∧ v ∉ pins := by
  rw [p.view] at hv
  exact Finset.mem_sdiff.mp hv

private theorem Origin.ne_parents {f : CNF Nat} {pins : Finset Nat} {r s : Clause Nat}
    (p : Origin f pins r) (q : Origin f pins s) (different : r ≠ s) : p.parent ≠ q.parent :=
  fun same => different (p.clipped.trans (congrArg (trim pins) same) |>.trans q.clipped.symm)

private theorem Origin.arity {f : CNF Nat} {pins : Finset Nat} {r : Clause Nat}
    (p : Origin f pins r) (shape : HornPair.LinearThree f) : r.length = (support r).card := by
  have before : (p.parent.map Prod.fst).Nodup := by
    have size : (support p.parent).card = (p.parent.map Prod.fst).length := by
      rw [List.length_map,(shape.1 _ p.listed).1]
      exact (shape.1 _ p.listed).2
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp size
  have sub : r.Sublist p.parent :=
    Eq.mpr (congrArg (fun q => q.Sublist p.parent) p.clipped) List.filter_sublist
  have after := before.sublist (sub.map Prod.fst)
  change Multiset.Nodup (↑(r.map Prod.fst) : Multiset Nat) at after
  have size := Multiset.toFinset_card_eq_card_iff_nodup.mpr after
  change (support r).card = (r.map Prod.fst).length at size
  simpa only [List.length_map] using size.symm

private theorem Origin.count {f : CNF Nat} {pins : Finset Nat} {r : Clause Nat}
    (p : Origin f pins r) (shape : HornPair.LinearThree f) :
    r.length + (support p.parent ∩ pins).card = 3 := by
  rw [p.arity shape,p.view,Finset.card_sdiff_add_card_inter,(shape.1 _ p.listed).2]

private theorem intersection_eq {A B : Finset Nat} (thin : (A ∩ B).card ≤ 1)
    {x y : Nat} (xA : x ∈ A) (xB : x ∈ B) (yA : y ∈ A) (yB : y ∈ B) : x = y := by
  by_contra different
  have := Finset.one_lt_card.mpr
    ⟨x,Finset.mem_inter.mpr ⟨xA,xB⟩,y,Finset.mem_inter.mpr ⟨yA,yB⟩,different⟩
  omega

private theorem Origin.common {f : CNF Nat} {pins : Finset Nat} {r s : Clause Nat}
    (p : Origin f pins r) (q : Origin f pins s) (shape : HornPair.LinearThree f) (different : r ≠ s)
    {x y : Nat} (xr : x ∈ support p.parent) (xs : x ∈ support q.parent)
    (yr : y ∈ support p.parent) (ys : y ∈ support q.parent) : x = y :=
  intersection_eq (shape.2 _ p.listed _ q.listed (p.ne_parents q different)) xr xs yr ys

private theorem has_pin {f : CNF Nat} {r : Clause Nat} {u v : Nat}
    (p : Origin f {u,v} r) (shape : HornPair.LinearThree f) (short : r.length ≤ 2) :
    ∃ w ∈ ({u,v} : Finset Nat), w ∈ support p.parent := by
  have count := p.count shape
  have pos : 0 < (support p.parent ∩ {u,v}).card := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  exact ⟨w,(Finset.mem_inter.mp hw).2,(Finset.mem_inter.mp hw).1⟩

private theorem unit_has_pins {f : CNF Nat} {r : Clause Nat} {u v : Nat}
    (p : Origin f {u,v} r) (shape : HornPair.LinearThree f) (unit : r.length = 1) :
    ({u,v} : Finset Nat) ⊆ support p.parent := by
  have count := p.count shape
  have eq : support p.parent ∩ {u,v} = ({u,v} : Finset Nat) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by have := DistinctSupports.card_pair u v; omega)
  intro w hw
  exact Finset.mem_of_mem_inter_left (eq.symm ▸ hw)

private theorem binary_one_pin {f : CNF Nat} {u v : Nat} {r : Clause Nat}
    (p : Origin f {u,v} r) (shape : HornPair.LinearThree f) (bin : r.length = 2) :
    ∃ w ∈ ({u,v} : Finset Nat), w ∈ support p.parent ∧
      ∀ t ∈ ({u,v} : Finset Nat), t ∈ support p.parent → t = w := by
  obtain ⟨w,hw,held⟩ := has_pin p shape bin.le
  have count := p.count shape
  exact ⟨w,hw,held,fun t ht there => intersection_eq (by omega) there ht held hw⟩

private theorem isolated {f : CNF Nat} {u v : Nat} {r s : Clause Nat}
    (p : Origin f {u,v} r) (q : Origin f {u,v} s)
    (shape : HornPair.LinearThree f) (apart : r ≠ s) (unit : r.length = 1) (short : s.length ≤ 2) :
    ¬ Touch r s := by
  intro ⟨x,xr,xs⟩
  obtain ⟨w,hw,ws⟩ := has_pin q shape short
  have eq := p.common q shape apart (p.live xr).1 (q.live xs).1 (unit_has_pins p shape unit hw) ws
  exact (p.live xr).2 (eq ▸ hw)

private theorem three_short_neighbors_impossible {f : CNF Nat} {u v : Nat} {r s t : Clause Nat}
    (p : Origin f {u,v} r) (q : Origin f {u,v} s) (k : Origin f {u,v} t)
    (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    (rBin : r.length = 2) (sBin : s.length = 2) (tBin : t.length = 2)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) (touchS : Touch r s) (touchT : Touch r t) : False := by
  obtain ⟨x,xr,xs⟩ := touchS
  obtain ⟨z,zr,zt⟩ := touchT
  obtain ⟨a,ha,atA,_⟩ := binary_one_pin p shape rBin
  obtain ⟨b,hb,atB,_⟩ := binary_one_pin q shape sBin
  obtain ⟨c,hc,atC,_⟩ := binary_one_pin k shape tBin
  have ab : a ≠ b := by
    intro same
    have eq := p.common q shape rs (p.live xr).1 (q.live xs).1 atA (same.symm ▸ atB)
    exact (p.live xr).2 (eq ▸ ha)
  have ac : a ≠ c := by
    intro same
    have eq := p.common k shape tr.symm (p.live zr).1 (k.live zt).1 atA (same.symm ▸ atC)
    exact (p.live zr).2 (eq ▸ ha)
  have bc : b = c := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    rcases ha with first | second
    · exact (hb.resolve_left (fun h => ab (first.trans h.symm))).trans
        (hc.resolve_left (fun h => ac (first.trans h.symm))).symm
    · exact (hb.resolve_right (fun h => ab (second.trans h.symm))).trans
        (hc.resolve_right (fun h => ac (second.trans h.symm))).symm
  have atC' : b ∈ support k.parent := bc.symm ▸ atC
  have close := triangle _ p.listed _ q.listed _ k.listed
    (p.ne_parents q rs) (q.ne_parents k st) (k.ne_parents p tr)
    x (Finset.mem_inter.mpr ⟨(p.live xr).1,(q.live xs).1⟩)
    b (Finset.mem_inter.mpr ⟨atB,atC'⟩)
    z (Finset.mem_inter.mpr ⟨(k.live zt).1,(p.live zr).1⟩)
  rcases close with xb | bz | zx
  · exact (p.live xr).2 (xb ▸ hb)
  · exact (p.live zr).2 (bz ▸ hb)
  · have eq := q.common k shape st (q.live xs).1 ((k.live zt).1 |> fun h => zx ▸ h) atB atC'
    exact (p.live xr).2 (eq ▸ hb)

private theorem near_separated {f : CNF Nat} {u v : Nat} {r s w : Clause Nat}
    (p : Origin f {u,v} r) (q : Origin f {u,v} s) (d : Origin f {u,v} w)
    (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    (rShort : r.length ≤ 2) (sShort : s.length ≤ 2) (wide : 2 < w.length)
    (near : r = s ∨ Touch r s) {x y : Nat}
    (xr : x ∈ support r) (xw : x ∈ support w) (ys : y ∈ support s) (yw : y ∈ support w) : x = y := by
  have rw_ : r ≠ w := fun eq => (Nat.not_le_of_gt wide) (eq ▸ rShort)
  have sw : s ≠ w := fun eq => (Nat.not_le_of_gt wide) (eq ▸ sShort)
  by_cases same : r = s
  · exact p.common d shape rw_ (p.live xr).1 (d.live xw).1
      (p.live (same.symm ▸ ys)).1 (d.live yw).1
  · obtain ⟨z,zr,zs⟩ := near.resolve_left same
    have close := triangle _ p.listed _ q.listed _ d.listed
      (p.ne_parents q same) (q.ne_parents d sw) (d.ne_parents p rw_.symm)
      z (Finset.mem_inter.mpr ⟨(p.live zr).1,(q.live zs).1⟩)
      y (Finset.mem_inter.mpr ⟨(q.live ys).1,(d.live yw).1⟩)
      x (Finset.mem_inter.mpr ⟨(d.live xw).1,(p.live xr).1⟩)
    rcases close with zy | yx | xz
    · exact p.common d shape rw_ (p.live xr).1 (d.live xw).1
        (p.live (zy ▸ zr)).1 (d.live yw).1
    · exact yx.symm
    · exact q.common d shape sw (q.live (xz.symm ▸ zs)).1 (d.live xw).1
        (q.live ys).1 (d.live yw).1

theorem cofactor_layout {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    (u v : Nat) (different : u ≠ v) (a b : Bool) :
    Layout ((f.restrict u a).restrict v b) := by
  let g := (f.restrict u a).restrict v b
  classical
  let read (r : Clause Nat) (hr : r ∈ g) := Classical.choice (origin hr)
  let readShort (r : Clause Nat) (hr : r ∈ base g) := read r (base_subset g hr)
  have positive (r : Clause Nat) (hr : r ∈ g) : 0 < r.length := by
    have count := (read r hr).count shape
    have bound := (Finset.card_le_card (Finset.inter_subset_right :
      support (read r hr).parent ∩ {u,v} ⊆ {u,v})).trans (DistinctSupports.card_pair u v)
    omega
  refine ⟨fun r hr => (read r hr).arity shape,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    apply Finset.card_pos.mp
    rw [← (readShort r hr).arity shape]
    exact positive _ (base_subset _ hr)
  · intro r hr s hs apart
    let p := readShort r hr
    let q := readShort s hs
    apply le_trans (Finset.card_le_card ?_)
      (shape.2 _ p.listed _ q.listed (p.ne_parents q apart))
    intro x hx
    obtain ⟨xr,xs⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(p.live xr).1,(q.live xs).1⟩
  · intro r hr s hs t ht rs rt touchS touchT
    by_contra st
    let p := readShort r hr
    let q := readShort s hs
    let k := readShort t ht
    have bin (r s : Clause Nat) (hr : r ∈ base g) (hs : s ∈ base g) (apart : r ≠ s)
        (touch : Touch r s) : r.length = 2 := by
      have upper := base_binary g r hr
      have lower := positive _ (base_subset _ hr)
      have notOne : r.length ≠ 1 := fun one => isolated (readShort r hr) (readShort s hs)
        shape apart one (base_binary g s hs) touch
      omega
    exact three_short_neighbors_impossible p q k shape triangle
      (bin _ _ hr hs rs touchS) (bin _ _ hs hr rs.symm touchS.symm) (bin _ _ ht hr rt.symm touchT.symm)
      rs st rt.symm touchS touchT
  · intro r hr s hs apart one
    exact isolated (readShort r hr) (readShort s hs) shape apart one (base_binary g s hs)
  · intro l k hl hk
    by_contra apart
    have ne : ([l] : Clause Nat) ≠ [k] := by simpa using apart
    let p := readShort _ hl
    let q := readShort _ hk
    have pp := unit_has_pins p shape (by rfl)
    have qq := unit_has_pins q shape (by rfl)
    exact different (p.common q shape ne (pp (by simp)) (qq (by simp)) (pp (by simp)) (qq (by simp)))
  · intro w hw wide r hr s hs near x hx y hy
    obtain ⟨xr,xw⟩ := Finset.mem_inter.mp hx
    obtain ⟨ys,yw⟩ := Finset.mem_inter.mp hy
    exact near_separated (readShort r hr) (readShort s hs) (read w hw) shape triangle
      (base_binary g _ hr) (base_binary g _ hs) wide near xr xw ys yw

private theorem no_pins_layout {f : CNF Nat} (shape : HornPair.LinearThree f) : Layout f := by
  have empty : base f = [] :=
    List.filter_eq_nil_iff.mpr fun r hr => by simp [LocalBinary.isBinary,(shape.1 r hr).1]
  refine ⟨fun r hr => (shape.1 r hr).1.trans (shape.1 r hr).2.symm,?_,?_,?_,?_,?_,?_⟩ <;> simp [empty]

theorem cofactor_refute_false {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {u v : Nat} (different : u ≠ v) (a b : Bool) :
    refute ((f.restrict u a).restrict v b) = false :=
  QuietFrame.refute_false (cofactor_layout shape triangle u v different a b)

theorem cofactor_repeated_live {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {u v : Nat} (different : u ≠ v) (a b : Bool) (n : Nat) :
    TwoSAT.solve (compress ((fun (g : CNF Nat) => g ++ compress g)^[n]
      ((f.restrict u a).restrict v b))) = true :=
  QuietFrame.repeated_pass_live (cofactor_layout shape triangle u v different a b) n

theorem edges_empty {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f) : edges f = [] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨u,v,b⟩ hr
  have lt := ((HornPair.pair_iff ..).mp hr).2.2
  simp [detects,HornPair.badPhase,cofactor_refute_false shape triangle lt.ne]

theorem solve_declines {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    (nonempty : f ≠ []) : solve f = none := by
  have same : contract f = f := HornPair.runWith_fixed_of_empty (edges_empty shape triangle)
  have live := QuietFrame.refute_false (no_pins_layout shape)
  simp [solve,live,same,LinearBarrier.solve_declines shape nonempty]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
