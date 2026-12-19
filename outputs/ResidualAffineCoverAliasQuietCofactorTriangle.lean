import ResidualAffineCoverAliasQuietCofactor
import ResidualLinearTwoPinCofactor
import ResidualScopeGuardStarTriangleFreeNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DistinctSupports (support support_mem)
open LinearTwoPinMinimum (restrict_view without_support cofactor_linear support_length_of_residual)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle cofactor_layout)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (P_eq_NP_if_triangle_free_decided)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (gadget_exists)

set_option maxRecDepth 8500
set_option maxHeartbeats 1450000

private theorem no_empty_on_unit {g : CNF Nat} (layout : Layout g) {x : Nat} {b : Bool}
    (unit : [(x,b)] ∈ base g) : ([] : Clause Nat) ∉ g.restrict x b := by
  intro bad
  obtain ⟨r,hr,_,removed⟩ := CNF.mem_restrict.mp bad
  have only (l : Literal Nat) (present : l ∈ r) : l = (x,!b) := by
    by_contra diff
    have survives : l ∈ r.filter (fun t => decide (t ≠ (x,!b))) :=
      List.mem_filter.mpr ⟨present,decide_eq_true diff⟩
    rw [removed] at survives
    exact List.not_mem_nil survives
  have oneName : support r ⊆ {x} := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    rw [only l hl]
    simp
  have upper : r.length ≤ 1 := by
    rw [layout.arity r hr]
    simpa using Finset.card_le_card oneName
  have brief : r ∈ base g := List.mem_filter.mpr ⟨hr,decide_eq_true (by omega : r.length ≤ 2)⟩
  have ne := Finset.card_pos.mpr (layout.nonempty r brief)
  have one : r.length = 1 := by
    rw [← layout.arity r hr] at ne
    omega
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
  have same := layout.uniqueUnit l (x,b) brief unit
  have neg := only l List.mem_cons_self
  have values : (!b) = b := congrArg Prod.snd (neg.symm.trans same)
  cases b <;> contradiction

private theorem unit_parent {f : CNF Nat} (shape : HornPair.LinearThree f)
    {u v x : Nat} {a b c : Bool}
    (unit : [(x,c)] ∈ (f.restrict u a).restrict v b) :
    ∃ r ∈ f, (([(u,a),(v,b),(x,c)] : Clause Nat).map Prod.fst).toFinset = support r := by
  obtain ⟨r,hr,clipped⟩ := restrict_view (ps := [(u,a),(v,b)]) unit
  rw [HornPair.pins_pair] at clipped
  have rest : support r \ ({u,v} : Finset Nat) = {x} := by
    rw [← without_support,← clipped]
    simp [support]
  have count := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  rw [rest,Finset.card_singleton,(shape.1 r hr).2] at count
  have both : support r ∩ ({u,v} : Finset Nat) = {u,v} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by have upper := DistinctSupports.card_pair u v; omega)
  refine ⟨r,hr,?_⟩
  calc
    _ = ({u,v} : Finset Nat) ∪ {x} := by ext w; simp
    _ = (support r ∩ ({u,v} : Finset Nat)) ∪ (support r \ ({u,v} : Finset Nat)) := by rw [both,rest]
    _ = support r := by rw [Finset.union_comm,Finset.sdiff_union_inter]

private theorem other_parent {f : CNF Nat} (shape : HornPair.LinearThree f) {anchor : Clause Nat}
    (atSource : anchor ∈ f) {pins r : Clause Nat} (pinSet : (pins.map Prod.fst).toFinset = support anchor)
    (nonempty : ([] : Clause Nat) ∉ f.restrictList pins) (used : r ∈ f.restrictList pins) :
    ∃ src ∈ f, src ≠ anchor ∧ support r = support src \ support anchor ∧ 2 ≤ r.length := by
  obtain ⟨src,hs,cut⟩ := restrict_view used
  have supportEq : support r = support src \ support anchor := by rw [cut,without_support,pinSet]
  have different : src ≠ anchor := by
    intro same
    subst src
    have card := support_length_of_residual shape used
    rw [supportEq,Finset.sdiff_self,Finset.card_empty] at card
    exact nonempty ((List.length_eq_zero_iff.mp card.symm) ▸ used)
  have overlap := shape.2 src hs anchor atSource different
  have count := Finset.card_sdiff_add_card_inter (support src) (support anchor)
  rw [← supportEq,support_length_of_residual shape used,(shape.1 src hs).2] at count
  exact ⟨src,hs,different,supportEq,by omega⟩

theorem layout_on_clause {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {anchor pins : Clause Nat} (atSource : anchor ∈ f) (pinSet : (pins.map Prod.fst).toFinset = support anchor)
    (nonempty : ([] : Clause Nat) ∉ f.restrictList pins) : Layout (f.restrictList pins) := by
  let g := f.restrictList pins
  have arity (r : Clause Nat) (hr : r ∈ g) : r.length = (support r).card :=
    (support_length_of_residual shape hr).symm
  have narrow (r : Clause Nat) (hr : r ∈ base g) : r.length = 2 := by
    obtain ⟨_,_,_,_,lower⟩ := other_parent shape atSource pinSet nonempty (base_subset _ hr)
    have upper := base_binary g r hr
    omega
  have overlap (r : Clause Nat) (hr : r ∈ g) (s : Clause Nat) (hs : s ∈ g) (apart : r ≠ s) :
      (support r ∩ support s).card ≤ 1 :=
    cofactor_linear shape pins r (List.mem_toFinset.mpr hr) s (List.mem_toFinset.mpr hs) apart
  have parent (r : Clause Nat) (hr : r ∈ base g) :
      ∃ p ∈ f, p ≠ anchor ∧ support r = support p \ support anchor ∧
        ∃ x ∈ support anchor,x ∈ support p := by
    obtain ⟨p,hp,different,sub,_⟩ := other_parent shape atSource pinSet nonempty (base_subset _ hr)
    have count := Finset.card_sdiff_add_card_inter (support p) (support anchor)
    rw [← sub,support_length_of_residual shape (base_subset _ hr),narrow r hr,(shape.1 p hp).2] at count
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (support p ∩ support anchor).card by omega)
    exact ⟨p,hp,different,sub,x,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1⟩
  have far (r : Clause Nat) (hr : r ∈ base g) (s : Clause Nat) (hs : s ∈ base g) (apart : r ≠ s) :
      ¬ Touch r s := by
    intro ⟨z,rz,sz⟩
    obtain ⟨p,hp,ha,viewR,x,xa,xp⟩ := parent r hr
    obtain ⟨q,hq,hb,viewS,y,ya,yq⟩ := parent s hs
    have pq : p ≠ q := by
      intro eq
      have sr : support r = support s := by rw [viewR,viewS,eq]
      have tooMany := overlap r (base_subset _ hr) s (base_subset _ hs) apart
      rw [← sr,Finset.inter_self,← arity r (base_subset _ hr),narrow r hr] at tooMany
      omega
    rw [viewR] at rz
    rw [viewS] at sz
    obtain ⟨zp,za⟩ := Finset.mem_sdiff.mp rz
    have zq := (Finset.mem_sdiff.mp sz).1
    have xz : x ≠ z := fun eq => za (eq ▸ xa)
    have yz : y ≠ z := fun eq => za (eq ▸ ya)
    by_cases eq : x = y
    · subst y
      have crowded := Finset.one_lt_card.mpr
        ⟨x,Finset.mem_inter.mpr ⟨xp,yq⟩,z,Finset.mem_inter.mpr ⟨zp,zq⟩,xz⟩
      exact (not_lt_of_ge (shape.2 p hp q hq pq)) crowded
    · rcases triangle anchor atSource p hp q hq ha.symm pq hb x (Finset.mem_inter.mpr ⟨xa,xp⟩)
        z (Finset.mem_inter.mpr ⟨zp,zq⟩) y (Finset.mem_inter.mpr ⟨yq,ya⟩) with bad | bad | bad
      · exact xz bad
      · exact yz bad.symm
      · exact eq bad.symm
  refine ⟨arity,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    apply Finset.card_pos.mp
    rw [← arity r (base_subset _ hr),narrow r hr]
    decide
  · exact fun r hr s hs => overlap r (base_subset _ hr) s (base_subset _ hs)
  · intro r hr s hs t ht rs rt touchS touchT
    exact (far r hr s hs rs touchS).elim
  · intro r hr s hs rs unit
    have len := narrow r hr
    omega
  · intro l k hl hk
    have len := narrow [l] hl
    simp at len
  · intro q hq wide r hr s hs near x hx y hy
    have same : r = s := by
      by_contra diff
      exact far r hr s hs diff (near.resolve_left diff)
    subst s
    have apart : r ≠ q := by
      intro eq
      subst q
      have len := narrow r hr
      omega
    exact Finset.card_le_one.mp (overlap r (base_subset _ hr) q hq apart) x hx y hy

theorem no_units_on_clause {f : CNF Nat} (shape : HornPair.LinearThree f) {anchor pins : Clause Nat}
    (atSource : anchor ∈ f) (pinSet : (pins.map Prod.fst).toFinset = support anchor)
    (nonempty : ([] : Clause Nat) ∉ f.restrictList pins) (x : Nat) :
    ¬ IsUnit (f.restrictList pins) x := by
  rintro ⟨b,unit⟩
  obtain ⟨_,_,_,_,size⟩ := other_parent shape atSource pinSet nonempty (base_subset _ unit)
  simp at size

theorem triangle_free_after_one {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {u v : Nat} (apart : u ≠ v) (a b : Bool) :
    let g := (f.restrict u a).restrict v b
    Fixed (quotient g) ∧ TwoSAT.solve (SourceTorso.binaryRows (quotient g)) = true := by
  classical
  let g := (f.restrict u a).restrict v b
  change Fixed (quotient g) ∧ TwoSAT.solve (SourceTorso.binaryRows (quotient g)) = true
  have layout := cofactor_layout shape triangle u v apart a b
  by_cases has : ∃ x,IsUnit g x
  · obtain ⟨x,c,unit⟩ := has
    obtain ⟨anchor,hr,pinSet⟩ := unit_parent shape (base_subset g unit)
    let pins : Clause Nat := [(u,a),(v,b),(x,c)]
    have absent : ([] : Clause Nat) ∉ f.restrictList pins := no_empty_on_unit layout unit
    have next := layout_on_clause shape triangle hr pinSet absent
    have none := no_units_on_clause shape hr pinSet absent
    have live := (quiet_without_units next none).2
    have fixed := fixed_without_units next none
    rw [quotient_of_unit layout unit]
    exact ⟨fixed,live⟩
  · have none : ∀ x,¬ IsUnit g x := fun x unit => has ⟨x,unit⟩
    have stable := fixed_without_units layout none
    change quotient g = g at stable
    rw [stable]
    exact ⟨stable,(quiet_without_units layout none).2⟩

theorem triangle_free_trial {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {u v : Nat} (apart : u ≠ v) (a b : Bool) : trial (f,[(u,a),(v,b)]) = false := by
  let g := (f.restrict u a).restrict v b
  have ⟨stable,live⟩ := triangle_free_after_one shape triangle apart a b
  have one : LinearFuel.close g = quotient g := by
    rw [LinearFuel.close,(rounds g _).2,LinearFuel.quota,Function.iterate_succ_apply,iterate_of_fixed stable]
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close g))) = false
  rw [one]
  exact congrArg Bool.not live

def Silent (f : CNF Nat) : Prop :=
  ∀ u v : Nat,u ≠ v → ∀ a b : Bool, trial (f,[(u,a),(v,b)]) = false

theorem silent_of_triangle_free {f : CNF Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) : Silent f := fun _ _ apart a b => triangle_free_trial shape triangle apart a b

def silentSAT : Set (CNF Nat) := {f | Silent f ∧ f.Satisfiable}

theorem silent_npHard : NPHard encCNF silentSAT := by
  obtain ⟨g⟩ := gadget_exists
  refine EUThreeSAT_npHard.trans ⟨TriangleFree.Encoding.reduce g,TriangleFree.Encoding.reduce_poly g,fun f => ?_⟩
  have inputShape := (TriangleFree.Encoding.reduce_shape g f).1
  exact ((and_iff_right (silent_of_triangle_free inputShape.1 inputShape.2)).trans
    (TriangleFree.Encoding.reduce_exact g f)).symm

theorem P_eq_NP_if_silent_decided (decideSAT : CNF Nat → Bool)
    (native : ComputableInPolyTime decideSAT encCNF encBool)
    (exactOnSilent : ∀ f,Silent f → (decideSAT f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_if_triangle_free_decided decideSAT native
    (fun f shape _ => exactOnSilent f (silent_of_triangle_free shape.1 shape.2)) enc

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor
