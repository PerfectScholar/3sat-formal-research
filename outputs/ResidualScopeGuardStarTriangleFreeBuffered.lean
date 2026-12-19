import ResidualScopeGuardStarTriangleFreePadding

/-! Attach a satisfied ternary row with two private positive leaves to every
name of a forced-port template. The center then has a label-independent
incidence witness, while its Boolean relation stays the same. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding

open Cslib.Logic.PL
open DistinctSupports (support support_triple support_mem)

set_option maxHeartbeats 1250000

def centers (g : Gadget) : List Nat := (g.formula.distinctVars ++ [g.port.1]).dedup

def leaf (g : Gadget) (v i : Nat) : Nat := g.bound + 2*v + i

def marker (g : Gadget) (v : Nat) : Clause Nat :=
  [(v,true),(leaf g v 0,true),(leaf g v 1,true)]

def markers (g : Gadget) : CNF Nat := (centers g).map (marker g)

theorem active_center (g : Gadget) {v : Nat} (h : v ∈ g.formula.vars) : v ∈ centers g :=
  List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr h))

theorem port_center (g : Gadget) : g.port.1 ∈ centers g := by simp [centers]

theorem marker_mem {g : Gadget} {v : Nat} (h : v ∈ centers g) : marker g v ∈ markers g :=
  List.mem_map_of_mem h

theorem center_range {g : Gadget} {v : Nat} (hv : v ∈ centers g) : v < g.bound := by
  rcases List.mem_append.mp (List.mem_dedup.mp hv) with old | added
  · exact g.range v (CNF.mem_distinctVars.mp old)
  · obtain rfl := List.mem_singleton.mp added
    exact g.portBound

private theorem marker_support (g : Gadget) (v : Nat) :
    support (marker g v) = {v,leaf g v 0,leaf g v 1} := support_triple ..

private theorem marker_arity {g : Gadget} {v : Nat} (used : v ∈ centers g) :
    (marker g v).length = 3 ∧ (support (marker g v)).card = 3 := by
  refine ⟨rfl,?_⟩
  rw [marker_support]
  apply Finset.card_triple_eq_three_iff.mpr
  have cap := center_range used
  unfold leaf
  omega

private theorem marker_disjoint {g : Gadget} {v w x : Nat}
    (hv : v ∈ centers g) (hw : w ∈ centers g)
    (vx : x ∈ support (marker g v)) (wx : x ∈ support (marker g w)) : v = w := by
  have a := center_range hv
  have b := center_range hw
  simp only [marker_support,Finset.mem_insert,Finset.mem_singleton] at vx wx
  unfold leaf at vx wx
  rcases vx with h | h | h <;> rcases wx with h' | h' | h' <;> omega

private theorem old_support {g : Gadget} {r : Clause Nat} (hr : r ∈ g.formula) {v : Nat} (hv : v ∈ support r) :
    v < g.bound := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
  exact g.range l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)

private theorem old_inter_marker {g : Gadget} {r : Clause Nat} {v x : Nat}
    (hr : r ∈ g.formula) (hx : x ∈ support r) (hm : x ∈ support (marker g v)) : x = v := by
  have old := old_support hr hx
  simp only [marker_support,Finset.mem_insert,Finset.mem_singleton] at hm
  unfold leaf at hm
  omega

private theorem combined_shape (g : Gadget) : Shape (g.formula ++ markers g) := by
  have cross {r s : Clause Nat} (a : r ∈ g.formula) (b : s ∈ markers g) :
      ∃ v, ∀ x ∈ support r ∩ support s, x = v := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp b
    exact ⟨v,fun _ hx => old_inter_marker a (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2⟩
  have noCross {r s : Clause Nat} (a : r ∈ markers g) (b : s ∈ markers g) (diff : r ≠ s)
      {x : Nat} (hx : x ∈ support r ∩ support s) : False := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp b
    exact diff (congrArg (marker g) (marker_disjoint hv hw (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2))
  constructor
  · constructor
    · intro r hr
      rcases List.mem_append.mp hr with old | added
      · exact g.shape.1.1 _ old
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp added
        exact marker_arity hv
    · intro r hr s hs diff
      rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
      · exact g.shape.1.2 r hr s hs diff
      · obtain ⟨v,only⟩ := cross hr hs
        exact singleton_cap v only
      · obtain ⟨v,only⟩ := cross hs hr
        rw [Finset.inter_comm]
        exact singleton_cap v only
      · exact singleton_cap 0 fun _ h => (noCross hr hs diff h).elim
  · intro r hr s hs t ht rs st tr x hx y hy z hz
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs <;>
      rcases List.mem_append.mp ht with ht | ht
    · exact g.shape.2 r hr s hs t ht rs st tr x hx y hy z hz
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
      exact .inr (.inl ((old_inter_marker hs (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2).trans
        (old_inter_marker hr (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1).symm))
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
      exact .inl ((old_inter_marker hr (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).trans
        (old_inter_marker ht (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hy).1).symm)
    · exact (noCross hs ht st hy).elim
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      exact .inr (.inr ((old_inter_marker ht (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2).trans
        (old_inter_marker hs (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1).symm))
    · exact (noCross ht hr tr hz).elim
    · exact (noCross hr hs rs hx).elim
    · exact (noCross hr hs rs hx).elim

def buffered (g : Gadget) : Gadget where
  formula := g.formula ++ markers g
  port := g.port
  bound := 3*g.bound
  shape := combined_shape g
  live := by
    obtain ⟨a,yes⟩ := g.live
    let b (v : Nat) := if v < g.bound then a v else true
    have old : g.formula.eval b = true :=
      (CNF.eval_congr (fun v hv => ite_eq_left (g.range v hv))).trans yes
    refine ⟨b,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨old,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(leaf g v 0,true),by simp [marker],by
      simp [b,leaf]⟩
  forced a h := by
    rw [CNF.eval_append,Bool.and_eq_true] at h
    exact g.forced a h.1
  range := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
    rcases List.mem_append.mp hr with old | added
    · have t := g.range v (CNF.mem_vars.mpr ⟨r,old,b,hl⟩)
      omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp added
      have capped := center_range hw
      have seen : v ∈ support (marker g w) := support_mem.mpr ⟨(v,b),hl,rfl⟩
      simp only [marker_support,Finset.mem_insert,Finset.mem_singleton] at seen
      unfold leaf at seen
      omega
  portBound := by have t := g.portBound; omega

theorem leaf_range {g : Gadget} {v : Nat} (hv : v ∈ centers g) {i : Nat} (hi : i < 2) :
    leaf g v i < (buffered g).bound := by
  have capped := center_range hv
  change g.bound+2*v+i < 3*g.bound
  omega

#print axioms buffered

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
