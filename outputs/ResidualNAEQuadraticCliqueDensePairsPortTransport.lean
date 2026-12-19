import ResidualNAEQuadraticCliqueDensePairsTriangles

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup)

set_option maxHeartbeats 3950000

def Confined (ports : List Nat) (ps : Table) : Prop :=
  ∀ p ∈ ps, p.1 ∈ ports ∧ p.2.1 ∈ ports

theorem lookup_off_ports {ports : List Nat} {ps : Table} (closed : Confined ports ps) {v : Nat}
    (off : v ∉ ports) : lookup ps v = (v,false) := by
  have none : ps.find? (fun p => p.1 == v) = none := by
    apply List.find?_eq_none.mpr
    intro p hp hit
    have eq : p.1 = v := beq_iff_eq.mp hit
    exact off (eq ▸ (closed p hp).1)
  simp [lookup,none]

private theorem lookup_preimage {ports : List Nat} {ps : Table} (closed : Confined ports ps)
    {u v : Nat} (off : v ∉ ports) (names : (lookup ps u).1 = v) : u = v := by
  cases h : ps.find? (fun p => p.1 == u) with
  | none => simpa [lookup,h] using names
  | some p =>
    have yes : p.2.1 ∈ ports := (closed p (List.mem_of_find?_eq_some h)).2
    have equal : p.2.1 = v := by simpa [lookup,h] using names
    exact False.elim (off (equal ▸ yes))

private theorem support_pair {x y u v : Nat} (hit : edgeSupport x y = [u,v]) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases same : x = y
  · simp [edgeSupport,same] at hit
  · by_cases less : x ≤ y
    · have h : [x,y] = [u,v] := by simpa [edgeSupport,same,ordered,List.insertionSort,less] using hit
      exact Or.inl (by simpa using h)
    · have h : [y,x] = [u,v] := by simpa [edgeSupport,same,ordered,List.insertionSort,less] using hit
      have hh : y = u ∧ x = v := by simpa using h
      exact Or.inr ⟨hh.2,hh.1⟩

theorem transport_preserves_exterior_row {ports : List Nat} {ps : Table} (closed : Confined ports ps)
    {e : Energy} (canon : Fixed.Canonical e.2) {r : Coupling} (seen : r ∈ e.2)
    (first : r.1.1 ∉ ports) (second : r.1.2 ∉ ports) :
    r ∈ (Budget.transport ps e).2 := by
  let k : Support := [r.1.1,r.1.2]
  let ts := e.2.map (Budget.moved ps)
  have sorted := (canon.2 r seen).1
  have moved : Budget.moved ps r = (k,r.2) := by
    simp [Budget.moved,lookup_off_ports closed first,lookup_off_ports closed second,k,edgeSupport,
      sorted.ne,ordered,List.insertionSort,sorted.le,intSpin]
  have keys {s : Coupling} (hs : s ∈ e.2) : (Budget.moved ps s).1 = k ↔ s.1 = r.1 := by
    constructor
    · intro names
      have es : edgeSupport (lookup ps s.1.1).1 (lookup ps s.1.2).1 = [r.1.1,r.1.2] := names
      rcases support_pair es with h | h
      · exact Prod.ext (lookup_preimage closed first h.1) (lookup_preimage closed second h.2)
      · have u := lookup_preimage closed second h.1
        have v := lookup_preimage closed first h.2
        have lt := (canon.2 s hs).1
        omega
    · intro eq
      have same := List.inj_on_of_nodup_map canon.1 hs seen eq
      rw [same,moved]
  let keep : Coupling → Bool := fun p => (Budget.moved ps p).1 == k
  have isSingle : e.2.filter keep = [r] := by
    have uniq : e.2.Nodup := List.Nodup.of_map Prod.fst canon.1
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (uniq.sublist List.filter_sublist) (by simp)).mpr
    intro p
    rw [List.mem_filter,List.mem_singleton]
    constructor
    · intro h
      exact List.inj_on_of_nodup_map canon.1 h.1 seen ((keys h.1).mp (beq_iff_eq.mp h.2))
    · rintro rfl
      exact ⟨seen,beq_iff_eq.mpr ((keys seen).mpr rfl)⟩
  have value : weightAt ts k = r.2 := by
    change (((e.2.map (Budget.moved ps)).filter (fun t => t.1 == k)).map Prod.snd).sum = _
    rw [List.filter_map]
    change ((((e.2.filter keep).map (Budget.moved ps)).map Prod.snd).sum) = _
    simp [isSingle,moved]
  have present : (k,r.2) ∈ aggregate ts := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨k,?_,by rw [value]⟩, bne_iff_ne.mpr (canon.2 r seen).2⟩
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨Budget.moved ps r,List.mem_map_of_mem seen,by rw [moved]⟩)
  change r ∈ Iteration.pairs (aggregate ts)
  exact List.mem_map.mpr ⟨(k,r.2),List.mem_filter.mpr ⟨present,rfl⟩,by cases r; rfl⟩

def ContainsExterior (source : List Coupling) (ports : List Nat) (xs : List Coupling) : Prop :=
  PortPartition.outside ports source ⊆ xs

theorem transport_contains_exterior {source : List Coupling} {ports : List Nat} {ps : Table} (closed : Confined ports ps)
    {xs : List Coupling} (canon : Fixed.Canonical xs) (covers : ContainsExterior source ports xs) (target : Int) :
    ContainsExterior source ports (Budget.transport ps (target,xs)).2 := by
  intro r hr
  have good := Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2
  have first : r.1.1 ∉ ports := by simpa using good.1
  have second : r.1.2 ∉ ports := by simpa using good.2
  exact transport_preserves_exterior_row closed canon (covers hr) first second

def Carries (e : Energy) (ports : List Nat) (xs : List Coupling) : Prop :=
  ContainsExterior (pad e).2 ports xs

theorem transport_carries {e : Energy} {ports : List Nat} {ps : Table} (closed : Confined ports ps)
    {xs : List Coupling} (canon : Fixed.Canonical xs) (covers : Carries e ports xs) (target : Int) :
    Carries e ports (Budget.transport ps (target,xs)).2 :=
  transport_contains_exterior closed canon covers target

#print axioms transport_contains_exterior
#print axioms transport_preserves_exterior_row
#print axioms transport_carries

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
