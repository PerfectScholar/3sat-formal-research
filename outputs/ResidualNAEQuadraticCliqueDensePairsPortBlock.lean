import ResidualNAEQuadraticCliqueDensePairsPortTransport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover
open ComponentMinimum (groups piece minimize sumAnswers)

set_option maxHeartbeats 5300000

structure PortObstruction (es : List Coupling) : Prop where
  canonical : Fixed.Canonical es
  complete : ∀ {u v : Nat}, u ∈ liveNames es → v ∈ liveNames es → u ≠ v →
    ∃ w, (edge u v,w) ∈ es
  unswitchable : ∀ ports : List Nat, ports.length ≤ 5 → ∀ negative,
    Gauge.switchable negative (PortPartition.outside ports es) = false

theorem pad_port_obstruction (e : Energy) : PortObstruction (pad e).2 := by
  refine ⟨Fixed.normalize_canonical _, ?_, outside_unswitchable e⟩
  intro u v hu hv off
  exact ⟨_,pad_complete off (pad_live.mp hu) (pad_live.mp hv)⟩

abbrev OutsideVertex (es : List Coupling) (ports : List Nat) (v : Nat) : Prop :=
  v ∈ liveNames es ∧ v ∉ ports

abbrev Exterior (e : Energy) (ports : List Nat) (v : Nat) : Prop :=
  OutsideVertex (pad e).2 ports v

private theorem outside_data {es : List Coupling} {ports : List Nat} {r : Coupling}
    (seen : r ∈ PortPartition.outside ports es) :
    OutsideVertex es ports r.1.1 ∧ OutsideVertex es ports r.1.2 := by
  obtain ⟨hr,test⟩ := List.mem_filter.mp seen
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨⟨Iteration.live_hit.mpr ⟨r,hr,Or.inl rfl⟩,by simpa using l⟩,
    ⟨Iteration.live_hit.mpr ⟨r,hr,Or.inr rfl⟩,by simpa using h⟩⟩

private theorem exterior_link {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} {u v : Nat} (hu : OutsideVertex es ports u)
    (hv : OutsideVertex es ports v) (diff : u ≠ v) :
    ∃ w, (edge u v,w) ∈ PortPartition.outside ports es := by
  obtain ⟨w,row⟩ := shape.complete hu.1 hv.1 diff
  refine ⟨w,List.mem_filter.mpr ⟨row,?_⟩⟩
  unfold edge
  split <;> simp [hu.2,hv.2]

private theorem exterior_present {es : List Coupling} (shape : PortObstruction es)
    (ports : List Nat) (width : ports.length ≤ 5) :
    ∃ r, r ∈ PortPartition.outside ports es := by
  apply List.exists_mem_of_ne_nil
  intro empty
  have accepted : Gauge.switchable true [] = true :=
    (Gauge.switchable_exact _ _).mpr ⟨fun _ => false,by simp [Gauge.Switches]⟩
  have denied := shape.unswitchable ports width true
  rw [empty,accepted] at denied
  cases denied

private theorem edge_rep {u v : Nat} {w : Int} {es : List Coupling} (h : (edge u v,w) ∈ es) :
    CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.rep
      (liveNames es) (es.map Prod.fst) u =
    CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.rep
      (liveNames es) (es.map Prod.fst) v := by
  have both := ComponentMinimum.same_representative h
  by_cases order : u ≤ v
  · simpa [edge,order,ComponentMinimum.representative] using both
  · simpa [edge,order,ComponentMinimum.representative] using both.symm

private theorem member_piece {α : Type} (f : α → Nat) {xs : List α} {r : α} {k : Nat} (h : r ∈ xs)
    (eq : f r = k) : r ∈ (((xs.map fun s => (f s,s)).filter fun s => s.1 == k).map Prod.snd) :=
  List.mem_map.mpr ⟨(f r,r),List.mem_filter.mpr ⟨List.mem_map_of_mem h,beq_iff_eq.mpr eq⟩,rfl⟩

private theorem key_in_groups {xs : List Coupling} (f : Coupling → Nat) {r : Coupling} (h : r ∈ xs) :
    f r ∈ groups (xs.map fun s => (f s,s)) :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(f r,r),List.mem_map_of_mem h,rfl⟩)

private theorem piece_key {xs : List Coupling} {f : Coupling → Nat} {k : Nat} {r : Coupling}
    (h : r ∈ piece (xs.map fun s => (f s,s)) k) : r ∈ xs ∧ f r = k := by
  obtain ⟨row,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨hr,hk⟩ := List.mem_filter.mp hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact ⟨ha,beq_iff_eq.mp hk⟩

theorem PortObstruction.port_piece_carries {es : List Coupling} (shape : PortObstruction es) (ports : List Nat) (width : ports.length ≤ 5) :
    ∃ main ∈ PortPartition.pieces ports es, ContainsExterior es ports main ∧
      ∀ other ∈ PortPartition.pieces ports es, other ≠ main →
        ∀ r ∈ other, r.1.1 ∈ ports ∧ r.1.2 ∈ ports := by
  let xs := es
  let q := PortPartition.routing ports xs
  let tag := PortPartition.owner q
  obtain ⟨witness,seen⟩ := exterior_present shape ports width
  let root := witness.1.1
  have rootLive : OutsideVertex es ports root := (outside_data seen).1
  let k := PortPartition.zone q root
  have oneZone (v : Nat) (hv : OutsideVertex es ports v) : PortPartition.zone q v = k := by
    by_cases eq : v = root
    · rw [eq]
    · obtain ⟨w,hit⟩ := exterior_link shape hv rootLive eq
      exact edge_rep hit
  have owned {r : Coupling} (hr : r ∈ xs) (off : r.1.1 ∉ ports ∨ r.1.2 ∉ ports) : tag r = k := by
    change PortPartition.zone q (if ports.contains r.1.1 then r.1.2 else r.1.1) = k
    by_cases first : r.1.1 ∈ ports
    · have second := off.resolve_left (fun none => none first)
      have live₂ := Iteration.live_hit.mpr ⟨r,hr,Or.inr rfl⟩
      simpa [first] using oneZone r.1.2 ⟨live₂,second⟩
    · have live₁ := Iteration.live_hit.mpr ⟨r,hr,Or.inl rfl⟩
      simpa [first] using oneZone r.1.1 ⟨live₁,first⟩
  have rootSeen : witness ∈ xs := (List.mem_filter.mp seen).1
  have keyEq : tag witness = k := owned rootSeen (Or.inl rootLive.2)
  have group : k ∈ groups (PortPartition.tag q xs) := keyEq ▸ key_in_groups tag rootSeen
  refine ⟨piece (PortPartition.tag q xs) k,List.mem_map_of_mem group,?_,?_⟩
  · intro r hr
    have data := outside_data hr
    exact member_piece tag (List.mem_filter.mp hr).1 (owned (List.mem_filter.mp hr).1 (Or.inl data.1.2))
  · intro other here diff r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp here
    obtain ⟨present,name⟩ := piece_key hr
    constructor
    · by_contra off
      have eq := name.symm.trans (owned present (Or.inl off))
      exact diff (congrArg (piece (PortPartition.tag q xs)) eq)
    · by_contra off
      have eq := name.symm.trans (owned present (Or.inr off))
      exact diff (congrArg (piece (PortPartition.tag q xs)) eq)

private theorem articulation_same_zone {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} {xs : List Coupling}
    (covers : ContainsExterior es ports xs) (cut : Nat) {r s : Coupling}
    (hr : r ∈ PortPartition.outside ports es) (hs : s ∈ PortPartition.outside ports es) :
    Articulation.owner (Articulation.routing xs cut) r = Articulation.owner (Articulation.routing xs cut) s := by
  have data (z : Coupling) (hz : z ∈ PortPartition.outside ports es) :
      let v := if z.1.1 == cut then z.1.2 else z.1.1
      OutsideVertex es ports v ∧ v ≠ cut := by
    have sides := outside_data hz
    have ordered := (shape.canonical.2 z (List.mem_filter.mp hz).1).1
    by_cases h : z.1.1 = cut
    · simpa [h] using (show OutsideVertex es ports z.1.2 ∧ z.1.2 ≠ cut from
        ⟨sides.2,fun eq => ordered.ne (h.trans eq.symm)⟩)
    · simpa [h] using (show OutsideVertex es ports z.1.1 ∧ z.1.1 ≠ cut from ⟨sides.1,h⟩)
  let x := if r.1.1 == cut then r.1.2 else r.1.1
  let y := if s.1.1 == cut then s.1.2 else s.1.1
  have xData : OutsideVertex es ports x ∧ x ≠ cut := data r hr
  have yData : OutsideVertex es ports y ∧ y ≠ cut := data s hs
  change Articulation.zone (Articulation.routing xs cut) x = Articulation.zone (Articulation.routing xs cut) y
  by_cases h : x = y
  · rw [h]
  · obtain ⟨w,used⟩ := exterior_link shape xData.1 yData.1 h
    have inOutside : (edge x y,w) ∈ Articulation.offPort xs cut := by
      apply List.mem_filter.mpr
      refine ⟨covers used,?_⟩
      unfold edge
      split <;> simp [xData.2,yData.2]
    exact edge_rep inOutside

theorem PortObstruction.articulation_carries {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} (width : ports.length ≤ 5)
    {xs : List Coupling} (covers : ContainsExterior es ports xs) :
    ∃ b ∈ Articulation.splitAll xs, ContainsExterior es ports b := by
  obtain ⟨r,used⟩ := exterior_present shape ports width
  have step (cut : Nat) {bs : Articulation.Blocks} (h : ∃ b ∈ bs, ContainsExterior es ports b) :
      ∃ b ∈ Articulation.refineAt xs bs cut, ContainsExterior es ports b := by
    obtain ⟨b,hb,all⟩ := h
    let q := Articulation.routing xs cut
    let tag := Articulation.owner q
    let k := tag r
    have group : k ∈ groups (Articulation.tag q b) := key_in_groups tag (all used)
    refine ⟨piece (Articulation.tag q b) k,List.mem_flatMap.mpr ⟨b,hb,List.mem_map_of_mem group⟩,?_⟩
    intro s hs
    exact Articulation.mem_part.mpr ⟨all hs,articulation_same_zone shape covers cut hs used⟩
  have walk (cuts : List Nat) {bs : Articulation.Blocks} (h : ∃ b ∈ bs, ContainsExterior es ports b) :
      ∃ b ∈ cuts.foldl (Articulation.refineAt xs) bs, ContainsExterior es ports b := by
    induction cuts generalizing bs with
    | nil => exact h
    | cons p ps ih => exact ih (step p h)
  have nonempty : xs ≠ [] := List.ne_nil_of_mem (covers used)
  have initial : xs ∈ Articulation.seed xs := by simp [Articulation.seed,List.isEmpty_iff,nonempty]
  exact walk _ ⟨xs,initial,covers⟩

theorem PortObstruction.minimum_refuses_exterior {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} (width : ports.length ≤ 5)
    {xs : List Coupling} (covers : ContainsExterior es ports xs) (clauses : Nat) :
    Articulation.minimum clauses xs = none := by
  obtain ⟨b,hb,all⟩ := shape.articulation_carries width covers
  have noSwitch (negative : Bool) : Gauge.switchable negative b = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨g,signs⟩ := (Gauge.switchable_exact _ _).mp yes
    have found := (Gauge.switchable_exact negative (PortPartition.outside ports es)).mpr
      ⟨g,fun r h => signs r (all h)⟩
    rw [shape.unswitchable ports width negative] at found
    cases found
  have refused : minimize clauses b = none := by simp [minimize,noSwitch]
  have rejected : ¬ (((Articulation.splitAll xs).map (minimize clauses)).all Option.isSome) = true := by
    intro yes
    have h := List.all_eq_true.mp yes _ (List.mem_map_of_mem hb)
    rw [refused] at h
    cases h
  simp [Articulation.minimum,sumAnswers,rejected]

theorem PortObstruction.conditioned_minimum_refuses {es : List Coupling} (shape : PortObstruction es)
    {ports : List Nat} (width : ports.length ≤ 5)
    {ps : CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Table}
    (confined : Confined ports ps) {xs : List Coupling} (canon : Fixed.Canonical xs)
    (covers : ContainsExterior es ports xs) (clauses : Nat) (target : Int) :
    Articulation.minimum clauses (Budget.transport ps (target,xs)).2 = none :=
  shape.minimum_refuses_exterior width (transport_contains_exterior confined canon covers target) clauses

theorem port_piece_carries (e : Energy) (ports : List Nat) (width : ports.length ≤ 5) :
    ∃ main ∈ PortPartition.pieces ports (pad e).2, Carries e ports main ∧
      ∀ other ∈ PortPartition.pieces ports (pad e).2, other ≠ main →
        ∀ r ∈ other, r.1.1 ∈ ports ∧ r.1.2 ∈ ports :=
  (pad_port_obstruction e).port_piece_carries ports width

theorem articulation_carries {e : Energy} {ports : List Nat} (width : ports.length ≤ 5)
    {xs : List Coupling} (covers : Carries e ports xs) :
    ∃ b ∈ Articulation.splitAll xs, Carries e ports b :=
  (pad_port_obstruction e).articulation_carries width covers

theorem minimum_refuses_exterior {e : Energy} {ports : List Nat} (width : ports.length ≤ 5)
    {xs : List Coupling} (covers : Carries e ports xs) (clauses : Nat) :
    Articulation.minimum clauses xs = none :=
  (pad_port_obstruction e).minimum_refuses_exterior width covers clauses

theorem conditioned_minimum_refuses {e : Energy} {ports : List Nat} (width : ports.length ≤ 5)
    {ps : CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Table}
    (confined : Confined ports ps) {xs : List Coupling} (canon : Fixed.Canonical xs)
    (covers : Carries e ports xs) (clauses : Nat) (target : Int) :
    Articulation.minimum clauses (Budget.transport ps (target,xs)).2 = none :=
  (pad_port_obstruction e).conditioned_minimum_refuses width confined canon covers clauses target

#print axioms PortObstruction.port_piece_carries
#print axioms PortObstruction.conditioned_minimum_refuses
#print axioms port_piece_carries
#print axioms articulation_carries
#print axioms minimum_refuses_exterior
#print axioms conditioned_minimum_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
