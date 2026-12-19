import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresGeometry
import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientClosureHardness

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket (SourceLinear)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000

private theorem address_internal {s : Site} {k : Nat} (lower : 2 ≤ k) (upper : k < 7) :
    internal s (address s k) := by
  have n0 : k ≠ 0 := by omega
  have n1 : k ≠ 1 := by omega
  simp only [address,n0,n1,ite_false,internal]
  omega

private theorem block_locality {s : Site} {r : Row} (used : r ∈ block s) {x : Nat}
    (named : x ∈ r.map Prod.fst) : Endpoint s x ∨ internal s x := by
  obtain ⟨l,inside,rfl⟩ := List.mem_map.mp named
  rcases block_occurrence used inside with trigger | ⟨k,eq⟩
  · exact .inl (.inr (.inr trigger))
  · rw [eq]
    have forms : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val := by omega
    rcases forms with zero | one | later
    · exact .inl (.inl (by simp [address,zero]))
    · exact .inl (.inr (.inl (by simp [address,one])))
    · exact .inr (address_internal later k.isLt)

private theorem shared_endpoint {s t : Site} (placedS : Placed s) (placedT : Placed t) (apart : s ≠ t)
    {r q : Row} (inS : r ∈ block s) (inT : q ∈ block t) {x : Nat}
    (rName : x ∈ r.map Prod.fst) (qName : x ∈ q.map Prod.fst) : Endpoint s x := by
  rcases block_locality inS rName with endpoint | inside
  · exact endpoint
  · rcases block_locality inT qName with endpoint | other
    · exact (internal_not_endpoint placedS placedT inside endpoint).elim
    · exact (apart (internal_unique placedS placedT inside other)).elim

private theorem body_names (s : Site) (r : Row) :
    (r.map (SignedPropagationSubstitution.rename (labeling s))).map Prod.fst = (r.map Prod.fst).map (address s) := by
  simp [List.map_map,Function.comp_def,SignedPropagationSubstitution.rename,labeling]

private theorem body_one_endpoint {s : Site} (placed : Placed s) {r : Row} (used : r ∈ body s)
    {x y : Nat} (inX : x ∈ r.map Prod.fst) (inY : y ∈ r.map Prod.fst)
    (endX : Endpoint s x) (endY : Endpoint s y) : x = y := by
  obtain ⟨raw,listed,rfl⟩ := List.mem_map.mp used
  rw [body_names] at inX inY
  obtain ⟨j,here,rfl⟩ := List.mem_map.mp inX
  obtain ⟨k,there,rfl⟩ := List.mem_map.mp inY
  have take {v : Nat} (source : v ∈ raw.map Prod.fst) (exposed : Endpoint s (address s v)) :
      v ∈ (raw.map Prod.fst).filter (fun x => decide (x < 3)) := by
    apply List.mem_filter.mpr
    refine ⟨source,decide_eq_true ?_⟩
    by_contra large
    obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp source
    exact internal_not_endpoint placed placed (address_internal (by omega) (template_bounds listed inRow)) exposed
  have p := take here endX
  have q := take there endY
  have size := template_one_port raw listed
  generalize (raw.map Prod.fst).filter (fun x => decide (x < 3)) = ports at p q size
  cases ports with
  | nil => simp at size
  | cons sole tail =>
      cases tail with
      | nil => exact congrArg (address s) ((List.mem_singleton.mp p).trans (List.mem_singleton.mp q).symm)
      | cons other tail => simp at size

private theorem gate_endpoint {s : Site} (placed : Placed s) {v : Nat}
    (used : v ∈ (gate s).map Prod.fst) (visible : Endpoint s v) : GateEndpoint s v := by
  simp only [gate,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact .inl rfl
  · have privateStart : internal s s.start := ⟨le_rfl,by omega⟩
    exact (internal_not_endpoint placed placed privateStart visible).elim
  · exact .inr rfl

private theorem blocks_cross {s t : Site} (placedS : Placed s) (placedT : Placed t) (apart : s ≠ t)
    {r q : Row} (inS : r ∈ block s) (inT : q ∈ block t) {u v : Nat}
    (different : u ≠ v) (ur : u ∈ r.map Prod.fst) (vr : v ∈ r.map Prod.fst)
    (uq : u ∈ q.map Prod.fst) (vq : v ∈ q.map Prod.fst) : False := by
  have su := shared_endpoint placedS placedT apart inS inT ur uq
  have sv := shared_endpoint placedS placedT apart inS inT vr vq
  have tu := shared_endpoint placedT placedS apart.symm inT inS uq ur
  have tv := shared_endpoint placedT placedS apart.symm inT inS vq vr
  rcases List.mem_cons.mp inS with rfl | first
  · rcases List.mem_cons.mp inT with rfl | second
    · exact apart (gate_pair_unique placedS placedT different
        (gate_endpoint placedS ur su) (gate_endpoint placedS vr sv)
        (gate_endpoint placedT uq tu) (gate_endpoint placedT vq tv))
    · exact different (body_one_endpoint placedT second uq vq tu tv)
  · exact different (body_one_endpoint placedS first ur vr su sv)

private theorem primary_name {f : Formula} {r : Row} (fromCore : r ∈ f.relabel primary) {x : Nat}
    (has : x ∈ r.map Prod.fst) : ∃ v, x = primary v := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp fromCore
  rw [JointFixed.names_relabel] at has
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp has
  exact ⟨v,rfl⟩

private theorem core_cross {s : Site} (placed : Placed s) {f : Formula} {r q : Row}
    (inCore : r ∈ f.relabel primary) (inBlock : q ∈ block s) {u v : Nat}
    (apart : u ≠ v) (ur : u ∈ r.map Prod.fst) (vr : v ∈ r.map Prod.fst)
    (uq : u ∈ q.map Prod.fst) (vq : v ∈ q.map Prod.fst) : False := by
  obtain ⟨x,rfl⟩ := primary_name inCore ur
  obtain ⟨y,rfl⟩ := primary_name inCore vr
  have endU := (block_locality inBlock uq).resolve_right (primary_not_internal placed x)
  have endV := (block_locality inBlock vq).resolve_right (primary_not_internal placed y)
  exact apart (primary_endpoint_unique placed endU endV)

theorem linear_from_source {f : Formula} (shape : SourceLinear f) : LinearRows f := by
  intro r inR q inQ u ur v vr apart uq vq
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp inR
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp inQ
  have first := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have second := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  have same : i = j := shape _ first _ second u ur v vr apart uq vq
  subst j
  rfl

theorem linear_relabel {f : Formula} (shape : LinearRows f) {name : Nat → Nat} (inject : Function.Injective name) :
    LinearRows (f.relabel name) := by
  intro r inR q inQ u ur v vr apart uq vq
  obtain ⟨r,rawR,rfl⟩ := List.mem_map.mp inR
  obtain ⟨q,rawQ,rfl⟩ := List.mem_map.mp inQ
  rw [JointFixed.names_relabel] at ur vr uq vq
  obtain ⟨x,xr,rfl⟩ := List.mem_map.mp ur
  obtain ⟨y,yr,rfl⟩ := List.mem_map.mp vr
  obtain ⟨x',xq,eqX⟩ := List.mem_map.mp uq
  obtain ⟨y',yq,eqY⟩ := List.mem_map.mp vq
  have same := shape r rawR q rawQ x xr y yr (fun eq => apart (congrArg name eq)) (inject eqX ▸ xq) (inject eqY ▸ yq)
  exact congrArg (Clause.relabel name) same

theorem wired_linear {f : Formula} (shape : LinearRows f) : LinearRows (wired f) := by
  intro r inR q inQ u ur v vr apart uq vq
  rcases List.mem_append.mp inR with oldR | newR <;> rcases List.mem_append.mp inQ with oldQ | newQ
  · exact linear_relabel shape primary_injective r oldR q oldQ u ur v vr apart uq vq
  · obtain ⟨s,placed,blockQ⟩ := List.mem_flatMap.mp newQ
    exact (core_cross (sites_placed placed) oldR blockQ apart ur vr uq vq).elim
  · obtain ⟨s,placed,blockR⟩ := List.mem_flatMap.mp newR
    exact (core_cross (sites_placed placed) oldQ blockR apart uq vq ur vr).elim
  · obtain ⟨s,placedS,blockR⟩ := List.mem_flatMap.mp newR
    obtain ⟨t,placedT,blockQ⟩ := List.mem_flatMap.mp newQ
    by_cases same : s = t
    · subst t
      exact block_linear (sites_placed placedS) r blockR q blockQ u ur v vr apart uq vq
    · exact (blocks_cross (sites_placed placedS) (sites_placed placedT) same blockR blockQ apart ur vr uq vq).elim

#print axioms linear_from_source
#print axioms wired_linear

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
