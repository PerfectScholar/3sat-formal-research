import ResidualHornSharedProductFactoredTransversalTriangleForestSchedule
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev Gr := encGraph
private abbrev E := encPlanRow
private abbrev S := encPlan
private abbrev Q := encPair Gr Ns
private abbrev O := encOption E

theorem group_edges_poly : ComputableInPolyTime groupEdges Gr Gr :=
  map ((binary_div' (fst N N) (const 3)).prod (binary_div' (snd N N) (const 3)))

theorem remaining_poly :
    ComputableInPolyTime (fun p : Scope × Plan => remaining p.1 p.2) (encPair Ns S) Ns := by
  let ctx := encPair Ns S
  exact filterWithInput (test := fun (p : Scope × Plan) v => !(groups p.2).contains v)
    (fst Ns S) (bool_not.comp (contains (groups_poly.comp (fst ctx N).snd') (snd ctx N)))

theorem without_poly :
    ComputableInPolyTime (fun p : Scope × Nat => without p.1 p.2) (encPair Ns N) Ns := by
  let ctx := encPair Ns N
  exact filterWithInput (test := fun (p : Scope × Nat) v => v != p.2) (fst Ns N)
    (bool_not.comp (beq (snd ctx N) (fst ctx N).snd'))

private theorem nearby_poly :
    ComputableInPolyTime (fun p : Input × Nat => nearby p.1.1 p.1.2 p.2) (encPair Q N) Ns := by
  let ctx := encPair Q N
  let p := fst ctx N
  let u := snd ctx N
  let v := p.snd'
  exact filterWithInput (test := fun (p : Input × Nat) u => (u != p.2) && Fans.adjacent p.1.1 p.2 u)
    (fst Q N).snd'
    (bool_and' (bool_not.comp (beq u v)) (Fans.adjacent_poly.comp (p.fst'.fst'.prod (v.prod u))))

private theorem offer_poly :
    ComputableInPolyTime (fun p : Input × Nat => offer p.1.1 p.1.2 p.2) (encPair Q N) O := by
  let v := snd Q N
  let empty := (listIsEmpty' N).comp nearby_poly
  let singleton := decide_eq' ((length_list N).comp nearby_poly) (const 1)
  let root := (optionSome E).comp (v.prod (const (encOut := encOption N) none))
  let parent := (optionSome N).comp ((headD (encA := N) 0).comp nearby_poly)
  let leaf := (optionSome E).comp (v.prod parent)
  exact (empty.ite root (singleton.ite leaf (const none))).of_enc_eq (fun p => by
    cases h : nearby p.1.1 p.1.2 p.2 with
    | nil => simp [offer,h]
    | cons u tail =>
      cases tail <;> simp [offer,h,Function.comp_def])

private theorem first_leaf_poly :
    ComputableInPolyTime (fun p : Input => firstLeaf p.1 p.2) Q O :=
  findSome_poly (offer := fun (p : Input) v => offer p.1 p.2 v) (snd Gr Ns) offer_poly

private theorem step_poly :
    ComputableInPolyTime (fun x : Input × Plan => step x.1 x.2) (encPair Q S) S := by
  let p := fst Q S
  let done := snd Q S
  let pending := remaining_poly.comp (p.snd'.prod done)
  let pick := first_leaf_poly.comp (p.fst'.prod pending)
  let ctx := encPair Q S
  exact optionElimWithInput (body := fun (x : Input × Plan) e => e::x.2)
    pick done (cons' (snd ctx E) (fst ctx E).snd')

private theorem step_growth (p : Input) (done : Plan) :
    (S (step p done)).length ≤ (S done).length + (6*(Q p).length+5) := by
  cases next : firstLeaf p.1 (remaining p.2 done) with
  | none => simp [step,next]
  | some e =>
    have ext {v : Nat} (h : v ∈ remaining p.2 done) : (encNat v).length ≤ (Q p).length :=
      (length_le_encList_of_mem N (List.mem_of_mem_filter h)).trans (length_le_encPair_right Gr Ns p)
    obtain ⟨used,parent,_⟩ := leaf_specs next
    have bits := ext used
    simp only [Q,length_encPair] at bits
    cases h : e.2 with
    | none =>
      simp only [step,next,Option.elim_some,S,encPlan,encList_cons,List.length_append,length_frame,
        encPlanRow,length_encPair,h,encOption_none,List.length_nil]
      omega
    | some v =>
      have other := ext (mem_without.mp (parent v h)).1
      simp only [Q,length_encPair] at other
      simp only [step,next,Option.elim_some,S,encPlan,encList_cons,List.length_append,length_frame,
        encPlanRow,length_encPair,h,encOption_some,List.length_cons]
      omega

private theorem propose_poly : ComputableInPolyTime propose Q S := by
  have stepTime : ComputableInPolyTime (fun p : (Input × Plan) × Nat => step p.1.1 p.1.2)
      (encPair (encPair Q S) N) S := step_poly.comp (fst (encPair Q S) N)
  exact foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := S)
    (list := fun p : Input => p.2) (step := fun p st _ => step p st)
    (growth := fun p => 6*(Q p).length+5) (const [])
    ⟨snd Gr Ns,stepTime,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 6).mul PolyBounded.self).add (.const 5),fun p done _ _ => step_growth p done⟩

theorem schedule_poly : ComputableInPolyTime schedule Q (encOption S) := by
  let pending := remaining_poly.comp ((snd Gr Ns).prod propose_poly)
  let finished := (listIsEmpty' N).comp pending
  let order := (optionSome S).comp ((listReverse E).comp propose_poly)
  exact finished.ite order (const none)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule
