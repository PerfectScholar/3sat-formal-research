import ResidualProbeSharedSeedPairFixedPointGadget

/-! The padded instances satisfy all the exact-rule stopping conditions. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open Pivot (neighbors neighbors_iff)
open Function
open Leaves.Closure.Joint

def Loopless (g : Edges) : Prop := ∀ v,(v,v) ∉ g

private theorem local_loopless : ∀ i : Port,(i,i) ∉ localEdges := by decide +kernel

private theorem local_triangle : ∀ i : Port,∃ a b : Port,
    Adjoins localEdges i a ∧ Adjoins localEdges i b ∧ Adjoins localEdges a b := by decide +kernel

private theorem local_three : ∀ i : Port,i ≠ 0 → ∃ a b c : Port,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Adjoins localEdges i a ∧ Adjoins localEdges i b ∧ Adjoins localEdges i c := by
  decide +kernel

private theorem local_witness : ∀ i j : Port,i ≠ 0 → Adjoins localEdges i j →
    ∃ d : Port,Adjoins localEdges i d ∧ d ≠ j ∧ ¬Adjoins localEdges j d := by decide +kernel

private theorem decode_edge {g : Edges} {v w : Nat} {i j : Port} (used : (tag v i,tag w j) ∈ pad g) :
    (i = 0 ∧ j = 0 ∧ (v,w) ∈ g) ∨ (v = w ∧ (i,j) ∈ localEdges) := by
  rcases edge_cases used with ⟨f,hf,eq⟩ | ⟨a,_,f,hf,eq⟩
  · have x : f.1 = v ∧ (0 : Port) = i := tag_eq (congrArg Prod.fst eq)
    have y : f.2 = w ∧ (0 : Port) = j := tag_eq (congrArg Prod.snd eq)
    exact .inl ⟨x.2.symm,y.2.symm,by simpa [← x.1,← y.1] using hf⟩
  · have x := tag_eq (congrArg Prod.fst eq)
    have y := tag_eq (congrArg Prod.snd eq)
    exact .inr ⟨x.1.symm.trans y.1,by simpa [← x.2,← y.2] using hf⟩

theorem decode_adj {g : Edges} {v w : Nat} {i j : Port} (used : Adjoins (pad g) (tag v i) (tag w j)) :
    (i = 0 ∧ j = 0 ∧ Adjoins g v w) ∨ (v = w ∧ Adjoins localEdges i j) := by
  rcases used with forward | reverse
  · rcases decode_edge forward with ⟨first,last,old⟩ | ⟨same,within⟩
    · exact .inl ⟨first,last,.inl old⟩
    · exact .inr ⟨same,.inl within⟩
  · rcases decode_edge reverse with ⟨first,last,old⟩ | ⟨same,within⟩
    · exact .inl ⟨last,first,.inr old⟩
    · exact .inr ⟨same.symm,.inr within⟩

private theorem follows {g : Edges} {v : Nat} {i j : Port} (hv : v ∈ vertices g)
    (h : Adjoins localEdges i j) : Adjoins (pad g) (tag v i) (tag v j) :=
  h.imp (frame_edge hv) (frame_edge hv)

private theorem root_follows {g : Edges} {v w : Nat} (h : Adjoins g v w) : Adjoins (pad g) (root v) (root w) :=
  h.imp root_edge root_edge

theorem loopless_pad {g : Edges} (safe : Loopless g) : Loopless (pad g) := by
  intro v hv
  obtain ⟨w,_,i,rfl⟩ := vertices_pad.mp (vertices_iff.mpr ⟨(v,v),hv,.inl rfl⟩)
  rcases decode_edge hv with ⟨_,_,edge⟩ | ⟨_,edge⟩
  · exact safe w edge
  · exact local_loopless i edge

private theorem external_neighbor {g : Edges} (safe : Loopless g) {v : Nat} (hv : v ∈ vertices g) :
    ∃ w,w ≠ v ∧ Adjoins g v w := by
  obtain ⟨⟨a,b⟩,he,endpoint⟩ := vertices_iff.mp hv
  rcases endpoint with rfl | rfl
  · refine ⟨b,?_,.inl he⟩
    rintro rfl
    exact safe _ he
  · refine ⟨a,?_,.inr he⟩
    rintro rfl
    exact safe _ he

private theorem three_neighbors {g : Edges} (safe : Loopless g) {x : Nat} (hx : x ∈ vertices (pad g)) :
    ∃ a b c : Nat,a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ∈ neighbors (pad g) x ∧ b ∈ neighbors (pad g) x ∧ c ∈ neighbors (pad g) x := by
  obtain ⟨v,hv,i,rfl⟩ := vertices_pad.mp hx
  by_cases original : i = 0
  · subst i
    obtain ⟨w,different,near⟩ := external_neighbor safe hv
    exact ⟨tag v 1,tag v 3,root w,
      fun eq => (by decide : (1 : Port) ≠ 3) (tag_eq eq).2,
      fun eq => different (tag_eq eq).1.symm,fun eq => different (tag_eq eq).1.symm,
      neighbors_iff.mpr (follows hv (by decide : Adjoins localEdges 0 1)),
      neighbors_iff.mpr (follows hv (by decide : Adjoins localEdges 0 3)),
      neighbors_iff.mpr (root_follows near)⟩
  · obtain ⟨a,b,c,ab,ac,bc,first,second,third⟩ := local_three i original
    exact ⟨tag v a,tag v b,tag v c,fun eq => ab (tag_eq eq).2,fun eq => ac (tag_eq eq).2,
      fun eq => bc (tag_eq eq).2,neighbors_iff.mpr (follows hv first),
      neighbors_iff.mpr (follows hv second),neighbors_iff.mpr (follows hv third)⟩

theorem pad_degree {g : Edges} (safe : Loopless g) {x : Nat} (hx : x ∈ vertices (pad g)) :
    3 ≤ (neighbors (pad g) x).length := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := three_neighbors safe hx
  have sub : ({a,b,c} : Finset Nat) ⊆ (neighbors (pad g) x).toFinset := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb
    · exact List.mem_toFinset.mpr hc
  have notBC : a ∉ ({b,c} : Finset Nat) := by simp [ab,ac]
  have notC : b ∉ ({c} : Finset Nat) := by simp [bc]
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem notBC,Finset.card_insert_of_notMem notC,Finset.card_singleton,
    List.toFinset_card_of_nodup (Pivot.neighbors_nodup _ _)] at count
  exact count

private theorem nonlocal {g : Edges} {v w : Nat} {i j : Port} (different : v ≠ w)
    (privateI : i ≠ 0 ∨ j ≠ 0) : ¬ Adjoins (pad g) (tag v i) (tag w j) := by
  intro h
  rcases decode_adj h with ⟨a,b,_⟩ | ⟨same,_⟩
  · exact privateI.elim (fun ne => ne a) (fun ne => ne b)
  · exact different same

theorem pad_no_domination {g : Edges} (safe : Loopless g) {u : Nat} (hu : u ∈ vertices (pad g))
    (v : Nat) : ¬ Neighborhood.Dominates (pad g) u v := by
  intro dom
  have next := Neighborhood.dominator_neighbor dom
  have hv : v ∈ vertices (pad g) := (List.mem_filter.mp next).1
  obtain ⟨x,hx,i,rfl⟩ := vertices_pad.mp hu
  obtain ⟨y,_,j,rfl⟩ := vertices_pad.mp hv
  have witness (d : Nat) (near : Adjoins (pad g) (tag x i) d) (unequal : d ≠ tag y j)
      (outside : ¬Adjoins (pad g) (tag y j) d) : False := by
    have contained := dom.2.2 (show d ∈ Neighborhood.around (pad g) (tag x i) from
      List.mem_cons_of_mem _ (neighbors_iff.mpr near))
    exact outside (neighbors_iff.mp ((List.mem_cons.mp contained).resolve_left unequal))
  rcases decode_adj (neighbors_iff.mp next) with ⟨rfl,rfl,base⟩ | ⟨rfl,inside⟩
  · have different : x ≠ y := by
      intro eq
      subst y
      exact safe x (base.elim id id)
    exact witness (tag x 1) (follows hx (by decide : Adjoins localEdges 0 1))
      (fun eq => different (tag_eq eq).1) (nonlocal different.symm (.inr (by decide)))
  · by_cases rootI : i = 0
    · subst i
      have privateJ : j ≠ 0 := fun eq => local_loopless 0 (by simpa [eq,Adjoins] using inside)
      obtain ⟨w,different,near⟩ := external_neighbor safe hx
      exact witness (root w) (root_follows near) (fun eq => different (tag_eq eq).1)
        (nonlocal different.symm (.inl privateJ))
    · obtain ⟨d,near,distinct,off⟩ := local_witness i j rootI inside
      refine witness (tag x d) (follows hx near) (fun eq => distinct (tag_eq eq).2) ?_
      intro adjacent
      rcases decode_adj adjacent with ⟨zeroJ,zeroD,_⟩ | ⟨_,edge⟩
      · exact distinct (zeroD.trans zeroJ.symm)
      · exact off edge

theorem pad_crown_misses {g : Edges} {v : Nat} (hv : v ∈ vertices (pad g)) :
    Neighborhood.Crown.probe (pad g) v = none := by
  obtain ⟨w,hw,i,rfl⟩ := vertices_pad.mp hv
  obtain ⟨a,b,first,last,closes⟩ := local_triangle i
  have aNear := neighbors_iff.mpr (follows hw first)
  have bNear := neighbors_iff.mpr (follows hw last)
  have notIndependent : Neighborhood.Crown.independent (pad g) (neighbors (pad g) (tag w i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro independent
    have valid := Neighborhood.Crown.independent_exact.mp independent
    rcases follows hw closes with h | h
    · exact valid _ h ⟨aNear,bNear⟩
    · exact valid _ h ⟨bNear,aNear⟩
  simp [Neighborhood.Crown.probe,Neighborhood.Crown.accept,notIndependent]

theorem pad_settled {g : Edges} (safe : Loopless g) : Leaves.Closure.Joint.Settled (pad g) := by
  refine ⟨?_,?_,?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun v hv => loopless_pad safe v (Leaves.Closure.Joint.loop_pin_iff.mp hv)
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u,hu,offer⟩ := Leaves.hub_iff.mp hv
    have eq := (Leaves.mate_some.mp (Leaves.offer_some offer).1).1
    have count := pad_degree safe hu
    simp [eq] at count
  · intro v hv
    cases found : Leaves.Closure.Folding.mark (pad g) v with
    | none => rfl
    | some p =>
      have eq := (Leaves.Closure.Folding.mark_exact.mp found).2.1
      rw [(Leaves.Closure.Folding.mark_exact.mp found).1] at eq
      have count := pad_degree safe hv
      simp [eq] at count

theorem pad_fixed {g : Edges} (safe : Loopless g) : simplify (pad g) = none := by
  have near : Neighborhood.simplify (pad g) = none :=
    (Neighborhood.simplify_none _).mpr ⟨pad_settled safe,fun _ hv => pad_no_domination safe hv⟩
  have prior : Neighborhood.Crown.simplify (pad g) = none :=
    (Neighborhood.Crown.simplify_none _).mpr ⟨near,fun _ => pad_crown_misses⟩
  let s := MatchingCover.recover (lifted (pad g))
  have no : both (pad g) s.toFinset = ∅ :=
    (pick_none _).mp (pad_pin_stops g) _ (recovered_optimal _)
  have pinsEmpty : pins (pad g) s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have contains := List.mem_toFinset.mpr hv
    rw [pins_set (pad g) s,no] at contains
    exact Finset.notMem_empty _ contains
  have batch : DoubleCover.extra (pad g) = none := by
    change (if (pins (pad g) s).isEmpty then none else
      some (Pivot.drop (pad g) (pins (pad g) s),(pins (pad g) s).length)) = none
    rw [pinsEmpty]
    rfl
  simp [simplify,DoubleCover.simplify,prior,batch,extra,pad_pin_stops g]

theorem pad_closes_trivially {g : Edges} (safe : Loopless g) : close (pad g) = (pad g,0) := by
  have once : Neighborhood.step simplify ((pad g,0),false) = ((pad g,0),true) := by
    simp [Neighborhood.step,pad_fixed safe]
  have fixed : Neighborhood.step simplify ((pad g,0),true) = ((pad g,0),true) := rfl
  rw [close,Neighborhood.run,iterate_succ_apply,once,iterate_fixed fixed]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint
