import ResidualHornSharedProductFactoredTransversalTriangleForestCycle
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorso
import ResidualJointParityComponents

/-! Split at opposite-polarity conflicts before choosing any cut vertices.
    Different pieces may share a variable with the same polarity. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_agree region_closed componentQuery)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (mergeAnswers)
open CanonicalResidual.TwoTerminal (localRows mem_local)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000

def vertexRow (v : Nat) : Clause Nat := [(v,true)]

def linkRow (e : Nat × Nat) : Clause Nat := [(e.1,true),(e.2,true)]

def scaffold (f : CNF Nat) : CNF Nat :=
  (candidates f).map vertexRow ++ (groupEdges (graph f)).map linkRow

def parts (f : CNF Nat) : List Scope := regions (scaffold f)

def piece (f : CNF Nat) (ns : Scope) : CNF Nat :=
  ((f.zipIdx).filter (fun p => ns.contains (p.2+1))).map Prod.fst

def answers (f : CNF Nat) : List (Option Bool) :=
  (parts f).map fun ns => Schedule.solve (piece f ns)

def widthCheck (f : CNF Nat) : Bool := f.all (fun r => r.length == 3)

def solve (f : CNF Nat) : Option Bool :=
  if widthCheck f then mergeAnswers (answers f) else none

theorem width_check_exact (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f,r.length = 3 := by
  simp only [widthCheck,List.all_eq_true,beq_iff_eq]

theorem piece_mem {f : CNF Nat} {ns : Scope} {r : Clause Nat} :
    r ∈ piece f ns ↔ ∃ i,(r,i) ∈ f.zipIdx ∧ i+1 ∈ ns := by
  constructor
  · intro h
    obtain ⟨⟨r,i⟩,used,rfl⟩ := List.mem_map.mp h
    exact ⟨i,(List.mem_filter.mp used).1,List.contains_iff_mem.mp (List.mem_filter.mp used).2⟩
  · rintro ⟨i,used,inside⟩
    exact List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr inside⟩,rfl⟩

private theorem indexed_row {f : CNF Nat} {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) :
    i < f.length ∧ r ∈ f := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp seen)
  exact ⟨hi,eq ▸ List.getElem_mem hi⟩

theorem component_cover {f : CNF Nat} {i : Nat} (live : i ∈ candidates f) :
    ∃ ns ∈ parts f,i ∈ ns :=
  region_cover (CNF.mem_vars.mpr
    ⟨vertexRow i,List.mem_append_left _ (List.mem_map_of_mem live),true,List.mem_cons_self⟩)

private theorem scaffold_vertices (f : CNF Nat) : (scaffold f).vars ⊆ candidates f := by
  intro v used
  obtain ⟨r,seen,b,atRow⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp seen with a | a
  · obtain ⟨u,live,rfl⟩ := List.mem_map.mp a
    have eq : (v,b) = (u,true) := List.mem_singleton.mp atRow
    have same : v = u := congrArg Prod.fst eq
    rwa [same]
  · obtain ⟨p,inGraph,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨x,y⟩,edge,rfl⟩ := List.mem_map.mp inGraph
    have shape := graph_shaped f (x,y) edge
    have hit : (v,b) ∈ [(x/3,true),(y/3,true)] := atRow
    rcases List.mem_cons.mp hit with first | last
    · have same : v = x/3 := congrArg Prod.fst first
      exact List.mem_range.mpr (same ▸ shape.2.1)
    · have same : v = y/3 := congrArg Prod.fst (List.mem_singleton.mp last)
      exact List.mem_range.mpr (same ▸ shape.2.2)

theorem answers_count (f : CNF Nat) : (answers f).length ≤ f.length+1 := by
  let q := componentQuery (scaffold f)
  have inside : Cofactor.Blocks.active q ⊆ candidates f := fun _ used =>
    scaffold_vertices f (CNF.mem_distinctVars.mp (Cofactor.Blocks.mem_active.mp used).1)
  have distinct : (Cofactor.Blocks.active q).Nodup := (CNF.nodup_distinctVars _).filter _
  have bound := (TwoTerminal.SignedIncidence.Components.discover_count q).trans
    (distinct.length_le_of_subset inside)
  rw [answers,List.length_map]
  change (TwoTerminal.SignedIncidence.Components.discover q).length ≤ f.length+1
  simpa only [candidates,List.length_range] using bound

theorem link_closed {f : CNF Nat} {ns : Scope} (area : ns ∈ parts f)
    {u v : Nat} (edge : (u,v) ∈ groupEdges (graph f)) (inside : u ∈ ns) : v ∈ ns := by
  have used : linkRow (u,v) ∈ scaffold f :=
    List.mem_append_right _ (List.mem_map_of_mem edge)
  exact region_closed area (mem_local.mpr ⟨used,(u,true),List.mem_cons_self,inside⟩)
    (l := (v,true)) (by simp [linkRow])

private theorem entry_has_mark {f : CNF Nat} {r : Clause Nat} {i : Nat} {l : Literal Nat}
    (seen : (r,i) ∈ f.zipIdx) (length : r.length = 3) (used : l ∈ r) :
    ∃ j < 3,(slot (i+1) j,l) ∈ marks f := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp used
  have small : j < 3 := length ▸ hj
  refine ⟨j,small,mark_mem.mpr ⟨(r,i),seen,j,small,?_⟩⟩
  simp [mark,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,eq]

theorem opposite_groups_linked {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    {r t : Clause Nat} {i j v : Nat} (seen₁ : (r,i) ∈ f.zipIdx) (seen₂ : (t,j) ∈ f.zipIdx)
    (distinct : i ≠ j) (negative : (v,false) ∈ r) (positive : (v,true) ∈ t) :
    (i+1,j+1) ∈ groupEdges (graph f) := by
  obtain ⟨k,hk,l⟩ := entry_has_mark seen₁ (width r (indexed_row seen₁).2) negative
  obtain ⟨m,hm,q⟩ := entry_has_mark seen₂ (width t (indexed_row seen₂).2) positive
  have different : slot (i+1) k ≠ slot (j+1) m := by
    intro eq
    have same := congrArg (· / 3) eq
    rw [Fans.slot_block _ hk,Fans.slot_block _ hm] at same
    exact distinct (Nat.succ.inj same)
  have conflict : (slot (i+1) k,slot (j+1) m) ∈ graph f := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨q,by simp [opposed,different,AffineClauseVolume.opposite]⟩,rfl⟩⟩
  unfold groupEdges
  simpa only [Fans.slot_block _ hk,Fans.slot_block _ hm] using
    List.mem_map_of_mem (f := fun e : Nat × Nat => (e.1/3,e.2/3)) conflict

theorem opposite_in_same_part {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    {ns ms : Scope} (hns : ns ∈ parts f) (hms : ms ∈ parts f)
    {r t : Clause Nat} {v : Nat} (a : r ∈ piece f ns) (b : t ∈ piece f ms)
    (negative : (v,false) ∈ r) (positive : (v,true) ∈ t) : ns = ms := by
  obtain ⟨i,seen₁,in₁⟩ := piece_mem.mp a
  obtain ⟨j,seen₂,in₂⟩ := piece_mem.mp b
  by_cases eq : i = j
  · exact region_agree hns hms (eq ▸ in₁) in₂
  · exact region_agree hns hms
      (link_closed hns (opposite_groups_linked width seen₁ seen₂ eq negative positive) in₁) in₂

theorem pieces_cover {f g : CNF Nat} {r : Clause Nat} (size : g.length = f.length) (used : r ∈ f) :
    ∃ ns ∈ parts g,r ∈ piece f ns := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp used
  have hit : (r,i) ∈ f.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem hi).trans (congrArg some eq))
  obtain ⟨ns,hns,inside⟩ := component_cover (f := g)
    (List.mem_range.mpr (show i+1 < g.length+1 by omega))
  exact ⟨ns,hns,piece_mem.mpr ⟨i,hit,inside⟩⟩

def Respects (pins : Nat → Option Bool) (a : Nat → Bool) : Prop :=
  ∀ v b, pins v = some b → a v = b

theorem layout_models_exact {f : CNF Nat} {areas : List Scope} (pins : Nat → Option Bool)
    (cover : ∀ r ∈ f,∃ ns ∈ areas,r ∈ piece f ns)
    (closed : ∀ {ns ms r t v},ns ∈ areas → ms ∈ areas → r ∈ piece f ns → t ∈ piece f ms →
      pins v = none → (v,false) ∈ r → (v,true) ∈ t → ns = ms) :
    (∃ a,f.eval a = true ∧ Respects pins a) ↔
      ∀ ns ∈ areas,∃ a,(piece f ns).eval a = true ∧ Respects pins a := by
  constructor
  · rintro ⟨a,model,pin⟩ ns _
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r used => ?_),pin⟩
    obtain ⟨i,seen,_⟩ := piece_mem.mp used
    exact (CNF.eval_eq_true_iff ..).mp model r (indexed_row seen).2
  · intro models
    classical
    have witnesses (ns : Scope) :
        ∃ a : Nat → Bool, ns ∈ areas → (piece f ns).eval a = true ∧ Respects pins a := by
      by_cases h : ns ∈ areas
      · exact let ⟨a,m,agree⟩ := models ns h; ⟨a,fun _ => ⟨m,agree⟩⟩
      · exact ⟨fun _ => false,fun used => (h used).elim⟩
    choose a valid using witnesses
    let chosen (v : Nat) := ∃ ns ∈ areas,∃ r ∈ piece f ns,(v,true) ∈ r ∧ a ns v = true
    let global (v : Nat) := (pins v).getD (Decidable.decide (chosen v))
    have fixed : Respects pins global := fun v b hit => by simp [global,hit]
    refine ⟨global,(CNF.eval_eq_true_iff ..).mpr (fun r used => ?_),fixed⟩
    obtain ⟨ns,hns,atPiece⟩ := cover r used
    have rOk := (CNF.eval_eq_true_iff ..).mp (valid ns hns).1 r atPiece
    obtain ⟨⟨v,b⟩,literal,sign⟩ := (Clause.eval_eq_true_iff ..).mp rOk
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨(v,b),literal,?_⟩
    change global v = b
    cases hp : pins v with
    | some value => exact (fixed v value hp).trans (((valid ns hns).2 v value hp).symm.trans sign)
    | none =>
      unfold global
      rw [hp,Option.getD_none]
      cases b with
      | true => exact decide_eq_true ⟨ns,hns,r,atPiece,literal,sign⟩
      | false =>
        exact decide_eq_false (fun ⟨ms,hms,t,atOther,pos,on⟩ => by
          obtain rfl := closed hns hms atPiece atOther hp literal pos
          exact Bool.false_ne_true (sign.symm.trans on))

theorem parts_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    f.Satisfiable ↔ ∀ ns ∈ parts f,(piece f ns).Satisfiable := by
  simpa [Respects,CNF.Satisfiable] using
    (layout_models_exact (fun _ => none) (areas := parts f) (fun _ => pieces_cover rfl)
      (fun hns hms a b _ neg pos => opposite_in_same_part width hns hms a b neg pos))

theorem piece_width {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) (ns : Scope) :
    ∀ r ∈ piece f ns,r.length = 3 := by
  intro r used
  obtain ⟨i,seen,_⟩ := piece_mem.mp used
  exact width r (indexed_row seen).2

theorem merge_exact {A : Type} {areas : List A} {test : A → Option Bool} {claim : A → Prop}
    (exact_ : ∀ a ∈ areas,∀ {b},test a = some b → (b = true ↔ claim a))
    {b : Bool} (hit : mergeAnswers (areas.map test) = some b) :
    b = true ↔ ∀ a ∈ areas,claim a := by
  unfold mergeAnswers at hit
  split at hit
  · rename_i bad
    have bit : b = false := (Option.some.inj hit).symm
    obtain ⟨ns,hns,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp bad)
    have unsat : ¬ (∀ a ∈ areas,claim a) := fun model =>
      Bool.false_ne_true ((exact_ ns hns failed).mpr (model ns hns))
    rw [bit]
    exact iff_of_false Bool.false_ne_true unsat
  · split at hit
    · rename_i all
      apply iff_of_true (Option.some.inj hit).symm
      intro ns hns
      have yes := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hns))
      exact (exact_ ns hns yes).mp rfl
    · contradiction

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  have width : widthCheck f = true := by
    by_contra off
    simp [solve,off] at hit
  have shape := (width_check_exact f).mp width
  simp only [solve,width,ite_true] at hit
  exact (merge_exact (fun ns _ {_} yes => Schedule.solve_cnf_exact (piece_width shape ns) yes) hit).trans
    (parts_exact shape).symm

theorem solve_scope (f : CNF Nat) :
    (solve f).isSome = true ↔ widthCheck f = true ∧
      ((∃ ns ∈ parts f,Schedule.solve (piece f ns) = some false) ∨
       (∀ ns ∈ parts f,(Schedule.solve (piece f ns)).isSome = true)) := by
  by_cases width : widthCheck f = true
  · simp only [solve,width,ite_true,true_and]
    unfold mergeAnswers
    split
    · rename_i bad
      exact iff_of_true rfl (.inl (List.mem_map.mp (List.contains_iff_mem.mp bad)))
    · rename_i no
      have never : ¬ ∃ ns ∈ parts f,Schedule.solve (piece f ns) = some false := fun ⟨ns,hns,bad⟩ =>
        no (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨ns,hns,bad⟩))
      simp only [never,false_or]
      have allDecided : (answers f).all (fun r => r == some true) = true ↔
          ∀ ns ∈ parts f,(Schedule.solve (piece f ns)).isSome = true := by
        rw [List.all_eq_true]
        constructor
        · intro all ns hns
          simp [beq_iff_eq.mp (all _ (List.mem_map_of_mem hns))]
        · intro all r seen
          obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp seen
          cases h : Schedule.solve (piece f ns) with
          | none => have next := all ns hns; simp [h] at next
          | some b =>
            cases b with
            | false => exact (never ⟨ns,hns,h⟩).elim
            | true => simp
      split
      · rename_i pass
        exact iff_of_true rfl (allDecided.mp pass)
      · rename_i fail
        exact iff_of_false (by decide) (fun hs => fail (allDecided.mpr hs))
  · simp [solve,width]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components
