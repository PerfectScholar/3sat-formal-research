import ResidualCoverageJoin

/-! A checked local phase remains available when its variables are renamed. -/
namespace CanonicalResidual.InterfaceSplit

open Finset Cslib.Logic.PL Phase Separator CoverageJoin

private theorem rowMap_filter (e : Nat ↪ Nat) (r p : Row) :
    (r.map (litMap e)).filter (fun l => l.1 ∉ Obligation.names (p.map (litMap e))) =
      (r.filter (fun l => l.1 ∉ Obligation.names p)).map (litMap e) := by
  rw [SplitSigns.names_map,Finset.filter_map]
  congr 1
  ext l
  simp only [Finset.mem_filter,Function.comp_apply]
  change l ∈ r ∧ e l.1 ∉ (Obligation.names p).map e ↔ l ∈ r ∧ l.1 ∉ Obligation.names p
  rw [Finset.mem_map']

theorem restrict_rename (e : Nat ↪ Nat) (f : Key) (p : Row) :
    restrictPlan (rename e f) (p.map (litMap e)) = rename e (restrictPlan f p) := by
  ext r
  rw [mem_restrictPlan,mem_rename]
  constructor
  · rintro ⟨mapped,known,apart,eq⟩
    obtain ⟨row,old,rfl⟩ := mem_rename.mp known
    rw [rowMap_filter] at eq
    exact ⟨_,mem_restrictPlan.mpr ⟨row,old,(Finset.disjoint_map _).mp apart,rfl⟩,eq⟩
  · rintro ⟨r,known,rfl⟩
    obtain ⟨row,old,apart,rfl⟩ := mem_restrictPlan.mp known
    exact ⟨_,mem_rename.mpr ⟨row,old,rfl⟩,(Finset.disjoint_map _).mpr apart,rowMap_filter e row p⟩

private theorem touched_rename (e : Nat ↪ Nat) (f : Key) (D : Finset Nat) :
    touched (rename e f) (D.map e) = rename e (touched f D) := by
  ext r
  rw [mem_touched,mem_rename (f := touched f D)]
  constructor
  · rintro ⟨seen,l,lit,mem⟩
    obtain ⟨q,qKnown,rfl⟩ := mem_rename.mp seen
    obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp lit
    exact ⟨q,mem_touched.mpr ⟨qKnown,m,hm,(Finset.mem_map' e).mp mem⟩,rfl⟩
  · rintro ⟨q,seen,rfl⟩
    obtain ⟨qKnown,m,hm,used⟩ := mem_touched.mp seen
    exact ⟨mem_rename.mpr ⟨q,qKnown,rfl⟩,litMap e m,Finset.mem_map.mpr ⟨m,hm,rfl⟩,
      Finset.mem_map.mpr ⟨m.1,used,rfl⟩⟩

private theorem preimage_bits (e : Nat ↪ Nat) {bits fence : Finset Nat} (sub : bits ⊆ fence.map e) :
    ∃ b ⊆ fence, b.map e = bits := by
  let b := fence.filter fun v => e v ∈ bits
  refine ⟨b,Finset.filter_subset _ _,?_⟩
  ext v
  constructor
  · rintro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp (sub hv)
    exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hv⟩,rfl⟩

private theorem cut_map {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (e : Nat ↪ Nat) (valid : cutCheck cap f fence inside = true) :
    cutCheck cap (rename e f) (fence.map e) (inside.map e) = true := by
  obtain ⟨live,sub,apart,small,closed,compat⟩ := cutCheck_iff.mp valid
  apply cutCheck_iff.mpr
  refine ⟨live.map,by rw [vars_rename]; exact Finset.map_subset_map.mpr sub,
    (Finset.disjoint_map _).mpr apart,by simpa only [Finset.card_map] using small,?_,?_⟩
  · unfold IsBoundary at closed ⊢
    rw [touched_rename,vars_rename,← Finset.map_union]
    exact Finset.map_subset_map.mpr closed
  · intro bits allowed
    obtain ⟨b,allowedB,rfl⟩ := preimage_bits e (Finset.mem_powerset.mp allowed)
    obtain ⟨locals,used,witness⟩ := compat b (Finset.mem_powerset.mpr allowedB)
    refine ⟨locals.map e,Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp used)),?_⟩
    intro row hr
    rw [touched_rename] at hr
    obtain ⟨q,hq,rfl⟩ := mem_rename.mp hr
    obtain ⟨l,lit,eq⟩ := witness q hq
    refine ⟨litMap e l,Finset.mem_map.mpr ⟨l,lit,rfl⟩,?_⟩
    change decide (e l.1 ∈ locals.map e ∪ b.map e) = l.2
    rw [← Finset.map_union]
    simpa only [Finset.mem_map'] using eq

private theorem listed_fence {f : Key} {p : Finset Nat × Finset Nat} (listed : p ∈ cutCandidates f) : p.1 ⊆ vars f := by
  obtain ⟨D,found,inner⟩ := List.mem_flatMap.mp listed
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp inner
  rcases List.mem_cons.mp found with empty | point
  · simp [empty]
  · obtain ⟨v,seen,rfl⟩ := List.mem_map.mp point
    exact Finset.singleton_subset_iff.mpr ((Finset.mem_sort _).mp seen)

private theorem interiors_map_subset (cap : Nat) (e : Nat ↪ Nat) (f : Key) :
    (interiors cap f).map e ⊆ interiors cap (rename e f) := by
  intro v seen
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp seen
  obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨listed,cert⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  exact valid_cut_included (by rw [vars_rename]; exact Finset.map_subset_map.mpr (listed_fence listed))
    (by simpa only [Finset.card_map] using cutCandidates_fence listed) (cut_map e cert)
    (Finset.mem_map.mpr ⟨w,h,rfl⟩)

theorem compact_rename_subset (cap : Nat) (e : Nat ↪ Nat) (f : Key) :
    compact cap (rename e f) ⊆ rename e (compact cap f) := by
  intro r retained
  obtain ⟨orig,away⟩ := Finset.mem_sdiff.mp retained
  obtain ⟨q,hq,rfl⟩ := mem_rename.mp orig
  refine mem_rename.mpr ⟨q,Finset.mem_sdiff.mpr ⟨hq,?_⟩,rfl⟩
  intro touchedOld
  obtain ⟨_,l,hl,inside⟩ := mem_touched.mp touchedOld
  exact away (mem_touched.mpr ⟨mem_rename.mpr ⟨q,hq,rfl⟩,litMap e l,Finset.mem_map.mpr ⟨l,hl,rfl⟩,
    interiors_map_subset cap e f (Finset.mem_map.mpr ⟨l.1,inside,rfl⟩)⟩)

theorem check_rename {cap : Nat} {f out : Key} {p : Row} (e : Nat ↪ Nat)
    (old : Phase.check cap f p = some out) :
    ∃ r, Phase.check cap (rename e f) (p.map (litMap e)) = some r ∧ r ⊆ rename e out := by
  unfold Phase.check at old
  dsimp only at old
  split at old
  · rename_i valid
    obtain rfl := Option.some.inj old
    let r := Phase.candidate cap (rename e f) (p.map (litMap e))
    have sub : r ⊆ rename e (Phase.candidate cap f p) := by
      simp only [r,Phase.candidate,restrict_rename]
      exact compact_rename_subset cap e _
    have covers : Covers r (rename e f) := by
      intro row seen
      obtain ⟨q,hq,rfl⟩ := mem_rename.mp (sub seen)
      obtain ⟨m,hm,under⟩ := valid.2.1 q hq
      exact ⟨_,mem_rename.mpr ⟨m,hm,rfl⟩,Finset.map_subset_map.mpr under⟩
    have small := (Finset.card_le_card (Separator.vars_mono sub)).trans_lt
      (show (vars (rename e (Phase.candidate cap f p))).card < (vars (rename e f)).card from by
        simpa only [vars_rename,Finset.card_map] using valid.2.2)
    exact ⟨r,by simp [Phase.check,← show r = Phase.candidate cap (rename e f) (p.map (litMap e)) by rfl,
      tautological_map,valid.1,covers,small],sub⟩
  · contradiction

private theorem reversed_wire {f : Key} {a b : Nat} {s : Bool} (wire : SignedBroadcast f a b s) :
    SignedBroadcast f b a s := by
  refine ⟨Ne.symm wire.1,wire.2.2.1,wire.2.1,?_⟩
  intro v seen oppositeA oppositeB
  simpa only [Phase.busRow,Finset.insert_comm] using wire.2.2.2 v seen oppositeB oppositeA

private theorem plan_wire {f : Key} {l : Literal Nat} :
    l ∈ SignedPlan.plan f ↔ ∃ (s : Bool) (a b : Nat), SignedBroadcast f a b s ∧ (l = (a,true) ∨ l = (b,true)) := by
  constructor
  · intro known
    obtain ⟨s,p,hp,hit⟩ := SignedPlan.mem_plan.mp known
    exact ⟨s,p.1,p.2,(SignedPlan.edge_spec.mp hp).2,hit⟩
  · rintro ⟨s,a,b,wire,hit⟩
    rcases lt_or_gt_of_ne wire.1 with order | order
    · exact SignedPlan.mem_plan.mpr ⟨s,(a,b),SignedPlan.edge_spec.mpr ⟨order,wire⟩,hit⟩
    · exact SignedPlan.mem_plan.mpr ⟨s,(b,a),SignedPlan.edge_spec.mpr ⟨order,reversed_wire wire⟩,hit.symm⟩

theorem bus_map (e : Nat ↪ Nat) (a b v : Nat) (s : Bool) :
    (busRow a b v s).map (litMap e) = busRow (e a) (e b) (e v) s := by
  simp [busRow,litMap]
  rfl

private theorem reflect_wire (e : Nat ↪ Nat) {f : Key} {a b : Nat} {s : Bool}
    (wire : SignedBroadcast (rename e f) (e a) (e b) s) : SignedBroadcast f a b s := by
  have active {v : Nat} (seen : e v ∈ vars (rename e f)) : v ∈ vars f := by
    rw [vars_rename,Finset.mem_map'] at seen
    exact seen
  refine ⟨fun h => wire.1 (congrArg e h),active wire.2.1,active wire.2.2.1,?_⟩
  intro v seen notA notB
  have live : e v ∈ vars (rename e f) := by rw [vars_rename,Finset.mem_map']; exact seen
  have row := wire.2.2.2 (e v) live (fun h => notA (e.injective h)) (fun h => notB (e.injective h))
  obtain ⟨r,hr,eq⟩ := mem_rename.mp row
  rw [← bus_map] at eq
  exact Finset.map_inj.mp eq ▸ hr

theorem plan_rename (e : Nat ↪ Nat) (f : Key) : SignedPlan.plan (rename e f) = (SignedPlan.plan f).map (litMap e) := by
  ext l
  constructor
  · intro used
    obtain ⟨s,a,b,wire,hit⟩ := plan_wire.mp used
    have first := wire.2.1
    have last := wire.2.2.1
    rw [vars_rename] at first last
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp first
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp last
    have recovered := reflect_wire e wire
    rcases hit with rfl | rfl
    · exact Finset.mem_map.mpr ⟨(i,true),plan_wire.mpr ⟨s,i,j,recovered,Or.inl rfl⟩,rfl⟩
    · exact Finset.mem_map.mpr ⟨(j,true),plan_wire.mpr ⟨s,i,j,recovered,Or.inr rfl⟩,rfl⟩
  · intro used
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp used
    obtain ⟨s,a,b,wire,hit⟩ := plan_wire.mp hl
    rcases hit with rfl | rfl
    · exact plan_wire.mpr ⟨s,e a,e b,rename_broadcast e wire,Or.inl rfl⟩
    · exact plan_wire.mpr ⟨s,e a,e b,rename_broadcast e wire,Or.inr rfl⟩

end CanonicalResidual.InterfaceSplit

#print axioms CanonicalResidual.InterfaceSplit.check_rename
#print axioms CanonicalResidual.InterfaceSplit.plan_rename
