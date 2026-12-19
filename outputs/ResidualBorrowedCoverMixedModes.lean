import ResidualBorrowedCoverTwoModesNative
import ResidualProjectedPinsSharedOracleNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (Binary viable_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (pairwise_extend)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1600000

abbrev NameRecord := Nat × Clause'

abbrev maskCheck := CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared.check

def nameUnits (table : Rows) (v : Nat) (e : Entry) : Clause' :=
  ([false,true].filter fun b =>
    ((readOption e b).getD []).any fun j => clash table v j.1).map fun b => (e.1,!b)

def nameMask (table : Rows) (plan : List Entry) (v : Nat) : Clause' :=
  plan.flatMap (nameUnits table v)

def nameRecords (table : Rows) (plan : List Entry) (live : List Job) : List NameRecord :=
  (live.map Prod.fst).dedup.map fun v => (v,nameMask table plan v)

def viableRecords (o : Oracle) (records : List NameRecord) : List NameRecord :=
  records.filter fun r => maskCheck o r.2

def pairBans (o : Oracle) (records : List NameRecord) : Rows :=
  records.flatMap fun u =>
    (records.filter fun v => !maskCheck o (u.2 ++ v.2)).map fun v => [(u.1,false),(v.1,false)]

def restrictOutside (records : List NameRecord) (live : List Job) : List Job :=
  let names := records.map Prod.fst
  live.filter fun j => names.contains j.1

def interfaceFor (plan : List Entry) (table : Rows) (o : Oracle) (live : List Job) : Rows × List Job :=
  let records := viableRecords o (nameRecords table plan live)
  (table ++ pairBans o records,restrictOutside records live)

def admitPins (a : Nat → Bool) (ls : Clause') : Prop := ∀ l ∈ ls, a l.1 = l.2

private theorem admits_append {a : Nat → Bool} {l r : Clause'} :
    admitPins a (l ++ r) ↔ admitPins a l ∧ admitPins a r := by
  simp only [admitPins,List.mem_append]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨one,two⟩ p (hp | hp)
    · exact one p hp
    · exact two p hp

theorem name_mask_exact {table : Rows} {plan : List Entry} {a : Nat → Bool} {v : Nat} :
    admitPins a (nameMask table plan v) ↔
    ∀ e ∈ plan, ∀ j ∈ readMode a e, clash table v j.1 = false := by
  constructor
  · intro guarded e he j hj
    apply Bool.eq_false_of_not_eq_true
    intro clashFound
    have required : (e.1,!(a e.1)) ∈ nameMask table plan v := by
      refine List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem ?_⟩
      exact List.mem_filter.mpr
        ⟨by cases a e.1 <;> decide,List.any_eq_true.mpr ⟨j,hj,clashFound⟩⟩
    have impossible := guarded _ required
    change a e.1 = !(a e.1) at impossible
    cases h : a e.1 <;> simp [h] at impossible
  · intro safe l hl
    obtain ⟨e,he,found⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp found
    have concern := (List.mem_filter.mp used).2
    apply Bool.eq_not_of_ne
    intro same
    obtain ⟨j,hj,bad⟩ := List.any_eq_true.mp concern
    have clashFree := safe e he j (by simpa only [readMode,same] using hj)
    exact Bool.false_ne_true (clashFree.symm.trans bad)

theorem oracle_exact {f : Rows} (width : Binary f) (ls : Clause') :
    maskCheck (build f) ls = true ↔ ∃ a : Nat → Bool, f.eval a = true ∧ admitPins a ls := by
  rw [maskCheck,pairwise_extend width,viable_exact width]
  rfl

private theorem viable_record_iff {table : Rows} {plan : List Entry} {o : Oracle}
    {live : List Job} {r : NameRecord} :
    r ∈ viableRecords o (nameRecords table plan live) ↔
      r.1 ∈ live.map Prod.fst ∧ r.2 = nameMask table plan r.1 ∧ maskCheck o r.2 = true := by
  constructor
  · intro present
    obtain ⟨used,yes⟩ := List.mem_filter.mp present
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp used
    exact ⟨List.mem_dedup.mp hn,rfl,yes⟩
  · rintro ⟨hn,shape,yes⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r.1,List.mem_dedup.mpr hn,Prod.ext rfl shape.symm⟩,yes⟩

private theorem kept_iff {table : Rows} {plan : List Entry} {o : Oracle} {live : List Job} {j : Job} :
    j ∈ (interfaceFor plan table o live).2 ↔
    j ∈ live ∧ maskCheck o (nameMask table plan j.1) = true := by
  constructor
  · intro present
    obtain ⟨seen,name⟩ := List.mem_filter.mp present
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp name)
    obtain ⟨_,shape,yes⟩ := viable_record_iff.mp hr
    rw [shape,eq] at yes
    exact ⟨seen,yes⟩
  · rintro ⟨seen,yes⟩
    have inRecords : (j.1,nameMask table plan j.1) ∈ viableRecords o (nameRecords table plan live) :=
      viable_record_iff.mpr ⟨List.mem_map_of_mem seen,rfl,yes⟩
    exact List.mem_filter.mpr ⟨seen,List.contains_iff_mem.mpr (List.mem_map_of_mem inRecords)⟩

private theorem forbidden_record {table : Rows} {plan : List Entry} {o : Oracle}
    {live : List Job} {a b : Nat}
    (ha : a ∈ live.map Prod.fst) (hb : b ∈ live.map Prod.fst)
    (sa : maskCheck o (nameMask table plan a) = true) (sb : maskCheck o (nameMask table plan b) = true)
    (failed : maskCheck o (nameMask table plan a ++ nameMask table plan b) = false) :
    [(a,false),(b,false)] ∈ (interfaceFor plan table o live).1 := by
  let rs := viableRecords o (nameRecords table plan live)
  have ua : (a,nameMask table plan a) ∈ rs := viable_record_iff.mpr ⟨ha,rfl,sa⟩
  have ub : (b,nameMask table plan b) ∈ rs := viable_record_iff.mpr ⟨hb,rfl,sb⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(a,nameMask table plan a),ua,List.mem_map_of_mem (List.mem_filter.mpr ⟨ub,by rw [failed]; rfl⟩)⟩)

theorem interface_sub {table : Rows} {plan : List Entry} {o : Oracle} {live : List Job} :
    (interfaceFor plan table o live).2 ⊆ live :=
  fun _ h => (kept_iff.mp h).1

private theorem model_for_all_pins {base : Rows} (width : Binary base) {pins : Clause'}
    (root : (build base).1 = false)
    (all : ∀ l ∈ pins, ∀ r ∈ pins, maskCheck (build base) [l,r] = true) :
    ∃ a : Nat → Bool, base.eval a = true ∧ admitPins a pins := by
  apply (oracle_exact width pins).mp
  refine Bool.and_eq_true_iff.mpr ⟨by rw [root]; rfl,?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro r hr
  have accepted := (Bool.and_eq_true_iff.mp (all l hl r hr)).2
  exact List.all_eq_true.mp (List.all_eq_true.mp accepted l (by simp)) r (by simp)

theorem interface_exact {table : Rows} {plan : List Entry} {left : List Clause'} {live xs : List Job}
    (root : (build (compileModes table plan)).1 = false) :
    let base := compileModes table plan
    let reduced := interfaceFor plan table (build base) live
    (Full left reduced.2 xs ∧ Safe reduced.1 xs) ↔
      Full left live xs ∧ Safe table xs ∧
      ∃ a, base.eval a = true ∧ admitPins a (xs.flatMap fun j => nameMask table plan j.1) := by
  let base := compileModes table plan
  let reduced := interfaceFor plan table (build base) live
  let rs := viableRecords (build base) (nameRecords table plan live)
  have width : Binary base := compile_modes_width table plan
  change (Full left reduced.2 xs ∧ Safe reduced.1 xs) ↔ _
  constructor
  · rintro ⟨full,safe⟩
    have original : Full left live xs :=
      ⟨fun _ h => interface_sub (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    have old : Safe table xs := by
      intro a ha b hb apart
      apply Bool.eq_false_of_not_eq_true
      intro forbidden
      have onReduced : clash reduced.1 a.1 b.1 = true := by
        rcases Bool.or_eq_true_iff.mp forbidden with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
            (List.mem_append_left _ (List.contains_iff_mem.mp h))))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr
            (List.mem_append_left _ (List.contains_iff_mem.mp h))))
      exact Bool.false_ne_true ((safe a ha b hb apart).symm.trans onReduced)
    refine ⟨original,old,model_for_all_pins width root ?_⟩
    intro l hl r hr
    obtain ⟨a,ha,la⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,rb⟩ := List.mem_flatMap.mp hr
    have one := (kept_iff.mp (full.available ha)).2
    have two := (kept_iff.mp (full.available hb)).2
    apply (oracle_exact width [l,r]).mpr
    by_cases same : a.1 = b.1
    · obtain ⟨m,mBase,pins⟩ := (oracle_exact width _).mp one
      have rb' := rb
      rw [← same] at rb'
      exact ⟨m,mBase,by intro p hp; simp only [List.mem_pair] at hp; rcases hp with rfl | rfl; exacts [pins _ la,pins _ rb']⟩
    · have apart : leftKey a ≠ leftKey b := fun eq =>
        same (congrArg Prod.fst (List.inj_on_of_nodup_map full.leftUnique ha hb eq))
      have test : maskCheck (build base) (nameMask table plan a.1 ++ nameMask table plan b.1) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro failed
        have banned := forbidden_record (List.mem_map_of_mem (original.available ha))
          (List.mem_map_of_mem (original.available hb)) one two failed
        have deny : clash reduced.1 a.1 b.1 = true :=
          Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr banned))
        exact Bool.false_ne_true ((safe a ha b hb apart).symm.trans deny)
      obtain ⟨m,mBase,pins⟩ := (oracle_exact width _).mp test
      obtain ⟨pa,pb⟩ := admits_append.mp pins
      exact ⟨m,mBase,by intro p hp; simp only [List.mem_pair] at hp; rcases hp with rfl | rfl; exacts [pa _ la,pb _ rb]⟩
  · rintro ⟨full,safe,a,model,pins⟩
    have chosen {j : Job} (hj : j ∈ xs) : admitPins a (nameMask table plan j.1) :=
      fun l hl => pins l (List.mem_flatMap.mpr ⟨j,hj,hl⟩)
    have newFull : Full left reduced.2 xs :=
      ⟨fun _ h => kept_iff.mpr ⟨full.available h,(oracle_exact width _).mpr ⟨a,model,chosen h⟩⟩,
        full.leftUnique,full.rightUnique,full.count⟩
    refine ⟨newFull,?_⟩
    have noEntry {j k : Job} (hj : j ∈ xs) (hk : k ∈ xs) (apart : leftKey j ≠ leftKey k) :
        [(j.1,false),(k.1,false)] ∉ reduced.1 := by
      intro ban
      rcases List.mem_append.mp ban with known | added
      · exact Bool.false_ne_true ((safe j hj k hk apart).symm.trans
          (Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr known))))
      · obtain ⟨u,hu,trail⟩ := List.mem_flatMap.mp added
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp trail
        have fstEq : u.1 = j.1 := by simpa using congrArg (fun c : Clause' => (c.headD (0,false)).1) eq
        have sndEq : v.1 = k.1 := congrArg Prod.fst (List.cons.inj (List.cons.inj eq).2).1
        have bad := (List.mem_filter.mp hv).2
        have maskU := (viable_record_iff.mp hu).2.1
        have maskV := (viable_record_iff.mp (List.mem_filter.mp hv).1).2.1
        have good : maskCheck (build base) (u.2 ++ v.2) = true := by
          apply (oracle_exact width _).mpr
          refine ⟨a,model,admits_append.mpr ?_⟩
          rw [maskU,maskV,fstEq,sndEq]
          exact ⟨chosen hj,chosen hk⟩
        rw [good] at bad
        cases bad
    intro j hj k hk apart
    apply Bool.eq_false_of_not_eq_true
    intro bad
    rcases Bool.or_eq_true_iff.mp bad with pos | neg
    · exact noEntry hj hk apart (List.contains_iff_mem.mp pos)
    · exact noEntry hk hj (Ne.symm apart) (List.contains_iff_mem.mp neg)

#print axioms name_mask_exact
#print axioms oracle_exact
#print axioms interface_sub
#print axioms interface_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed
