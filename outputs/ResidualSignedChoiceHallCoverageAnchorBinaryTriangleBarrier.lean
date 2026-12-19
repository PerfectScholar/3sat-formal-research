import ResidualSignedChoiceHallCoverageAnchorBinarySaturationNative
import ResidualScopeGuardStarTriangleFree

/-! In a triangle-free linear core, the projected rows of any scheduled phase
    have disjoint supports, apart from repetitions of the same row. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DistinctSupports (support support_mem)
open PropagationRepair (opposite)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 2250000

private def pins (s : SeedPair) : Finset Nat := {s.1.1,s.2.1}

private def trim (s : SeedPair) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => decide (l.1 ∉ pins s))

private theorem origin {f : CNF Nat} {s : SeedPair} {r : Clause Nat} (used : r ∈ cofactor (f,s)) :
    ∃ q ∈ f, r = trim s q := by
  obtain ⟨q,seen,eq⟩ := HornPair.restrictList_view
    (pins := [(s.1.1,!s.1.2),(s.2.1,!s.2.2)]) used
  rw [HornPair.pins_pair] at eq
  exact ⟨q,seen,eq⟩

private theorem seed_pins {s : SeedPair} {t : Clause Nat} (inc : pairClause s ⊆ t) :
    pins s ⊆ support t := by
  intro v hv
  change v ∈ ({s.1.1,s.2.1} : Finset Nat) at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with eq | eq
  · exact support_mem.mpr ⟨s.1,inc List.mem_cons_self,eq.symm⟩
  · exact support_mem.mpr ⟨s.2,inc (List.mem_cons_of_mem _ List.mem_cons_self),eq.symm⟩

private theorem intersect_eq {A B : Finset Nat} (thin : (A ∩ B).card ≤ 1)
    {x y : Nat} (xA : x ∈ A) (xB : x ∈ B) (yA : y ∈ A) (yB : y ∈ B) : x = y := by
  by_contra different
  exact (not_lt_of_ge thin) (Finset.one_lt_card.mpr
    ⟨x,Finset.mem_inter.mpr ⟨xA,xB⟩,y,Finset.mem_inter.mpr ⟨yA,yB⟩,different⟩)

private theorem outside_kept {s : SeedPair} {q seed known : Clause Nat}
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed) :
    support q \ support seed ⊆ support (BinaryConflict.strip (known,trim s q)) := by
  intro v hv
  obtain ⟨fromQ,outside⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨l,used,rfl⟩ := support_mem.mp fromQ
  apply support_mem.mpr
  refine ⟨l,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨used,decide_eq_true
    (fun h => outside (scheduled h))⟩,?_⟩,rfl⟩
  have absent : known.contains (opposite l) = false := Bool.eq_false_iff.mpr (fun hit =>
    outside (support_mem.mpr ⟨opposite l,knowledge (List.contains_iff_mem.mp hit),rfl⟩))
  change (!known.contains (opposite l)) = true
  simp only [absent,Bool.not_false]

private theorem width_other {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {q seed known : Clause Nat} (seedIn : seed ∈ f) (atQ : q ∈ f) (apart : q ≠ seed)
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed) :
    2 ≤ (BinaryConflict.strip (known,trim s q)).length := by
  have cap := shape.2 q atQ seed seedIn apart
  have split := Finset.card_sdiff_add_card_inter (support q) (support seed)
  have full := (shape.1 q atQ).2
  have retained := Finset.card_le_card (outside_kept (q := q) scheduled knowledge)
  have size := List.toFinset_card_le ((BinaryConflict.strip (known,trim s q)).map Prod.fst)
  rw [List.length_map] at size
  change (support (BinaryConflict.strip (known,trim s q))).card ≤ _ at size
  omega

private theorem enabled_short {known r : Clause Nat} {l : Literal Nat}
    (unique : r.Nodup) (enabled : enables known l r = true) :
    (BinaryConflict.strip (known,r)).length ≤ 1 := by
  have uniform (k : Literal Nat) (used : k ∈ BinaryConflict.strip (known,r)) : k = l := by
    obtain ⟨seen,kept⟩ := List.mem_filter.mp used
    have disj := List.all_eq_true.mp (Bool.and_eq_true_iff.mp enabled).2 k seen
    rw [Bool.or_eq_true] at disj
    have absent : opposite k ∉ known := by simpa using kept
    exact beq_iff_eq.mp (disj.resolve_right (fun blocked => absent (List.contains_iff_mem.mp blocked)))
  have nodup : (BinaryConflict.strip (known,r)).Nodup := unique.filter _
  rcases eq : BinaryConflict.strip (known,r) with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · simp
  · simp
  · have same : x = y := (uniform x (by simp [eq])).trans (uniform y (by simp [eq])).symm
    simp [eq,same] at nodup

private theorem collect_in_seed {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {seed letters : Clause Nat} (seedIn : seed ∈ f) (scheduled : pins s ⊆ support seed) :
    collect (cofactor (f,s),letters) ⊆ seed := by
  have safe (n : Nat) : ((fun known => step ((cofactor (f,s),letters),known))^[n] []) ⊆ seed := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro l hit
      let known := ((fun known => step ((cofactor (f,s),letters),known))^[k]) []
      change known ⊆ seed at ih
      have why : (known.contains l || (cofactor (f,s)).any (enables known l)) = true :=
        (List.mem_filter.mp hit).2
      rw [Bool.or_eq_true] at why
      rcases why with previous | new
      · exact ih (List.contains_iff_mem.mp previous)
      · obtain ⟨r,used,cert⟩ := List.any_eq_true.mp new
        obtain ⟨q,listed,rfl⟩ := origin used
        have lit : l ∈ trim s q := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp cert).1
        have tiny := enabled_short ((HornPair.linear_unique shape q listed).filter _) cert
        by_cases same : q = seed
        · exact same ▸ (List.mem_filter.mp lit).1
        · have wide := width_other shape seedIn listed same scheduled ih
          change (BinaryConflict.strip (known,trim s q)).length ≤ 1 at tiny
          omega
  exact safe letters.length

private theorem strip_seed {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {seed known : Clause Nat} (seedIn : seed ∈ f) (knowledge : known ⊆ seed) :
    BinaryConflict.strip (known,trim s seed) = trim s seed := by
  apply List.filter_eq_self.mpr
  intro l used
  have fromSeed : l ∈ seed := (List.mem_filter.mp used).1
  have fixed := shape.1 seed seedIn
  have clean := (GridBarrier.source_row fixed.1 fixed.2).2
  have absent : known.contains (opposite l) = false := Bool.eq_false_iff.mpr (fun bad =>
    clean ⟨l,List.mem_toFinset.mpr fromSeed,
      List.mem_toFinset.mpr (knowledge (List.contains_iff_mem.mp bad))⟩)
  change (!known.contains (opposite l)) = true
  simp only [absent,Bool.not_false]

private theorem short_loses {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {q seed known : Clause Nat} (atQ : q ∈ f)
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed)
    (short : (BinaryConflict.strip (known,trim s q)).length ≤ 2) :
    ∃ v ∈ support q, v ∈ support seed := by
  by_cases found : ∃ v ∈ support q, v ∈ support seed
  · exact found
  · have keep : support q ⊆ support (BinaryConflict.strip (known,trim s q)) := by
      intro v hv
      exact outside_kept scheduled knowledge (Finset.mem_sdiff.mpr ⟨hv,fun h => found ⟨v,hv,h⟩⟩)
    have remain := Finset.card_le_card keep
    have full := (shape.1 q atQ).2
    have size := List.toFinset_card_le ((BinaryConflict.strip (known,trim s q)).map Prod.fst)
    rw [List.length_map] at size
    change (support (BinaryConflict.strip (known,trim s q))).card ≤ _ at size
    omega

private theorem short_other_outside {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {q seed known : Clause Nat} (atQ : q ∈ f) (seedIn : seed ∈ f) (different : q ≠ seed)
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed)
    (short : (BinaryConflict.strip (known,trim s q)).length ≤ 2)
    {x : Nat} (kept : x ∈ support (BinaryConflict.strip (known,trim s q))) : x ∉ support seed := by
  intro atSeed
  have extra : support q \ support seed ⊆
      (support (BinaryConflict.strip (known,trim s q))).erase x := by
    intro v hv
    have ne : v ≠ x := fun eq => (Finset.mem_sdiff.mp hv).2 (eq.symm ▸ atSeed)
    exact Finset.mem_erase.mpr ⟨ne,outside_kept scheduled knowledge hv⟩
  have count := Finset.card_le_card extra
  rw [Finset.card_erase_of_mem kept] at count
  have cap := shape.2 q atQ seed seedIn different
  have split := Finset.card_sdiff_add_card_inter (support q) (support seed)
  have full := (shape.1 q atQ).2
  have size := List.toFinset_card_le ((BinaryConflict.strip (known,trim s q)).map Prod.fst)
  rw [List.length_map] at size
  change (support (BinaryConflict.strip (known,trim s q))).card ≤ _ at size
  omega

private theorem clipped_from_source {s : SeedPair} {q known : Clause Nat} :
    support (BinaryConflict.strip (known,trim s q)) ⊆ support q := by
  intro v hv
  obtain ⟨l,seen,rfl⟩ := support_mem.mp hv
  exact support_mem.mpr ⟨l,(List.mem_filter.mp (List.mem_filter.mp seen).1).1,rfl⟩

private theorem projected_disjoint {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    {s : SeedPair} {seed known : Clause Nat} (seedIn : seed ∈ f)
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed)
    {r t : Clause Nat} (hr : r ∈ BinaryConflict.project (cofactor (f,s),known))
    (ht : t ∈ BinaryConflict.project (cofactor (f,s),known)) (apart : r ≠ t) :
    Disjoint (support r) (support t) := by
  obtain ⟨qr,fromR,formedR⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  obtain ⟨qt,fromT,formedT⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  obtain ⟨a,atA,rfl⟩ := origin fromR
  obtain ⟨b,atB,rfl⟩ := origin fromT
  subst r
  subst t
  have ab : a ≠ b := fun eq => apart (congrArg (fun q => BinaryConflict.strip (known,trim s q)) eq)
  have ar := of_decide_eq_true (List.mem_filter.mp hr).2
  have bt := of_decide_eq_true (List.mem_filter.mp ht).2
  apply Finset.disjoint_left.mpr
  intro x atR atT
  have xa := clipped_from_source atR
  have xb := clipped_from_source atT
  by_cases aSeed : a = seed
  · exact short_other_outside shape atB seedIn (fun eq => ab (aSeed.trans eq.symm))
      scheduled knowledge bt atT (aSeed ▸ xa)
  by_cases bSeed : b = seed
  · exact short_other_outside shape atA seedIn aSeed scheduled knowledge ar atR (bSeed ▸ xb)
  have xOut := short_other_outside shape atA seedIn aSeed scheduled knowledge ar atR
  obtain ⟨p,ap,sp⟩ := short_loses shape atA scheduled knowledge ar
  obtain ⟨q,bq,sq⟩ := short_loses shape atB scheduled knowledge bt
  rcases triangle a atA b atB seed seedIn ab bSeed (Ne.symm aSeed)
      x (Finset.mem_inter.mpr ⟨xa,xb⟩) q (Finset.mem_inter.mpr ⟨bq,sq⟩)
      p (Finset.mem_inter.mpr ⟨sp,ap⟩) with xq | qp | px
  · exact xOut (xq.symm ▸ sq)
  · have xp := intersect_eq (shape.2 a atA b atB ab) xa xb ap (qp ▸ bq)
    exact xOut (xp.symm ▸ sp)
  · exact xOut (px ▸ sp)

private theorem projected_nonempty {f : CNF Nat} (shape : HornPair.LinearThree f)
    {s : SeedPair} {seed known : Clause Nat} (seedIn : seed ∈ f)
    (scheduled : pins s ⊆ support seed) (knowledge : known ⊆ seed)
    {r : Clause Nat} (hr : r ∈ BinaryConflict.project (cofactor (f,s),known)) : r ≠ [] := by
  obtain ⟨src,used,formed⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  obtain ⟨a,atA,rfl⟩ := origin used
  subst r
  intro empty
  by_cases same : a = seed
  · subst a
    rw [strip_seed shape seedIn knowledge] at empty
    have keep := HornPair.row_width seed (pins s)
    change (support seed \ pins s).card ≤ (trim s seed).length at keep
    rw [empty,List.length_nil] at keep
    have split := Finset.card_sdiff_add_card_inter (support seed) (pins s)
    have full := (shape.1 seed seedIn).2
    have limit := (Finset.card_le_card (Finset.inter_subset_right :
      support seed ∩ pins s ⊆ pins s)).trans (DistinctSupports.card_pair _ _)
    omega
  · have remain := width_other shape seedIn atA same scheduled knowledge
    rw [empty,List.length_nil] at remain
    omega

private theorem sat_of_disjoint {g : CNF Nat} (noEmpty : ∀ r ∈ g,r ≠ [])
    (apart : ∀ r ∈ g,∀ t ∈ g,r ≠ t → Disjoint (support r) (support t)) : g.Satisfiable := by
  classical
  have nonempty (r : {r : Clause Nat // r ∈ g}) : ∃ l, l ∈ r.1 :=
    List.exists_mem_of_ne_nil _ (noEmpty r.1 r.2)
  let pick (r : {r : Clause Nat // r ∈ g}) := (nonempty r).choose
  have atR (r : {r : Clause Nat // r ∈ g}) : (pick r).1 ∈ support r.1 :=
    support_mem.mpr ⟨_,(nonempty r).choose_spec,rfl⟩
  have inj : Function.Injective (fun r => (pick r).1) := by
    intro r t eq
    change (pick r).1 = (pick t).1 at eq
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (apart r.1 r.2 t.1 t.2 ne) (atR r) (eq.symm ▸ atR t)
  let a (v : Nat) := if h : ∃ r, (pick r).1 = v then (pick h.choose).2 else false
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  let here : {r : Clause Nat // r ∈ g} := ⟨r,used⟩
  refine (Clause.eval_eq_true_iff ..).mpr ⟨pick here,(nonempty here).choose_spec,?_⟩
  have h : ∃ t, (pick t).1 = (pick here).1 := ⟨here,rfl⟩
  have eq : h.choose = here := inj h.choose_spec
  change a (pick here).1 = (pick here).2
  simp only [a,dite_eq_left h,eq]

theorem scheduled_projection_satisfiable {f : CNF Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) {s : SeedPair} (scheduled : s ∈ seeds f) (letters : Clause Nat) :
    (BinaryConflict.project (cofactor (f,s),collect (cofactor (f,s),letters))).Satisfiable := by
  obtain ⟨seed,seedIn,_,hit⟩ := seed_origin scheduled
  have pinned := seed_pins hit
  have known := collect_in_seed (letters := letters) shape seedIn pinned
  exact sat_of_disjoint (fun _ => projected_nonempty shape seedIn pinned known)
    (fun _ a _ b => projected_disjoint shape triangle seedIn pinned known a b)

theorem triangle_phase_no_refutation {f : CNF Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) {s : SeedPair} (scheduled : s ∈ seeds f) :
    (BinaryConflict.report ((f,vocabulary f),s)).2.2 = false := by
  have prior := linear_phase_no_conflict shape s
  have new := (TwoSAT.solve_eq_true_iff _).mpr ⟨BinaryConflict.project_width _,
    scheduled_projection_satisfiable shape triangle scheduled (vocabulary f)⟩
  change conflict (cofactor (f,s),collect (cofactor (f,s),vocabulary f)) = false at prior
  change (conflict _ || BinaryConflict.rejects (cofactor (f,s),collect (cofactor (f,s),vocabulary f))) = false
  simp [prior,BinaryConflict.rejects,new]

theorem triangle_no_learning {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f) :
    BinaryConflict.upgradedLearned f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hit
  obtain ⟨s,scheduled,refuted,_⟩ := BinaryConflict.learned_has_certificate.mp hit
  rw [triangle_phase_no_refutation shape triangle scheduled] at refuted
  contradiction

theorem triangle_core_stalled {f : CNF Nat} (shape : HornPair.LinearThree f) (triangle : NoTriangle f)
    (nonempty : f ≠ []) : decideCore f = none := by
  have prior := learned_empty_linear shape
  have same := DoublePhases.reduce_of_no_learning prior
  have old : DoublePhases.stabilize f = f :=
    (DoublePhases.stabilize_of_first_closed (show learned (DoublePhases.reduce f) = [] by rw [same]; exact prior)).trans same
  have newer := triangle_no_learning shape triangle
  have keeps := reduce_of_no_learning _ newer
  have closed : close f = f := (stabilize_of_first_closed _ projectedCorrect
    (show BinaryConflict.upgradedLearned (reduce BinaryConflict.upgradedLearned f) = [] by rw [keeps]; exact newer)).trans keeps
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f nonempty
  have wide : f.all (fun r => decide (r.length ≤ 2)) ≠ true := by
    intro narrow
    have small := of_decide_eq_true (List.all_eq_true.mp narrow r used)
    rw [(shape.1 r used).1] at small
    exact (by decide : ¬ 3 ≤ 2) small
  have noAnswer : decidePrepared f = none := by rw [decidePrepared,ite_eq_right wide]
  simp [decideCore,decideAfter,old,noAnswer,closed]

theorem P_eq_NP_of_triangle_core_remaining (decider : CNF Nat → Bool)
    (native : ComputableInPolyTime decider encCNF encBool)
    (correct : ∀ f, decideCore f = none → (decider f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.P_eq_NP_if_triangle_free_decided
    decider native _ enc
  intro f shape nonempty
  exact correct f (triangle_core_stalled shape.1 shape.2 nonempty)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.TriangleBarrier
