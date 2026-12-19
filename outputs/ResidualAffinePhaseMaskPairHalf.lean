import ResidualAffinePhaseMaskRankOneCore

/-! Two proper residual affine denials can leave an affine accepted relation
only by partitioning a relative hyperplane into two equal parts. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits extend worlds mem_worlds Covered restrict_world nonempty_worlds deny deny_exact)
open AffineRelativeBasis (holds_append)

theorem holds_cons (e : Eqn) (F : Equations) (a : Assignment) :
    AffineSystem.Holds (e::F) a ↔ e.Holds a ∧ F.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_cons]

private theorem covered_join {s : Finset Nat} {F G : Equations}
    (f : Covered s F) (g : Covered s G) : Covered s (F ++ G) := by
  intro e he
  exact (List.mem_append.mp he).elim (f e) (g e)

private theorem covered_cons {s : Finset Nat} {F : Equations} {e : Eqn}
    (f : Covered s F) (vars : ∀ v ∈ e.vars, v ∈ s) : Covered s (e::F) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | later
  · exact vars
  · exact f r later

private theorem read_restrict {s : Finset Nat} {F : Equations} (covered : Covered s F) (a : Assignment) :
    (fun v : ↥s => a v) ∈ worlds s F ↔ F.Holds a := by
  constructor
  · intro h e he
    have read : e.vars.map (extend s (fun v : ↥s => a v)) = e.vars.map a :=
      List.map_congr_left fun v hv => by simp [extend,covered e he v hv]
    simpa only [AffineEquation.Holds,read] using (mem_worlds.mp h) e he
  · exact restrict_world covered

private theorem worlds_mono {s : Finset Nat} {F G : Equations}
    (imp : ∀ a, F.Holds a → G.Holds a) : worlds s F ⊆ worlds s G :=
  fun _ h => mem_worlds.mpr (imp _ (mem_worlds.mp h))

private def shift {s : Finset Nat} (x y z : Bits s) : Bits s := fun v => z v + x v + y v

private theorem shift_twice {s : Finset Nat} (x y z : Bits s) :
    shift x y (shift x y z) = z := by
  funext i
  change (z i + x i + y i) + x i + y i = z i
  cases z i <;> cases x i <;> cases y i <;> rfl

private theorem shift_extend {s : Finset Nat} (x y z : Bits s) :
    extend s (shift x y z) = fun i => extend s z i + extend s x i + extend s y i := by
  funext i
  by_cases h : i ∈ s <;> simp [extend,h,shift]
  rfl

theorem affine_half {s : Finset Nat} {F : Equations} {e : Eqn}
    (scope : Covered s F) (names : ∀ v ∈ e.vars, v ∈ s)
    (left : XORSAT.Satisfiable (e::F)) (right : XORSAT.Satisfiable (AffineWidthTwo.negate e::F)) :
    2 * (worlds s (e::F)).card = (worlds s F).card := by
  classical
  let ne := AffineWidthTwo.negate e
  obtain ⟨x,hx⟩ := (nonempty_worlds (covered_cons scope names)).mpr left
  obtain ⟨y,hy⟩ := (nonempty_worlds (covered_cons scope (e := ne) names)).mpr right
  obtain ⟨xe,xF⟩ := (holds_cons e F _).mp (mem_worlds.mp hx)
  obtain ⟨ye,yF⟩ := (holds_cons ne F _).mp (mem_worlds.mp hy)
  have stays (z : Bits s) (model : F.Holds (extend s z)) : F.Holds (extend s (shift x y z)) := by
    rw [shift_extend]
    exact AffineWidthTwo.mix3 model xF yF
  have flip (z : Bits s) :
      (e.vars.map (extend s (shift x y z))).sum = !((e.vars.map (extend s z)).sum) := by
    have yes : (e.vars.map (extend s x)).sum = e.rhs := xe
    have no : (e.vars.map (extend s y)).sum = !e.rhs := ye
    rw [shift_extend,List.sum_map_add,List.sum_map_add,yes,no]
    cases (e.vars.map (extend s z)).sum <;> cases e.rhs <;> rfl
  have exchange (z : Bits s) :
      z ∈ worlds s (e::F) ↔ shift x y z ∈ worlds s (ne::F) := by
    rw [mem_worlds,mem_worlds,holds_cons,holds_cons]
    constructor
    · rintro ⟨he,hF⟩
      exact ⟨(flip z).trans (congrArg Bool.not he),stays z hF⟩
    · rintro ⟨he,hF⟩
      have board := stays (shift x y z) hF
      rw [shift_twice] at board
      refine ⟨?_,board⟩
      have eq : Bool.not ((e.vars.map (extend s z)).sum) = Bool.not e.rhs := (flip z).symm.trans he
      change (e.vars.map (extend s z)).sum = e.rhs
      simpa only [Bool.not_not] using congrArg Bool.not eq
  have same : (worlds s (e::F)).card = (worlds s (ne::F)).card := by
    apply Finset.card_bij (fun z _ => shift x y z)
    · exact fun z hz => (exchange z).mp hz
    · intro u _ v _ eq
      simpa only [shift_twice] using congrArg (shift x y) eq
    · intro z hz
      exact ⟨shift x y z,(exchange _).mpr (by simpa only [shift_twice] using hz),shift_twice ..⟩
  have union : worlds s F = worlds s (e::F) ∪ worlds s (ne::F) := by
    ext z
    simp only [Finset.mem_union,mem_worlds,holds_cons,ne,AffineWidthTwo.negate_exact]
    tauto
  have apart : Disjoint (worlds s (e::F)) (worlds s (ne::F)) := by
    refine Finset.disjoint_left.mpr fun z h₁ h₂ => ?_
    exact (AffineWidthTwo.negate_exact ..).mp ((holds_cons ..).mp (mem_worlds.mp h₂)).1
      ((holds_cons ..).mp (mem_worlds.mp h₁)).1
  rw [union,Finset.card_union_of_disjoint apart,← same]
  omega

private theorem unsatisfied_implies {F : Equations} {e : Eqn}
    (miss : AffineWidthTwo.implies (F,e) = false) :
    XORSAT.Satisfiable (AffineWidthTwo.negate e::F) := by
  apply (XORSAT.solve_eq_true_iff _).mp
  simpa [AffineWidthTwo.implies] using miss

theorem two_splits {F D : Equations} (miss : AffineFrameRankOne.one (F,D) = none)
    (live : XORSAT.Satisfiable (D ++ F)) :
    ∃ e ∈ D, ∃ g ∈ D, XORSAT.Satisfiable (e::F) ∧
      XORSAT.Satisfiable (AffineWidthTwo.negate e::F) ∧ XORSAT.Satisfiable (g::e::F) ∧
      XORSAT.Satisfiable (AffineWidthTwo.negate g::e::F) := by
  cases found : AffineFrameRankOne.pivot (F,D) with
  | none => simp [AffineFrameRankOne.one,found] at miss
  | some e =>
    have he : e ∈ D := List.mem_of_find?_eq_some found
    have prior := List.find?_some (p := fun e => !AffineWidthTwo.implies (F,e)) found
    have noE : AffineWidthTwo.implies (F,e) = false := by simpa using prior
    have cannot : ¬ D.all (fun g => AffineWidthTwo.implies (e::F,g)) = true := by
      intro yes
      simp [AffineFrameRankOne.one,found,yes] at miss
    obtain ⟨g,hg,noG⟩ : ∃ g ∈ D, AffineWidthTwo.implies (e::F,g) = false := by
      by_contra absent
      apply cannot
      apply List.all_eq_true.mpr
      intro r hr
      cases yes : AffineWidthTwo.implies (e::F,r) with
      | true => rfl
      | false => exact (absent ⟨r,hr,yes⟩).elim
    obtain ⟨a,holds⟩ := live
    obtain ⟨denial,board⟩ := (holds_append ..).mp holds
    refine ⟨e,he,g,hg,⟨a,(holds_cons ..).mpr ⟨denial e he,board⟩⟩,
      unsatisfied_implies noE,⟨a,(holds_cons ..).mpr ⟨denial g hg,
        (holds_cons ..).mpr ⟨denial e he,board⟩⟩⟩,unsatisfied_implies noG⟩

theorem denial_quarter {s : Finset Nat} {F D : Equations} (scope : Covered s F) (seen : Covered s D)
    (miss : AffineFrameRankOne.one (F,D) = none) (live : XORSAT.Satisfiable (D ++ F)) :
    4 * (worlds s (D ++ F)).card ≤ (worlds s F).card := by
  obtain ⟨e,he,g,hg,left,right,lower,upper⟩ := two_splits miss live
  have first := affine_half scope (seen e he) left right
  have second := affine_half (covered_cons scope (seen e he)) (seen g hg) lower upper
  have contain : worlds s (D ++ F) ⊆ worlds s (g::e::F) := worlds_mono fun a ha => by
    obtain ⟨hd,hf⟩ := (holds_append ..).mp ha
    exact (holds_cons ..).mpr ⟨hd g hg,(holds_cons ..).mpr ⟨hd e he,hf⟩⟩
  have small := Finset.card_le_card contain
  omega

private theorem inspect_missing {F : Equations} {c : Row} (miss : RankOneClosure.inspect (F,c) = none) :
    AffineFrameRankOne.one (F,deny c) = none ∧ XORSAT.Satisfiable (deny c ++ F) := by
  have live := (RankOneClosure.inspect_none_rank miss).1
  have yes := (XORSAT.solve_eq_true_iff _).mpr live
  cases found : AffineFrameRankOne.one (F,deny c) with
  | none => exact ⟨rfl,live⟩
  | some v => simp [RankOneClosure.inspect,yes,found] at miss

theorem affine_pair_one {F G : Equations} {c d : Row}
    (mc : RankOneClosure.inspect (F,c) = none) (md : RankOneClosure.inspect (F,d) = none)
    (exactness : ∀ a : Assignment, F.Holds a → (G.Holds a ↔ c.eval a = true ∧ d.eval a = true)) :
    ∃ e ∈ G, (∀ a : Assignment, F.Holds a → (e.Holds a ↔ c.eval a = true ∧ d.eval a = true)) ∧
      ¬ XORSAT.Satisfiable (deny c ++ deny d ++ F) := by
  classical
  obtain ⟨missC,liveC⟩ := inspect_missing mc
  obtain ⟨missD,liveD⟩ := inspect_missing md
  let s := (XORSAT.labels (F ++ deny c ++ deny d ++ G)).toFinset
  have scopeAll : Covered s (F ++ deny c ++ deny d ++ G) := fun e he v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  have scopeF : Covered s F := fun e he => scopeAll e
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have scopeC : Covered s (deny c) := fun e he => scopeAll e
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have scopeD : Covered s (deny d) := fun e he => scopeAll e
    (List.mem_append_left _ (List.mem_append_right _ he))
  have scopeG : Covered s G := fun e he => scopeAll e (List.mem_append_right _ he)
  let base := worlds s F
  let rejectC := worlds s (deny c ++ F)
  let rejectD := worlds s (deny d ++ F)
  let kept := worlds s (G ++ F)
  have cSize : 4 * rejectC.card ≤ base.card := denial_quarter scopeF scopeC missC liveC
  have dSize : 4 * rejectD.card ≤ base.card := denial_quarter scopeF scopeD missD liveD
  have offIn : rejectC ∪ rejectD ⊆ base := by
    apply Finset.union_subset <;> exact worlds_mono (fun _ h => ((holds_append ..).mp h).2)
  have partition : kept = base \ (rejectC ∪ rejectD) := by
    ext x
    simp only [kept,base,rejectC,rejectD,Finset.mem_sdiff,Finset.mem_union,mem_worlds,holds_append,deny_exact]
    by_cases has : F.Holds (extend s x)
    · rw [exactness _ has]
      cases c.eval (extend s x) <;> cases d.eval (extend s x) <;> simp [has]
    · simp [has]
  have count : kept.card + (rejectC ∪ rejectD).card = base.card := by
    rw [partition]
    exact Finset.card_sdiff_add_card_eq_card offIn
  have cover := Finset.card_union_le rejectC rejectD
  have positive : 0 < base.card := by
    apply Finset.card_pos.mpr
    obtain ⟨a,ha⟩ := liveC
    exact ⟨_,restrict_world scopeF ((holds_append ..).mp ha).2⟩
  have accepts : kept.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b,denied⟩ := liveC
  obtain ⟨outside,model⟩ := (holds_append ..).mp denied
  have failG : ¬ G.Holds b := fun h =>
    Bool.false_ne_true (((deny_exact c b).mp outside).symm.trans ((exactness b model).mp h).1)
  simp only [AffineSystem.Holds,not_forall] at failG
  obtain ⟨e,he,bad⟩ := failG
  have goodE : XORSAT.Satisfiable (e::F) := by
    obtain ⟨a,ha⟩ := accepts
    obtain ⟨g,f⟩ := (holds_append ..).mp (mem_worlds.mp ha)
    exact ⟨_,(holds_cons ..).mpr ⟨g e he,f⟩⟩
  have badE : XORSAT.Satisfiable (AffineWidthTwo.negate e::F) :=
    ⟨b,(holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr bad,model⟩⟩
  let half := worlds s (e::F)
  have halfCount : 2 * half.card = base.card := affine_half scopeF (scopeG e he) goodE badE
  have insideHalf : kept ⊆ half := worlds_mono fun a h => by
    obtain ⟨gs,fs⟩ := (holds_append ..).mp h
    exact (holds_cons ..).mpr ⟨gs e he,fs⟩
  have subCount := Finset.card_le_card insideHalf
  have equal : kept = half := Finset.eq_of_subset_of_card_le insideHalf (by omega)
  have overlap := Finset.card_union_add_card_inter rejectC rejectD
  have empty : rejectC ∩ rejectD = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨e,he,fun a valid => ?_,?_⟩
  · have boardLaw : AffineSystem.Holds (e::F) a ↔ (G ++ F).Holds a := by
      rw [← read_restrict (covered_cons scopeF (scopeG e he)),← read_restrict (covered_join scopeG scopeF)]
      exact Iff.of_eq (congrArg (fun xs : Finset (Bits s) => (fun v : ↥s => a v) ∈ xs) equal.symm)
    rw [holds_cons,holds_append] at boardLaw
    exact ⟨fun yes => (exactness a valid).mp ((boardLaw.mp ⟨yes,valid⟩).1),
      fun yes => (boardLaw.mpr ⟨(exactness a valid).mpr yes,valid⟩).1⟩
  · rintro ⟨a,ha⟩
    obtain ⟨cd,hf⟩ := (holds_append ..).mp ha
    obtain ⟨rc,rd⟩ := (holds_append ..).mp cd
    have member : (fun v : ↥s => a v) ∈ rejectC ∩ rejectD := Finset.mem_inter.mpr
      ⟨restrict_world (covered_join scopeC scopeF) ((holds_append ..).mpr ⟨rc,hf⟩),
       restrict_world (covered_join scopeD scopeF) ((holds_append ..).mpr ⟨rd,hf⟩)⟩
    rw [empty] at member
    exact Finset.notMem_empty _ member

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf
