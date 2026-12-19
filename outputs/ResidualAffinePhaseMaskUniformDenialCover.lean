import ResidualAffinePhaseMaskPentadScan

/-! Tight uniform denial covers, including covers clipped to an affine half. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered Apart bad deny deny_exact extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails covered_append covered_prepend rank_volume read_world)
open PairHalf (holds_cons affine_half)

local notation "rejected" => AffineClauseVolume.rejected

private theorem bad_subset {s : Finset Nat} {F : Equations} {f : CNF Nat} {c : Row} (hc : c ∈ f) :
    bad s F c ⊆ rejected s F f := by
  intro a seen
  obtain ⟨on,fail⟩ := Finset.mem_filter.mp seen
  exact Finset.mem_filter.mpr ⟨on,Bool.eq_false_iff.mpr (fun yes =>
    Bool.false_ne_true (fail.symm.trans ((CNF.eval_eq_true_iff ..).mp yes c hc)))⟩

private theorem apart_finite {s : Finset Nat} {F : Equations} {c d : Row} (base : Covered s F)
    (usesC : Covered s (deny c)) (usesD : Covered s (deny d)) :
    Disjoint (bad s F c) (bad s F d) ↔ Apart F c d := by
  classical
  constructor
  · intro h a on hc hd
    have seen (r : Row) (uses : Covered s (deny r)) (fail : r.eval a = false) :
        (fun v : ↥s => a v) ∈ bad s F r := by
      rw [DenialRank.bad_eq_worlds,read_world (covered_append uses base),holds_append,deny_exact]
      exact ⟨fail,on⟩
    exact Finset.disjoint_left.mp h (seen c usesC hc) (seen d usesD hd)
  · intro h
    apply Finset.disjoint_left.mpr
    intro a hc hd
    obtain ⟨on,left⟩ := Finset.mem_filter.mp hc
    exact h _ (mem_worlds.mp on) left (Finset.mem_filter.mp hd).2

private theorem card_characterization {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat} (pos : 0 < m)
    (unit : ∀ c ∈ f, m * (bad s F c).card = (worlds s F).card) :
    m * (rejected s F f).card ≤ f.length * (worlds s F).card ∧
    (m * (rejected s F f).card = f.length * (worlds s F).card ↔
      f.Pairwise (fun c d => Disjoint (bad s F c) (bad s F d))) := by
  classical
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    obtain ⟨bound,exactly⟩ := ih (fun d hd => unit d (List.mem_cons_of_mem _ hd))
    have head := unit c List.mem_cons_self
    have sum := congrArg (m * ·) (Finset.card_union_add_card_inter (bad s F c) (rejected s F cs))
    rw [Nat.mul_add,Nat.mul_add,head] at sum
    change m * (bad s F c ∪ rejected s F cs).card + m * (bad s F c ∩ rejected s F cs).card =
      (worlds s F).card + m * (rejected s F cs).card at sum
    rw [DenialRank.rejected_cons,List.length_cons,Nat.succ_mul cs.length]
    refine ⟨by omega,?_⟩
    constructor
    · intro tight
      have tailEq : m * (rejected s F cs).card = cs.length * (worlds s F).card := by omega
      have gap : m * (bad s F c ∩ rejected s F cs).card = 0 := by omega
      have separated : Disjoint (bad s F c) (rejected s F cs) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp gap).resolve_left pos.ne'))
      exact List.pairwise_cons.mpr ⟨fun _ hd => separated.mono_right (bad_subset hd),exactly.mp tailEq⟩
    · intro h
      obtain ⟨cross,parts⟩ := List.pairwise_cons.mp h
      have together : Disjoint (bad s F c) (rejected s F cs) := by
        apply Finset.disjoint_left.mpr
        intro a one tail
        obtain ⟨on,fail⟩ := Finset.mem_filter.mp tail
        have someRow : ∃ d ∈ cs, d.eval (extend s a) = false := by
          by_contra missing
          have full := (CNF.eval_eq_true_iff ..).mpr fun d hd =>
            Bool.eq_true_of_not_eq_false (fun no => missing ⟨d,hd,no⟩)
          exact Bool.false_ne_true (fail.symm.trans full)
        obtain ⟨d,hd,hw⟩ := someRow
        exact Finset.disjoint_left.mp (cross d hd) one (Finset.mem_filter.mpr ⟨on,hw⟩)
      have gap := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp together)
      rw [gap,Nat.mul_zero,Nat.add_zero,exactly.mpr parts,Nat.add_comm] at sum
      exact sum

theorem uniform_full {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat} (pos : 0 < m) (size : f.length = m)
    (base : Covered s F) (uses : ∀ c ∈ f, Covered s (deny c))
    (unit : ∀ c ∈ f, m * (bad s F c).card = (worlds s F).card) :
    (∀ a : Assignment, F.Holds a → f.eval a = false) ↔ f.Pairwise (Apart F) := by
  classical
  have lift :
      f.Pairwise (fun c d => Disjoint (bad s F c) (bad s F d)) ↔ f.Pairwise (Apart F) := by
    constructor
    · intro h
      apply List.Pairwise.imp_of_mem (l := f) ?_ h
      intro c d hc hd known
      exact (apart_finite base (uses c hc) (uses d hd)).mp known
    · intro h
      apply List.Pairwise.imp_of_mem (l := f) ?_ h
      intro c d hc hd known
      exact (apart_finite base (uses c hc) (uses d hd)).mpr known
  rw [← lift,← (card_characterization pos unit).2,size]
  constructor
  · intro full
    have same : rejected s F f = worlds s F := by
      ext a
      refine ⟨fun h => (Finset.mem_filter.mp h).1,fun h => ?_⟩
      exact Finset.mem_filter.mpr ⟨h,full _ (mem_worlds.mp h)⟩
    rw [same]
  · intro count a on
    have equal := Nat.eq_of_mul_eq_mul_left pos count
    have same : rejected s F f = worlds s F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) equal.ge
    have member : (fun v : ↥s => a v) ∈ rejected s F f := same.symm ▸ (read_world base a).mpr on
    have falseHere := (Finset.mem_filter.mp member).2
    rwa [SmallCoverage.scope_eval (s := s) uses a] at falseHere

def Crosses (F : Equations) (e : Eqn) (c : Row) : Prop :=
  XORSAT.Satisfiable (e :: (deny c ++ F)) ∧ XORSAT.Satisfiable (AffineWidthTwo.negate e :: (deny c ++ F))

theorem crosses_sides {F : Equations} {e : Eqn} {c : Row} (h : Crosses F e c) :
    XORSAT.Satisfiable (e::F) ∧ XORSAT.Satisfiable (AffineWidthTwo.negate e::F) := by
  have weaken (r : Eqn) : XORSAT.Satisfiable (r::(deny c ++ F)) → XORSAT.Satisfiable (r::F) := by
    rintro ⟨a,old⟩
    obtain ⟨value,on⟩ := (holds_cons ..).mp old
    exact ⟨a,(holds_cons ..).mpr ⟨value,((holds_append ..).mp on).2⟩⟩
  exact ⟨weaken e h.1,weaken (AffineWidthTwo.negate e) h.2⟩

private theorem negate_twice (e : Eqn) : AffineWidthTwo.negate (AffineWidthTwo.negate e) = e := by
  cases e with | mk vs b => cases b <;> rfl

private theorem clipped_card {s : Finset Nat} {F : Equations} {e : Eqn} {c : Row} {r : Nat}
    (base : Covered s F) (uses : Covered s (deny c)) (names : ∀ v ∈ e.vars, v ∈ s)
    (rank : (AffineRelativeBasis.select F (deny c)).length = r) (cross : Crosses F e c) :
    2^r * (bad s (AffineWidthTwo.negate e::F) c).card = (worlds s (AffineWidthTwo.negate e::F)).card := by
  have clipped : bad s (AffineWidthTwo.negate e::F) c = worlds s (AffineWidthTwo.negate e :: (deny c ++ F)) := by
    classical
    rw [DenialRank.bad_eq_worlds]
    ext a
    simp only [mem_worlds,holds_append,holds_cons]
    tauto
  have ⟨inside,outside⟩ := crosses_sides cross
  have half : 2 * (worlds s (AffineWidthTwo.negate e::F)).card = (worlds s F).card :=
    affine_half base names outside (by simpa [negate_twice] using inside)
  have localHalf := affine_half (covered_append uses base) (e := AffineWidthTwo.negate e) names cross.2
    (by simpa [negate_twice] using cross.1)
  obtain ⟨a,model⟩ := cross.1
  have whole := rank_volume base uses ⟨a,((holds_cons ..).mp model).2⟩
  rw [rank,← localHalf,← half,← clipped,Nat.mul_left_comm] at whole
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) whole

/-- At the minimum count for all-crossing denials, exact implication is pairwise disjointness on the violating half. -/
theorem crossing_cover {F : Equations} {f : CNF Nat} {e : Eqn} {r : Nat}
    (size : f.length = 2^r) (ranks : ∀ c ∈ f, (AffineRelativeBasis.select F (deny c)).length = r)
    (cross : ∀ c ∈ f, Crosses F e c) :
    Entails F f e ↔ f.Pairwise (Apart (AffineWidthTwo.negate e::F)) := by
  let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
  obtain ⟨base,names,uses⟩ := DenialRank.scope F f e
  have same : (∀ a : Assignment, AffineSystem.Holds (AffineWidthTwo.negate e::F) a → f.eval a = false) ↔
      Entails F f e := by
    refine ⟨fun law a on yes => ?_,fun law a on => ?_⟩
    · by_contra missing
      have no := law a ((holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr missing,on⟩)
      exact Bool.false_ne_true (no.symm.trans yes)
    · obtain ⟨ne,base⟩ := (holds_cons ..).mp on
      exact Bool.eq_false_iff.mpr (fun yes => (AffineWidthTwo.negate_exact ..).mp ne (law a base yes))
  exact same.symm.trans (uniform_full (s := s) (m := 2^r) (by positivity) size
    (covered_prepend (e := AffineWidthTwo.negate e) base names) uses
    (fun c hc => clipped_card base (uses c hc) names (ranks c hc) (cross c hc)))

theorem live_overlap_required {F : Equations} {f : CNF Nat} {e : Eqn} {r : Nat}
    (size : f.length = 2^r) (ranks : ∀ c ∈ f, (AffineRelativeBasis.select F (deny c)).length = r)
    (cross : ∀ c ∈ f, Crosses F e c) (sat : AffineClauseVolume.Satisfiable (F,f)) :
    ¬ f.Pairwise (Apart F) := by
  let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
  obtain ⟨base,_,uses⟩ := DenialRank.scope F f e
  have weight (c : Row) (hc : c ∈ f) : 2^r * (bad s F c).card = (worlds s F).card := by
    obtain ⟨a,model⟩ := (cross c hc).1
    rw [DenialRank.bad_eq_worlds,← ranks c hc]
    exact rank_volume base (uses c hc) ⟨a,((holds_cons ..).mp model).2⟩
  intro separated
  obtain ⟨a,on,yes⟩ := sat
  have known := (uniform_full (m := 2^r) (by positivity) size base uses weight).mpr separated a on
  exact Bool.false_ne_true (known.symm.trans yes)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing
