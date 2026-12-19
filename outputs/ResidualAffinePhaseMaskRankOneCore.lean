import ResidualAffinePhaseMaskRankOneClosure

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure

open Cslib.Logic.PL
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)

def Entails (F G : Equations) : Prop := ∀ a : Assignment, F.Holds a → G.Holds a

def MixClosed (F : Equations) (c : Row) : Prop :=
  ∀ x y z : Assignment, F.Holds x → F.Holds y → F.Holds z →
    c.eval x = true → c.eval y = true → c.eval z = true →
      c.eval (fun v => x v + y v + z v) = true

theorem local_iff_mixClosed (F : Equations) (c : Row) : Local F c ↔ MixClosed F c := by
  classical
  constructor
  · rintro ⟨e,law⟩ x y z hx hy hz cx cy cz
    have full (a : Assignment) (ha : F.Holds a) (yes : c.eval a = true) :
        AffineSystem.Holds ([e] : Equations) a :=
      fun _ found => (List.mem_singleton.mp found).symm ▸ (law a ha).mpr yes
    exact (law _ (AffineWidthTwo.mix3 hx hy hz)).mp
      (AffineWidthTwo.mix3 (full x hx cx) (full y hy cy) (full z hz cz) e List.mem_cons_self)
  · intro closed
    by_cases someModel : ∃ b : Assignment, F.Holds b ∧ c.eval b = true
    · obtain ⟨b,hb,yes⟩ := someModel
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
      by_cases entails : ∀ a : Assignment, F.Holds a → c.eval a = true → a l.1 = l.2
      · refine ⟨AffineClauseLearning.pin l,fun a ha => ?_⟩
        rw [AffineClauseVolume.pin_holds,Clause.eval_eq_true_iff]
        exact ⟨fun bit => ⟨l,hl,bit⟩,
          fun sats => entails a ha ((Clause.eval_eq_true_iff ..).mpr sats)⟩
      · push Not at entails
        obtain ⟨x,hx,xYes,other⟩ := entails
        refine ⟨⟨[],false⟩,fun a ha => ?_⟩
        have aYes : c.eval a = true := by
          by_cases same : a l.1 = l.2
          · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,same⟩
          · let z (v : Nat) := a v + x v + b v
            have hz : F.Holds z := AffineWidthTwo.mix3 ha hx hb
            have mixBit : z l.1 = l.2 := by
              dsimp only [z]
              rw [value]
              have eq : a l.1 = x l.1 := by
                cases av : a l.1 <;> cases xv : x l.1 <;> cases lv : l.2 <;> simp_all
              rw [eq]
              cases x l.1 <;> cases l.2 <;> rfl
            have zYes := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,mixBit⟩
            have restored : (fun v => z v + x v + b v) = a := by
              funext v
              dsimp only [z]
              cases a v <;> cases x v <;> cases b v <;> rfl
            exact restored ▸ closed z x b hz hx hb zYes xYes yes
        simp [AffineEquation.Holds,Bool.zero_eq_false,aYes]
    · refine ⟨⟨[],true⟩,fun a ha => ?_⟩
      simp only [AffineEquation.Holds,List.map_nil,List.sum_nil,Bool.zero_eq_false,Bool.false_eq_true,false_iff]
      exact fun yes => someModel ⟨a,ha,yes⟩

theorem affine_clause_recognized {F G : Equations} {c : Row}
    (representation : ∀ a : Assignment, F.Holds a → (G.Holds a ↔ c.eval a = true)) :
    (inspect (F,c)).isSome = true := by
  apply inspect_complete
  apply (local_iff_mixClosed F c).mpr
  intro x y z hx hy hz cx cy cz
  exact (representation _ (AffineWidthTwo.mix3 hx hy hz)).mp
    (AffineWidthTwo.mix3 ((representation x hx).mpr cx) ((representation y hy).mpr cy)
      ((representation z hz).mpr cz))

theorem remaining_not_affine (q : Query) {c : Row} (hc : c ∈ (close q).2) :
    ¬ MixClosed (close q).1 c := by
  intro h
  have found := inspect_complete ((local_iff_mixClosed _ _).mpr h)
  rw [(no_change_iff _).mp (close_fixed q) c hc] at found
  cases found

theorem local_mono {F G : Equations} {c : Row} (more : Entails G F) (admissible : Local F c) : Local G c := by
  obtain ⟨e,law⟩ := admissible
  exact ⟨e,fun a h => law a (more a h)⟩

def Stable (q : Query) (G : Equations) : Prop :=
  Entails G q.1 ∧ ∀ c ∈ q.2, Local G c → ∀ a : Assignment, G.Holds a → c.eval a = true

theorem iterate_board (q : Query) (n : Nat) : Entails (step^[n] q).1 q.1 := by
  induction n with
  | zero => exact fun _ ha => ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun a ha => ih a (step_board ha)

theorem iterate_removed (q : Query) (n : Nat) {c : Row} (used : c ∈ q.2)
    (removed : c ∉ (step^[n] q).2) {a : Assignment} (model : (step^[n] q).1.Holds a) :
    c.eval a = true := by
  induction n with
  | zero => exact (removed used).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at removed model
    by_cases pending : c ∈ (step^[n] q).2
    · exact step_removed model pending removed
    · exact ih pending (step_board model)

theorem close_stable (q : Query) : Stable q (close q).1 := by
  refine ⟨iterate_board q _,fun c hc acceptable a model => ?_⟩
  have gone : c ∉ (close q).2 := fun kept => by
    have none := (no_change_iff _).mp (close_fixed q) c kept
    have some := inspect_complete acceptable
    rw [none] at some
    cases some
  exact iterate_removed q _ hc gone model

private theorem stable_step {q t : Query} {G : Equations}
    (stable : Stable q G) (subset : t.2 ⊆ q.2) (haveOld : Entails G t.1) :
    Entails G (step t).1 := by
  intro a ha
  have board := haveOld a ha
  apply (holds_append ..).mpr
  refine ⟨fun e he => ?_,board⟩
  obtain ⟨c,hc,converted⟩ := extracted_mem.mp he
  have admissible : Local t.1 c := ⟨e,fun _ h => inspect_exact converted h⟩
  have yes := stable.2 c (subset hc) (local_mono haveOld admissible) a ha
  exact (inspect_exact converted board).mpr yes

theorem stable_entails_close {q : Query} {G : Equations} (stable : Stable q G) :
    Entails G (close q).1 := by
  have through (n : Nat) : Entails G (step^[n] q).1 := by
    induction n with
    | zero => exact stable.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact stable_step stable (iterate_scope q n).2.1.subset ih
  exact through _

theorem close_core_iff {q r : Query}
    (sameBoard : ∀ a : Assignment, q.1.Holds a ↔ r.1.Holds a)
    (sameClauses : ∀ c : Row, c ∈ q.2 ↔ c ∈ r.2) (a : Assignment) :
    (close q).1.Holds a ↔ (close r).1.Holds a := by
  have qStable : Stable r (close q).1 := by
    obtain ⟨base,clauses⟩ := close_stable q
    exact ⟨fun v hv => (sameBoard v).mp (base v hv),
      fun c hc => clauses c ((sameClauses c).mpr hc)⟩
  have rStable : Stable q (close r).1 := by
    obtain ⟨base,clauses⟩ := close_stable r
    exact ⟨fun v hv => (sameBoard v).mpr (base v hv),
      fun c hc => clauses c ((sameClauses c).mp hc)⟩
  exact ⟨stable_entails_close qStable a,stable_entails_close rStable a⟩

theorem close_entails_unit_core (q : Query) : Entails (close q).1 (AffineUnitPropagation.normalize q).1 := by
  have stable := close_stable q
  have through (n : Nat) : Entails (close q).1 (AffineUnitPropagation.step^[n] q).1 := by
    induction n with
    | zero => exact stable.1
    | succ n ih =>
      let t := AffineUnitPropagation.step^[n] q
      rw [Function.iterate_succ_apply']
      intro a ha
      have board := ih a ha
      apply (holds_append ..).mpr
      refine ⟨fun e used => ?_,board⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
      obtain ⟨kept,ready⟩ := List.mem_filter.mp hc
      have size := decide_eq_true_eq.mp ready
      have witness (v : Assignment) (valid : t.1.Holds v) :
          (AffineCollectiveFusion.asEquation (AffineCollectiveFusion.active (t.1,c))).Holds v ↔ c.eval v = true := by
        rw [AffineCollectiveFusion.asEquation_exact size,AffineCollectiveFusion.active_exact valid]
      have this := (AffineUnitPropagation.iterate_scope q n).2.1.subset kept
      exact (witness a board).mpr
        (stable.2 c this (local_mono ih ⟨_,witness⟩) a ha)
  exact through _

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure
