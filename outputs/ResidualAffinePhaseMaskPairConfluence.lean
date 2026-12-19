import ResidualAffinePhaseMaskPairClosure

/-! Absorption order does not change the affine model set or residual clause membership. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)

/-- Each removed clause is already enforced by the stronger affine background. -/
def Refines (q r : Query) : Prop :=
  (∀ a : Assignment, r.1.Holds a → q.1.Holds a) ∧
  ∀ c ∈ q.2, c ∈ r.2 ∨ ∀ a : Assignment, r.1.Holds a → c.eval a = true

private theorem refines_refl (q : Query) : Refines q q := ⟨fun _ h => h,fun _ h => Or.inl h⟩

theorem Refines.trans {p q r : Query} (pq : Refines p q) (qr : Refines q r) : Refines p r := by
  refine ⟨fun a h => pq.1 a (qr.1 a h),fun c hc => ?_⟩
  rcases pq.2 c hc with stays | holds
  · exact qr.2 c stays
  · exact Or.inr fun a h => holds a (qr.1 a h)

/-- This relation permits every valid one- or two-clause rewrite, with any exact equation. -/
inductive Move : Query → Query → Prop
  | idle (q : Query) : Move q q
  | singles (q : Query) : Move q (RankOneClosure.step q)
  | pair (q : Query) (h : Hit) (left : h.1.1 ∈ q.2) (right : h.1.2 ∈ q.2)
      (law : ∀ a : Assignment, q.1.Holds a → (h.2.Holds a ↔ h.1.1.eval a = true ∧ h.1.2.eval a = true)) :
      Move q (insert q h)

inductive Reach : Query → Query → Prop
  | refl (q : Query) : Reach q q
  | extend {p q r : Query} : Reach p q → Move q r → Reach p r

theorem Move.refines {q r : Query} (moves : Move q r) : Refines q r := by
  induction moves with
  | idle => exact refines_refl _
  | singles =>
    refine ⟨fun _ assess => RankOneClosure.step_board assess,fun c hc => ?_⟩
    by_cases stays : c ∈ (RankOneClosure.step q).2
    · exact Or.inl stays
    · exact Or.inr fun _ h => RankOneClosure.step_removed h hc stays
  | pair h left right law =>
    refine ⟨fun a fact => ((holds_cons h.2 q.1 a).mp fact).2,fun c hc => ?_⟩
    by_cases eqL : c = h.1.1
    · subst c
      exact Or.inr fun a board => by
        obtain ⟨added,old⟩ := (holds_cons h.2 q.1 a).mp board
        exact ((law a old).mp added).1
    by_cases eqR : c = h.1.2
    · subst c
      exact Or.inr fun a board => by
        obtain ⟨added,old⟩ := (holds_cons h.2 q.1 a).mp board
        exact ((law a old).mp added).2
    · exact Or.inl (List.mem_filter.mpr ⟨hc,by simp [eqL,eqR]⟩)

theorem Reach.refines {q r : Query} (trace : Reach q r) : Refines q r := by
  induction trace with
  | refl => exact refines_refl _
  | extend _ moves ih => exact Refines.trans ih moves.refines

private theorem blocked_single {t : Query} {c : Row} (closed : Fixed t) (stays : c ∈ t.2)
    (localLaw : RankOneClosure.Local t.1 c) : False := by
  have found := RankOneClosure.inspect_complete localLaw
  simp [closed.1 c stays] at found

private theorem blocked_pair {t : Query} {h : Hit} (closed : Fixed t)
    (left : h.1.1 ∈ t.2) (right : h.1.2 ∈ t.2)
    (law : ∀ a : Assignment, t.1.Holds a → (h.2.Holds a ↔ h.1.1.eval a = true ∧ h.1.2.eval a = true)) : False := by
  have found := inspect_complete (G := [h.2]) (closed.1 _ left) (closed.1 _ right) (by
    intro a board
    simpa only [AffineSystem.Holds,List.forall_mem_singleton] using law a board)
  have no := closed.2 _ left _ right
  rw [no] at found
  cases found

theorem Move.fixed_refines {q r t : Query} (moves : Move q r) (closed : Fixed t)
    (target : Refines q t) : Refines r t := by
  induction moves with
  | idle => exact target
  | singles =>
    refine ⟨fun a ht => (holds_append ..).mpr ⟨?_,target.1 a ht⟩,
      fun c hc => target.2 c (RankOneClosure.pending_mem.mp hc).1⟩
    intro e he
    obtain ⟨c,hc,got⟩ := RankOneClosure.extracted_mem.mp he
    have law (b : Assignment) (hb : t.1.Holds b) : e.Holds b ↔ c.eval b = true :=
      RankOneClosure.inspect_exact got (target.1 b hb)
    rcases target.2 c hc with stays | forced
    · exact (blocked_single closed stays ⟨e,law⟩).elim
    · exact (law a ht).mpr (forced a ht)
  | pair h left right law =>
    have localLaw (a : Assignment) (ht : t.1.Holds a) :
        h.2.Holds a ↔ h.1.1.eval a = true ∧ h.1.2.eval a = true := law a (target.1 a ht)
    refine ⟨fun a ht => (holds_cons h.2 q.1 a).mpr ⟨?_,target.1 a ht⟩,
      fun c hc => target.2 c (List.mem_filter.mp hc).1⟩
    rcases target.2 _ left with staysL | forcedL
    · rcases target.2 _ right with staysR | forcedR
      · exact (blocked_pair closed staysL staysR localLaw).elim
      · have eq (b : Assignment) (hb : t.1.Holds b) : h.2.Holds b ↔ h.1.1.eval b = true :=
          (localLaw b hb).trans (and_iff_left (forcedR b hb))
        exact (blocked_single closed staysL ⟨h.2,eq⟩).elim
    · rcases target.2 _ right with staysR | forcedR
      · have eq (b : Assignment) (hb : t.1.Holds b) : h.2.Holds b ↔ h.1.2.eval b = true :=
          (localLaw b hb).trans (and_iff_right (forcedL b hb))
        exact (blocked_single closed staysR ⟨h.2,eq⟩).elim
      · exact (localLaw a ht).mpr ⟨forcedL a ht,forcedR a ht⟩

theorem Reach.fixed_refines {q r t : Query} (trace : Reach q r) (closed : Fixed t)
    (target : Refines q t) : Refines r t := by
  induction trace with
  | refl => exact target
  | extend _ moves ih => exact moves.fixed_refines closed ih

theorem step_move (q : Query) : Move q (step q) := by
  cases hit : advance q with
  | none => simpa [step,hit] using Move.idle q
  | some r =>
    rcases advance_cases hit with ⟨rfl,_⟩ | ⟨h,found,rfl⟩
    · simpa [step,hit] using Move.singles q
    · obtain ⟨left,right,law⟩ := select_spec found
      simpa [step,hit] using Move.pair q h left right (fun _ => inspect_exact law)

theorem rounds_reach (q : Query) (i : Nat) : Reach q (step^[i] q) := by
  induction i with
  | zero => exact .refl q
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact .extend ih (step_move _)

theorem close_reach (q : Query) : Reach q (close q) := by
  rw [close,(tick_rounds q _).1]
  exact rounds_reach q _

theorem close_least {q t : Query} (closed : Fixed t) (above : Refines q t) : Refines (close q) t :=
  (close_reach q).fixed_refines closed above

private theorem residual_inclusion {p r : Query} (closed : Fixed p) (forward : Refines p r)
    (backward : Refines r p) : p.2 ⊆ r.2 := by
  intro c hc
  rcases forward.2 c hc with stays | forced
  · exact stays
  · exfalso
    apply blocked_single closed hc
    refine ⟨⟨[],false⟩,fun a ha => ?_⟩
    simp [AffineEquation.Holds,Bool.zero_eq_false,forced a (backward.1 a ha)]

/-- Any fully saturated trace from the same input agrees on the board's models and residual clause membership. -/
theorem terminal_confluence {q p r : Query} (left : Reach q p) (right : Reach q r)
    (closedP : Fixed p) (closedR : Fixed r) :
    (∀ a : Assignment, p.1.Holds a ↔ r.1.Holds a) ∧ (∀ c : Row, c ∈ p.2 ↔ c ∈ r.2) := by
  have forward := left.fixed_refines closedR right.refines
  have backward := right.fixed_refines closedP left.refines
  exact ⟨fun a => ⟨backward.1 a,forward.1 a⟩,
    fun _ => ⟨fun hc => residual_inclusion closedP forward backward hc,
      fun hc => residual_inclusion closedR backward forward hc⟩⟩

/-- The three implications in a directed triangle have affine models as a group. -/
def triangle : Query := ([],[[(1,false),(2,true)],[(2,false),(3,true)],[(3,false),(1,true)]])

theorem triangle_fixed : Fixed triangle :=
  (advance_none triangle).mp (by decide +kernel)

theorem triangle_affine (a : Assignment) :
    AffineUnitPropagation.Holds triangle a ↔
      AffineSystem.Holds ([(⟨[1,2],false⟩ : Eqn),⟨[2,3],false⟩] : Equations) a := by
  cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₃ : a 3 <;>
    simp [triangle,AffineUnitPropagation.Holds,AffineSystem.Holds,AffineEquation.Holds,
      CNF.eval_cons,Clause.eval_cons,Literal.eval,h₁,h₂,h₃,Bool.add_eq_xor]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf.Saturation
