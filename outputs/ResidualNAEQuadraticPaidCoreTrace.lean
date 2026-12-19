import ResidualNAEQuadraticParityCoreStep

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore

open Cslib.Logic.PL Cslib.Complexity
open ParityCore (Pin Capacities Account tick initial core pay cost badPin)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 2000000

abbrev Ticket := Nat × Pins
abbrev Trail := List Ticket
abbrev Recorded := Account × Trail

def quote (cs : Capacities) : Option Ticket :=
  let ps := cs.map Prod.fst
  if XORSAT.solve (equations ps) then none else
    let found := core ps
    some (pay cs found,found)

def post (s : Account) (t : Ticket) : Account := (s.1+t.1,ParityCore.reduce s.2 t.2 t.1)

def next (s : Recorded) : Recorded :=
  match quote s.1.2 with
  | none => s
  | some t => (post s.1 t,t::s.2)

def record (cs : Capacities) : Recorded := next^[cs.length] ((0,cs),[])

theorem quote_data {cs : Capacities} {t : Ticket} (h : quote cs = some t) :
    t.2 = core (cs.map Prod.fst) ∧ t.1 = pay cs t.2 ∧
      XORSAT.solve (equations t.2) = false := by
  cases check : XORSAT.solve (equations (cs.map Prod.fst)) with
  | true => simp [quote,check] at h
  | false =>
    have eq : (pay cs (core (cs.map Prod.fst)),core (cs.map Prod.fst)) = t :=
      Option.some.inj (by simpa only [quote,check,Bool.false_eq_true,ite_false] using h)
    rw [← eq]
    exact ⟨rfl,rfl,ParityCore.core_inconsistent check⟩

theorem next_account (s : Recorded) : (next s).1 = tick s.1 := by
  cases check : XORSAT.solve (equations (s.1.2.map Prod.fst)) <;> simp [next,quote,post,tick,check]

theorem iterate_account (i : Nat) (s : Recorded) : (next^[i] s).1 = tick^[i] s.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',next_account,ih]

theorem record_account (cs : Capacities) : (record cs).1 = ParityCore.assess cs :=
  iterate_account cs.length _

def TwoBad (a : Nat → Bool) (ps : Pins) : Prop :=
  ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ badPin a p = true ∧ badPin a q = true

private theorem double_charge (a : Nat → Bool) (s : Account) {t : Ticket}
    (chosen : quote s.2 = some t) (twice : TwoBad a t.2) :
    t.1 + (post s t).1 + cost (badPin a) (post s t).2 ≤ s.1+cost (badPin a) s.2 := by
  obtain ⟨shape,price,unsat⟩ := quote_data chosen
  have sub : t.2 ⊆ s.2.map Prod.fst := by rw [shape]; exact ParityCore.core_subset _
  obtain ⟨p,hp,q,hq,apart,wrongP,wrongQ⟩ := twice
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sub hp)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub hq)
  let misses := s.2.filter (fun r => t.2.contains r.1 && badPin a r.1)
  have diff : r ≠ u := fun h => apart (congrArg Prod.fst h)
  have first : r ∈ misses :=
    List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hp,wrongP⟩⟩
  have second : u ∈ misses :=
    List.mem_filter.mpr ⟨hu,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hq,wrongQ⟩⟩
  have two : 2 ≤ misses.length := by
    have inside : [r,u] ⊆ misses := by
      intro v hv
      rcases (show v = r ∨ v = u by simpa using hv) with rfl | rfl
      · exact first
      · exact second
    exact ((show [r,u].Nodup by simp [diff]).subperm inside).length_le
  have charged := ParityCore.pay_identity (badPin a) sub unsat
  rw [← price] at charged
  change cost (badPin a) s.2 = cost (badPin a) (ParityCore.reduce s.2 t.2 t.1) + t.1*misses.length at charged
  have le := Nat.mul_le_mul_left t.1 two
  change t.1 + (s.1+t.1) + cost (badPin a) (ParityCore.reduce s.2 t.2 t.1) ≤ s.1+cost (badPin a) s.2
  omega

theorem record_ticket_bound (a : Nat → Bool) (cs : Capacities) {t : Ticket}
    (used : t ∈ (record cs).2) (twice : TwoBad a t.2) :
    t.1+(record cs).1.1+cost (badPin a) (record cs).1.2 ≤ cost (badPin a) cs := by
  let start : Recorded := ((0,cs),[])
  have global (i : Nat) :
      (next^[i] start).1.1+cost (badPin a) (next^[i] start).1.2 ≤ cost (badPin a) cs := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [Function.iterate_succ_apply',next_account]
      exact (ParityCore.tick_bound a _).trans ih
  have through (i : Nat) (h : t ∈ (next^[i] start).2) :
      t.1+(next^[i] start).1.1+cost (badPin a) (next^[i] start).1.2 ≤ cost (badPin a) cs := by
    induction i with
    | zero => cases h
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at h ⊢
      let s := next^[i] start
      change t ∈ (next s).2 at h
      change t.1+(next s).1.1+cost (badPin a) (next s).1.2 ≤ _
      cases eq : quote s.1.2 with
      | none =>
        have stay : next s = s := by simp [next,eq]
        rw [stay] at h ⊢
        exact ih h
      | some u =>
        have move : next s = (post s.1 u,u::s.2) := by simp [next,eq]
        rw [move] at h
        rcases List.mem_cons.mp h with rfl | old
        · rw [move]
          exact (double_charge a s.1 eq twice).trans (global i)
        · have earlier := ih old
          have bound := ParityCore.tick_bound a s.1
          rw [← next_account s,move] at bound
          rw [move]
          change t.1+s.1.1+cost (badPin a) s.1.2 ≤ _ at earlier
          change (post s.1 u).1+cost (badPin a) (post s.1 u).2 ≤
            s.1.1+cost (badPin a) s.1.2 at bound
          change t.1+(post s.1 u).1+cost (badPin a) (post s.1 u).2 ≤ _
          omega
  exact through cs.length used

private theorem account_pins (i : Nat) (cs : Capacities) :
    (tick^[i] (0,cs)).2.map Prod.fst ⊆ cs.map Prod.fst := by
  induction i with
  | zero => exact List.Subset.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hr => ih (ParityCore.tick_pins_subset _ hr)

theorem record_ticket_data (cs : Capacities) {t : Ticket} (used : t ∈ (record cs).2) :
    t.2 ⊆ cs.map Prod.fst ∧ XORSAT.solve (equations t.2) = false := by
  let start : Recorded := ((0,cs),[])
  have claim (i : Nat) (h : t ∈ (next^[i] start).2) :
      t.2 ⊆ cs.map Prod.fst ∧ XORSAT.solve (equations t.2) = false := by
    induction i with
    | zero => cases h
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at h
      let s := next^[i] start
      change t ∈ (next s).2 at h
      cases eq : quote s.1.2 with
      | none =>
        have stay : next s = s := by simp [next,eq]
        rw [stay] at h
        exact ih h
      | some u =>
        have move : next s = (post s.1 u,u::s.2) := by simp [next,eq]
        rw [move] at h
        rcases List.mem_cons.mp h with rfl | old
        · obtain ⟨shape,_,unsat⟩ := quote_data eq
          have sub : s.1.2.map Prod.fst ⊆ cs.map Prod.fst := by
            have proj : s.1 = tick^[i] (0,cs) := iterate_account i start
            rw [proj]
            exact account_pins i cs
          rw [shape]
          exact ⟨fun p hp => sub (ParityCore.core_subset _ hp),by rwa [← shape]⟩
        · exact ih old
  exact claim cs.length used

def tight (s : Int) (ts : Trail) : Trail := ts.filter (fun t => decide (s < (t.1 : Int)))

theorem original_model_unique {e : Energy} {a : Nat → Bool} {t : Ticket}
    (feasible : energyCost a e.2 ≤ (e.1 : ℚ))
    (used : t ∈ tight (ParityCore.remainingSlack e (ParityCore.account e)) (record (initial e.2)).2) :
    ∃ p ∈ t.2, badPin a p = true ∧ ∀ q ∈ t.2, q ≠ p → badPin a q = false := by
  obtain ⟨onTrail,large⟩ := List.mem_filter.mp used
  obtain ⟨_,unsat⟩ := record_ticket_data (initial e.2) onTrail
  obtain ⟨p,hp,wrong⟩ := ParityCore.bad_in_core a unsat
  refine ⟨p,hp,wrong,?_⟩
  intro q hq diff
  cases check : badPin a q
  · rfl
  · have tooMuch := record_ticket_bound a (initial e.2) onTrail ⟨p,hp,q,hq,Ne.symm diff,wrong,check⟩
    rw [record_account,ParityCore.start_cost] at tooMuch
    have excess : ParityCore.remainingSlack e (ParityCore.account e) < (t.1 : Int) := of_decide_eq_true large
    rw [← Iteration.evalInteger_exact] at feasible
    have enough : Iteration.evalInteger e.2 a ≤ e.1 := by exact_mod_cast feasible
    rw [Budget.score_decomposition] at enough
    unfold ParityCore.account ParityCore.remainingSlack at excess
    omega

#print axioms record_account
#print axioms record_ticket_bound
#print axioms record_ticket_data
#print axioms original_model_unique

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore
