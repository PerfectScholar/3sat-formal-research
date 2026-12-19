import ResidualAffineDenialOrbitPairClosure

/-! An affine comparison system survives local pair inference if every pair gives it back all of its affine consequences. -/

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf (holds_cons)
open PeriodQuotient (Good)

namespace AffineComparison

set_option maxHeartbeats 650000

def CoversSingles (Q : Equations) (ts : List Table) : Prop :=
  ∀ t ∈ ts, ∀ R : Equations,
    (∀ a, Q.Holds a → signature t.1 a ∉ t.2 → R.Holds a) →
    ∀ a, Q.Holds a → R.Holds a

private theorem advance_respects {Q : Equations} {s : Feedback.Board} {ns : List Nat}
    (distinct : ns.Nodup) (shape : ∀ t ∈ s.2, Good t) (scope : ∀ t ∈ s.2, Covered ns.toFinset t.1)
    (singles : CoversSingles Q s.2) (prior : ∀ a, Q.Holds a → s.1.Holds a) :
    ∀ a, Q.Holds a → (Feedback.advance ns s).1.Holds a := by
  intro a on
  have allScope : Covered ns.toFinset (Feedback.learnedRows (Feedback.memo s)) := by
    intro e he v hv
    obtain ⟨R,hr,used⟩ := List.mem_flatten.mp he
    obtain ⟨note,hn,hit⟩ := List.mem_filterMap.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
    exact learn_scope (scope t ht) hit e used v hv
  change (s.1 ++ Feedback.canonical ns (Feedback.learnedRows (Feedback.memo s))).Holds a
  refine (holds_append ..).mpr ⟨prior a on,(Feedback.canonical_exact distinct allScope a).mpr ?_⟩
  intro e he
  obtain ⟨R,hr,used⟩ := List.mem_flatten.mp he
  obtain ⟨note,hn,hit⟩ := List.mem_filterMap.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
  refine singles t ht R (fun z inQ clear => ?_) a on e used
  have fit : (CollectiveCover.conditioned (Feedback.bare s.1)).Holds z := by simpa using prior z inQ
  exact (learn_exact (p := Feedback.bare s.1) rfl (shape t ht) fit hit).mpr clear

private theorem tick_respects {Q : Equations} {p : Feedback.Input} {s : Feedback.State}
    (inv : Partial.Invariant p s) (shape : ∀ t ∈ p.2, Good t)
    (singles : CoversSingles Q p.2) (prior : ∀ a, Q.Holds a → s.2.1.Holds a) :
    ∀ a, Q.Holds a → (Partial.tick (Feedback.names p) s).2.1.Holds a := by
  have goods : ∀ t ∈ s.2.2, Good t := fun t ht => shape t (inv.1.subset ht)
  have scopes : ∀ t ∈ s.2.2, Covered (Feedback.names p).toFinset t.1 :=
    fun _ ht => Feedback.names_chart (inv.1.subset ht)
  have localSingles : CoversSingles Q s.2.2 :=
    fun t ht => singles t (inv.1.subset ht)
  intro a on
  unfold Partial.tick
  split
  · exact prior a on
  · unfold Partial.step
    split
    · dsimp only []
      split
      · exact advance_respects (XORSAT.nodup_labels _) goods scopes localSingles prior a on
      · cases hit : Partial.firstNew (Feedback.names p) s.2 with
        | none => simpa only [hit,Option.map_none,Option.elim_none] using prior a on
        | some e =>
          simp only [Option.map_some,Option.elim_some]
          apply (holds_cons ..).mpr
          refine ⟨?_,prior a on⟩
          obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some hit
          have used := List.mem_of_find?_eq_some found
          let R := Feedback.canonical (Feedback.names p) (Partial.necessary (Feedback.bare s.2.1,t))
          refine localSingles t ht R (fun z inQ clear => ?_) a on e used
          have fit : (CollectiveCover.conditioned (Feedback.bare s.2.1)).Holds z := by simpa using prior z inQ
          have rows := Partial.necessary_sound (p := Feedback.bare s.2.1) rfl (goods t ht) fit clear
          exact (Feedback.canonical_exact (XORSAT.nodup_labels _) (Partial.necessary_scope _ (scopes t ht)) z).mpr rows
    · exact prior a on

theorem partial_cannot_refute {Q : Equations} {p : Feedback.Input}
    (live : XORSAT.Satisfiable Q) (good : ∀ t ∈ p.2, Good t)
    (singles : CoversSingles Q p.2)
    (base : ∀ a, Q.Holds a → (Feedback.origin p).1.Holds a) :
    Partial.run p ≠ some false := by
  have it (n : Nat) :
      let s := (Partial.tick (Feedback.names p))^[n] (Feedback.start p)
      Partial.Invariant p s ∧ ∀ a, Q.Holds a → s.2.1.Holds a := by
    induction n with
    | zero =>
      refine ⟨Partial.start_inv p,fun a h => ?_⟩
      exact (Feedback.canonical_exact (XORSAT.nodup_labels _) (Feedback.names_board p) a).mpr (base a h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨Partial.tick_inv ih.1,tick_respects ih.1 good singles ih.2⟩
  obtain ⟨a,ha⟩ := live
  have pass : XORSAT.solve (Partial.close p).2.1 = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨a,(it (Partial.rounds p)).2 a ha⟩
  unfold Partial.run Feedback.verdict
  simp only [pass,ite_true]
  split <;> simp

#print axioms partial_cannot_refute

def CoversPairs (Q : Equations) (ts : List Table) : Prop :=
  ∀ l ∈ ts, ∀ r ∈ ts, ∀ R : Equations,
    (∀ a, PairHull.Models (Q,(l,r)) a → R.Holds a) →
    ∀ a, Q.Holds a → R.Holds a

theorem CoversPairs.singles {Q : Equations} {ts : List Table} (pairs : CoversPairs Q ts) :
    CoversSingles Q ts := by
  intro t ht R fromSingle
  exact pairs t ht t ht R (fun a model => fromSingle a model.1 model.2.1)

private theorem fresh_respects {Q F : Equations} {ns : List Nat} {ts : List Table} {e : AffineRows.Eqn}
    (distinct : ns.Nodup) (good : ∀ t ∈ ts, Good t) (pairs : CoversPairs Q ts)
    (prior : ∀ a, Q.Holds a → F.Holds a) (hit : PairClosure.firstFresh (ns,ts) F = some e) :
    ∀ a, Q.Holds a → e.Holds a := by
  obtain ⟨l,hl,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨r,hr,offer⟩ := List.exists_of_findSome?_eq_some found
  let req : PairHull.Request := ((F,(l,r)),ns)
  have source : (SparseHull.hull req).find? (fun e => !AffineWidthTwo.implies (F,e)) = some e := by
    unfold PairClosure.offer at offer
    dsimp only [] at offer
    split at offer
    · contradiction
    · exact offer
  have used := List.mem_of_find?_eq_some source
  have shape : PairHull.GoodInput req.1 := ⟨good l hl,good r hr⟩
  rw [SparseHull.hull_eq shape] at used
  intro a h
  have localRows (z : Assignment) (model : PairHull.Models (Q,(l,r)) z) : AffineSystem.Holds [e] z := by
    have on : PairHull.Models req.1 z := ⟨prior z model.1,model.2.1,model.2.2⟩
    exact (holds_cons ..).mpr ⟨PairHull.hull_sound (p := req) shape distinct on e used,by simp [AffineSystem.Holds]⟩
  exact pairs l hl r hr [e] localRows a h e List.mem_cons_self

private theorem pair_close_respects {Q : Equations} {p : Feedback.Input}
    (good : ∀ t ∈ p.2, Good t) (pairs : CoversPairs Q p.2)
    (base : ∀ a, Q.Holds a → (Feedback.origin p).1.Holds a) :
    ∀ a, Q.Holds a → (PairClosure.close p).2.Holds a := by
  have ind (n : Nat) :
      ∀ a, Q.Holds a → (((PairClosure.tick (PairClosure.program p))^[n]) (PairClosure.start p)).2.Holds a := by
    induction n with
    | zero =>
      intro a h
      exact (Feedback.canonical_exact (XORSAT.nodup_labels _) (Feedback.names_board p) a).mpr (base a h)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let s := ((PairClosure.tick (PairClosure.program p))^[n]) (PairClosure.start p)
      change ∀ a, Q.Holds a → (PairClosure.tick (PairClosure.program p) s).2.Holds a
      intro a h
      unfold PairClosure.tick
      split
      · exact ih a h
      · cases got : PairClosure.firstFresh (PairClosure.program p) s.2 with
        | none => exact ih a h
        | some e =>
          apply (holds_cons ..).mpr
          exact ⟨fresh_respects (ns := Feedback.names p) (XORSAT.nodup_labels _) good pairs ih got a h,ih a h⟩
  exact ind (PairClosure.fuel p)

attribute [local irreducible] Partial.run PairClosure.close in
theorem pair_cannot_refute {Q : Equations} {p : Feedback.Input}
    (live : XORSAT.Satisfiable Q) (good : ∀ t ∈ p.2, Good t) (pairs : CoversPairs Q p.2)
    (base : ∀ a, Q.Holds a → (Feedback.origin p).1.Holds a) :
    PairClosure.refutes p = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  change (Partial.run (PairClosure.reduced p) == some false) = true at hit
  have done : Partial.run (PairClosure.reduced p) = some false := beq_iff_eq.mp hit
  have origin : ∀ a, Q.Holds a → (Feedback.origin (PairClosure.reduced p)).1.Holds a := by
    intro a on
    change (CollectiveCover.conditioned (Feedback.bare (PairClosure.close p).2)).Holds a
    rw [PairHull.bare_conditioned]
    exact pair_close_respects good pairs base a on
  exact partial_cannot_refute (p := PairClosure.reduced p) live good pairs.singles origin done

#print axioms pair_cannot_refute

def Vacuous (Q : Equations) (t : Table) : Prop :=
  ∀ a, Q.Holds a → signature t.1 a ∉ t.2

theorem pair_span_of_free_names {Q : Equations} {l r : Table}
    (left : Vacuous Q l ∨ 2 ≤ (PairEscape.available Q l).length)
    (right : Vacuous Q r ∨ 2 ≤ (PairEscape.available Q r).length)
    (separate : l ≠ r → ¬ Vacuous Q l → ¬ Vacuous Q r →
      3 ≤ ((PairEscape.available Q l) ++ (PairEscape.available Q r)).dedup.length)
    (R : Equations) (consequence : ∀ a, PairHull.Models (Q,(l,r)) a → R.Holds a) :
    ∀ a, Q.Holds a → R.Holds a := by
  classical
  by_cases allLeft : Vacuous Q l
  · rcases right with allRight | freeRight
    · exact fun a base => consequence a ⟨base,allLeft a base,allRight a base⟩
    · exact (PairEscape.shared_choice_exact freeRight R).mp
        (fun a fit => consequence a ⟨fit.1,allLeft a fit.1,fit.2.1⟩)
  · have freeLeft := left.resolve_left allLeft
    by_cases allRight : Vacuous Q r
    · exact (PairEscape.shared_choice_exact freeLeft R).mp
        (fun a fit => consequence a ⟨fit.1,fit.2.1,allRight a fit.1⟩)
    · have freeRight := right.resolve_left allRight
      by_cases equal : l = r
      · subst r
        exact (PairEscape.shared_choice_exact freeLeft R).mp consequence
      · have check : PairEscape.certifies (Q,(l,r)) = true := by
          simp [PairEscape.certifies,PairEscape.enough,equal,freeLeft,freeRight,separate equal allLeft allRight]
        exact (PairEscape.affine_exact check R).mp consequence

theorem dedup_union_at_least_three {l r : List Nat}
    (left : l.Nodup) (right : r.Nodup) (lWide : 2 ≤ l.length) (rWide : 2 ≤ r.length)
    (overlap : (l.toFinset ∩ r.toFinset).card ≤ 1) : 3 ≤ (l ++ r).dedup.length := by
  classical
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,List.toFinset_append]
  rw [← List.toFinset_card_of_nodup left] at lWide
  rw [← List.toFinset_card_of_nodup right] at rWide
  have count := Finset.card_union_add_card_inter l.toFinset r.toFinset
  omega

#print axioms pair_span_of_free_names
#print axioms dedup_union_at_least_three

end AffineComparison
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement
