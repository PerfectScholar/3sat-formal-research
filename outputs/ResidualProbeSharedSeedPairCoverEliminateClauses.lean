import ResidualProbeSharedSeedPairCoverEliminateGaugeGrouping
import ResidualPhaseRelativeBorderForcedBatchNative
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.List

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Clauses

open Cslib.Logic.PL
open scoped List
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 20000
set_option maxHeartbeats 4300000

abbrev Names := List Nat

def permitted (t : Table) : List Names :=
  (Pendant.alternatives 3 t.1).filter fun key => read key t == 0

def deny (scope key : Names) : Clause Nat :=
  scope.map fun v => (v,!key.contains v)

def denials (allowed : List Names) (scope : Names) : CNF Nat :=
  ((Pendant.alternatives 3 scope).map (deny scope)).filter
    (fun r => allowed.all fun key => r.eval key.contains)

def candidate (t : Table) : CNF Nat :=
  let allowed := permitted t
  (Pendant.alternatives 3 t.1).flatMap (denials allowed)

def emit (t : Table) : CNF Nat := CNF.Sparsification.reduce (candidate t)

def decode (ts : Network) : CNF Nat := ts.flatMap emit

private theorem member_alternative {p : Names} {s : Names} (fit : p.length ≤ 3) (h : s <+ p) :
    s ∈ Pendant.alternatives 3 p := by
  rw [Pendant.alternatives_complete fit]
  exact List.mem_sublists'.mpr h

private theorem sub_alternative {p : Names} {s : Names} (fit : p.length ≤ 3)
    (h : s ∈ Pendant.alternatives 3 p) : s <+ p := by
  rwa [Pendant.alternatives_complete fit, List.mem_sublists'] at h

private theorem deny_false (p : Names) (key : Names) (a : Nat → Bool) :
    (deny p key).eval a = false ↔ ∀ x ∈ p,a x = key.contains x := by
  have flip (b c : Bool) : (b ≠ !c) ↔ b = c := by cases b <;> cases c <;> decide
  rw [Bool.eq_false_iff]
  constructor
  · intro no x hx
    apply (flip ..).mp
    intro good
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨(x,!key.contains x),List.mem_map_of_mem hx,good⟩)
  · intro law yes
    obtain ⟨l,hl,works⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact (flip ..).mpr (law v hv) works

private theorem own_key {t : Table} (small : t.1.length ≤ 3) (a : Nat → Bool) :
    (t.1.filter a) ∈ permitted t ↔ read (t.1.filter a) t = 0 := by
  simp only [permitted,List.mem_filter,beq_iff_eq,
    member_alternative small List.filter_sublist,true_and]

private theorem raw_exact {t : Table} (small : t.1.length ≤ 3) (a : Nat → Bool) :
    (candidate t).eval a = true ↔ read (t.1.filter a) t = 0 := by
  let key := t.1.filter a
  have agrees {x : Nat} (hx : x ∈ t.1) : key.contains x = a x := by simp [key,hx]
  constructor
  · intro all
    by_contra bad
    have implied : (permitted t).all (fun good => (deny t.1 key).eval good.contains) = true := by
      apply List.all_eq_true.mpr
      intro good hg
      apply Bool.eq_true_of_not_eq_false
      intro no
      have same := (deny_false t.1 key good.contains).mp no
      have eq : read good t = read key t := by
        unfold read
        rw [project_congr]
        intro x hx
        simpa only [List.contains_iff_mem] using Bool.eq_iff_iff.mp (same x hx)
      exact bad (eq ▸ (beq_iff_eq.mp (List.mem_filter.mp hg).2))
    have inside : deny t.1 key ∈ candidate t := by
      apply List.mem_flatMap.mpr
      refine ⟨t.1,member_alternative small (List.Sublist.refl _),?_⟩
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (member_alternative small List.filter_sublist),implied⟩
    have no := (deny_false t.1 key a).mpr (fun _ hx => (agrees hx).symm)
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp all _ inside))
  · intro ok
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,hs,generated⟩ := List.mem_flatMap.mp hr
    obtain ⟨written,valid⟩ := List.mem_filter.mp generated
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp written
    have same : (deny s u).eval key.contains = (deny s u).eval a := by
      apply Clause.eval_congr
      intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      exact agrees ((sub_alternative small hs).subset hx)
    exact same ▸ List.all_eq_true.mp valid key ((own_key small a).mpr ok)

theorem emit_exact {t : Table} (small : t.1.length ≤ 3) (a : Nat → Bool) :
    (emit t).eval a = true ↔ read (t.1.filter a) t = 0 := by
  have same : (emit t).eval a = true ↔ (candidate t).eval a = true := by
    unfold emit
    rw [← CNF.sat_toClauseSet_iff,CNF.Sparsification.toClauseSet_reduce,
      ClauseSet.Sparsification.sat_reduce_iff,CNF.sat_toClauseSet_iff]
  exact same.trans (raw_exact small a)

theorem emit_width {t : Table} (small : t.1.length ≤ 3) :
    ∀ r ∈ emit t,r.length ≤ 3 := by
  intro r hr
  have old : r ∈ candidate t := (CNF.Sparsification.reduce_sublist _).subset hr
  obtain ⟨s,hs,generated⟩ := List.mem_flatMap.mp old
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp generated).1
  rw [deny,List.length_map]
  exact (sub_alternative small hs).length_le.trans small

theorem decode_width {ts : Network} (small : Polarity.Bounded ts) :
    ∀ r ∈ decode ts,r.length ≤ 3 := by
  intro r hr
  obtain ⟨t,ht,hit⟩ := List.mem_flatMap.mp hr
  exact emit_width (small t ht) r hit

theorem decode_model {ts : Network} (small : Polarity.Bounded ts) (a : Nat → Bool) :
    (decode ts).eval a = true ↔ energy ts ((names ts).filter a) ≤ 0 := by
  have readSame {t : Table} (ht : t ∈ ts) : read (t.1.filter a) t = read ((names ts).filter a) t := by
    unfold read
    rw [project_congr]
    intro x hx
    simp [hx,mem_names.mpr ⟨t,ht,hx⟩]
  rw [Nat.le_zero]
  simp only [CNF.eval_eq_true_iff,decode,List.forall_mem_flatMap,energy,
    List.sum_eq_zero_iff_forall_eq_nat,List.forall_mem_map]
  exact forall_congr' (fun t => forall_congr' (fun ht => by
    rw [← CNF.eval_eq_true_iff,emit_exact (small t ht) a,readSame ht]))

theorem decode_exact {ts : Network} (small : Polarity.Bounded ts) :
    (decode ts).Satisfiable ↔ Within 0 ts := by
  constructor
  · rintro ⟨a,sat⟩
    exact ⟨(names ts).filter a,(decode_model small a).mp sat⟩
  · rintro ⟨key,ok⟩
    refine ⟨key.contains,(decode_model small key.contains).mpr ?_⟩
    have same : energy ts ((names ts).filter key.contains) = energy ts key :=
      energy_congr (fun x hx => by simp [hx])
    exact same.symm ▸ ok

#print axioms emit_exact
#print axioms emit_width
#print axioms decode_model
#print axioms decode_exact
#print axioms decode_width

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Clauses
