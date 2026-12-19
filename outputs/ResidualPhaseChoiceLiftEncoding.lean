import ResidualPhaseChoiceLift
import AffinePeriodHardness

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed options others)
open BinaryAffine (Lit)

def shift (v : Nat) : Nat := v+8
def body (f : CNF Nat) : CNF Nat := (AffinePeriodHardness.query f).relabel shift

def bitRow (n : Nat) : Clause Nat := [(n,false),(n,true)]
def pivot : Domain := ([(0,true),(1,true),(2,true)],0)
def guardRow : Domain := (bitRow 9,1)
def firstTest : Domain := (bitRow 3,2)
def secondTest : Domain := (bitRow 4,3)
def hub : Domain := (bitRow 5,4)

def survivors (rows : CNF Nat) : List Domain :=
  guardRow :: firstTest :: secondTest :: hub :: rows.zipIdx 5

def penalty (c : Choice) : Option Nat :=
  if c.1 == 1 && c.2.2 then some 1
  else if (c.1 == 2 || c.1 == 4) && !c.2.2 then some 0
  else if c.1 == 3 && !c.2.2 then some 2 else none

def hubBlocks (rows : CNF Nat) (c : Choice) : Bool :=
  decide (5 ≤ c.1) && (c.2 == (rows.getD (c.1-5) []).headD (0,false))

def oriented (rows : CNF Nat) (a b : Choice) : Bool :=
  if a.1 == 0 then penalty b != some a.2.1
  else if a.1 == 4 && !a.2.2 then !hubBlocks rows b else true

def consistent (a b : Choice) : Bool :=
  !(a.2.1 == b.2.1) || (a.2.2 == b.2.2)

def permits (rows : CNF Nat) (a b : Choice) : Bool :=
  consistent a b && (oriented rows a b && oriented rows b a)

def relation (rows : CNF Nat) (pool : List Choice) : Relation :=
  pool.flatMap (fun a => (pool.filter (permits rows a)).map (a,·))

def build (rows : CNF Nat) : State :=
  let ds := pivot :: survivors rows
  (ds,relation rows (options ds))

def query (f : CNF Nat) : State := build (body f)

theorem state_unique (rows : CNF Nat) : ChoicePair.Unique (build rows) := by
  change (((pivot.1 :: guardRow.1 :: firstTest.1 :: secondTest.1 :: hub.1 :: rows).zipIdx).map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

theorem is_survivor {p : Domain} {rows : CNF Nat} :
    p ∈ survivors rows ↔ p = guardRow ∨ p = firstTest ∨ p = secondTest ∨ p = hub ∨ p ∈ rows.zipIdx 5 := by
  simp only [survivors,List.mem_cons]

theorem survivor_positive {p : Domain} {rows : CNF Nat} (h : p ∈ survivors rows) : 0 < p.2 := by
  rcases is_survivor.mp h with rfl | rfl | rfl | rfl | fromBody
  · decide
  · decide
  · decide
  · decide
  · exact lt_of_lt_of_le (by decide) (List.le_snd_of_mem_zipIdx fromBody)

theorem survivor_orig {p : Domain} {rows : CNF Nat} (h : p ∈ survivors rows) : p ∈ (build rows).1 :=
  List.mem_cons_of_mem _ h

theorem pivot_member (rows : CNF Nat) : pivot ∈ (build rows).1 := List.mem_cons_self

theorem others_eq (rows : CNF Nat) : others (build rows).1 pivot = survivors rows := by
  change (pivot :: survivors rows).filter (fun d => d.2 != pivot.2) = survivors rows
  rw [List.filter_cons,bne_self_eq_false,ite_eq_right (by decide)]
  apply List.filter_eq_self.mpr
  intro d hd
  exact bne_iff_ne.mpr (Nat.ne_of_gt (survivor_positive hd))

theorem data_domain {r : Clause Nat} {rows : CNF Nat} (h : r ∈ rows) : ∃ d ∈ rows.zipIdx 5, d.1 = r := by
  obtain ⟨i,access⟩ := List.mem_iff_getElem?.mp h
  exact ⟨(r,i+5),List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨by omega,by simpa using access⟩,rfl⟩

theorem data_clause {d : Domain} {rows : CNF Nat} (h : d ∈ rows.zipIdx 5) : d.1 ∈ rows := by
  have cell := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h).2
  exact List.mem_iff_getElem?.mpr ⟨_,cell⟩

theorem body_scope {f : CNF Nat} {r : Clause Nat} (hr : r ∈ body f) {l : Lit} (hl : l ∈ r) : 8 ≤ l.1 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
  change 8 ≤ m.1+8
  omega

theorem body_eval (f : CNF Nat) (a : Nat → Bool) : (body f).eval a = (AffinePeriodHardness.query f).eval (a ∘ shift) :=
  CNF.eval_relabel ..

theorem body_nonempty {f : CNF Nat} {r : Clause Nat} (hr : r ∈ body f) : r ≠ [] := by
  obtain ⟨q,hq,same⟩ := List.mem_map.mp hr
  obtain ⟨a,model⟩ := AffinePeriodHardness.query_sat f
  intro nil
  have has := (CNF.eval_eq_true_iff ..).mp model q hq
  have length := congrArg List.length (same.trans nil)
  have empty : q = [] := List.length_eq_zero_iff.mp (by simpa [Clause.relabel] using length)
  simp [empty] at has

theorem survives_names {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f)) {a : Lit} (ha : a ∈ d.1) :
    3 ≤ a.1 := by
  rcases is_survivor.mp hd with rfl | rfl | rfl | rfl | source
  · rcases List.mem_cons.mp ha with rfl | eq
    · decide
    · cases List.mem_singleton.mp eq
      decide
  · rcases List.mem_cons.mp ha with rfl | eq
    · decide
    · cases List.mem_singleton.mp eq
      decide
  · rcases List.mem_cons.mp ha with rfl | eq
    · decide
    · cases List.mem_singleton.mp eq
      decide
  · rcases List.mem_cons.mp ha with rfl | eq
    · decide
    · cases List.mem_singleton.mp eq
      decide
  · exact (by decide : 3 ≤ 8).trans (body_scope (data_clause source) ha)

theorem permits_symm (rows : CNF Nat) (a b : Choice) : permits rows a b = permits rows b a := by
  have compat : consistent a b = consistent b a := by
    have name : (a.2.1 == b.2.1) = (b.2.1 == a.2.1) := by
      apply Bool.eq_iff_iff.mpr
      exact beq_iff_eq.trans (eq_comm.trans beq_iff_eq.symm)
    have bit : (a.2.2 == b.2.2) = (b.2.2 == a.2.2) := by
      apply Bool.eq_iff_iff.mpr
      exact beq_iff_eq.trans (eq_comm.trans beq_iff_eq.symm)
    unfold consistent
    rw [name,bit]
  unfold permits
  rw [compat,Bool.and_comm (oriented rows a b) (oriented rows b a)]

private theorem mem_relation {rows : CNF Nat} {pool : List Choice} {a b : Choice} :
    (a,b) ∈ relation rows pool ↔ a ∈ pool ∧ b ∈ pool ∧ permits rows a b = true := by
  constructor
  · intro used
    obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,equal⟩ := List.mem_map.mp ys
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,yes⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,yes⟩)⟩

theorem allowed_rule {rows : CNF Nat} {d e : Domain} (hd : d ∈ (build rows).1)
    (he : e ∈ (build rows).1) {l k : Lit} (hl : l ∈ d.1) (hk : k ∈ e.1) :
    allowed (build rows).2 (offer d l) (offer e k) = true ↔
      permits rows (offer d l) (offer e k) = true := by
  change allowed (relation rows (options (build rows).1)) _ _ = true ↔ _
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,mem_relation,
    ChoicePair.offer_mem hd hl,ChoicePair.offer_mem he hk,true_and]
  constructor
  · exact And.left
  · intro ok
    exact ⟨ok,(permits_symm rows _ _) ▸ ok⟩

theorem pivot_rule {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {a z : Lit} (ha : a ∈ d.1) (hz : z ∈ pivot.1) :
    allowed (query f).2 (offer pivot z) (offer d a) = true ↔ penalty (offer d a) ≠ some z.1 := by
  have pos := survivor_positive hd
  have far := survives_names hd ha
  have pivotBound : z.1 < 3 := by
    simp only [pivot,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  change allowed (build (body f)).2 (offer pivot z) (offer d a) = true ↔ _
  rw [allowed_rule (pivot_member _) (survivor_orig hd) hz ha]
  have apart : d.2 ≠ 0 := Nat.ne_of_gt pos
  have names : z.1 ≠ a.1 := by omega
  simp [permits,oriented,consistent,offer,pivot,names,apart,hubBlocks]

theorem pivot_lit (i : Fin 3) : (i.val,true) ∈ pivot.1 := by fin_cases i <;> decide

theorem avoid_two (p q : Option Nat) : ∃ i : Fin 3, p ≠ some i.val ∧ q ≠ some i.val := by
  classical
  by_contra none
  have zero : p = some 0 ∨ q = some 0 := by
    by_contra! no
    exact none ⟨0,no.1,no.2⟩
  have one : p = some 1 ∨ q = some 1 := by
    by_contra! no
    exact none ⟨1,no.1,no.2⟩
  have two : p = some 2 ∨ q = some 2 := by
    by_contra! no
    exact none ⟨2,no.1,no.2⟩
  rcases zero with h | h <;> rcases one with h' | h' <;> simp_all

end CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.pivot_rule
