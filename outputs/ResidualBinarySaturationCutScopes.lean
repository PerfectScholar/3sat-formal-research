
import ResidualBinarySaturationRelationalPorts
import ResidualTwoTerminalProjection

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local flood)
open ChainMatching.Layout (sameLits sameLits_exact)
open RelationalPorts (Lit)

set_option maxHeartbeats 1450000

/-- Remove all permutations of one row. The test is also defined on arbitrary
    CNF, where discarding all copies costs no more than discarding one. -/
def cut (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  f.filter (fun q => !sameLits q r)

def avoid (r : Clause Nat) (v : Nat) : Nat :=
  ((r.find? (fun l => l.1 != v)).getD (v,false)).1

def names (k : Nat) (f : CNF Nat) (r : Clause Nat) (v : Nat) : Names :=
  flood k (cut f r) (avoid r v,avoid r v) v

/-- All incidences of these names in the cut formula stay inside the scope. -/
def Closed (f : CNF Nat) (ns : Names) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, l.1 ∈ ns → ∀ t ∈ r, t.1 ∈ ns

def sealed (f : CNF Nat) (ns : Names) : Bool :=
  (localRows f ns).all (fun r => r.all (fun l => ns.contains l.1))

theorem sealed_exact {f : CNF Nat} {ns : Names} : sealed f ns = true ↔ Closed f ns := by
  simp only [sealed,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h r hr l hl hit => h r (mem_local.mpr ⟨hr,l,hl,hit⟩),
    fun h r hr => by
      obtain ⟨inF,l,hl,inside⟩ := mem_local.mp hr
      exact h r inF l hl inside⟩

def checked (k : Nat) (f : CNF Nat) (r : Clause Nat) (v : Nat) : Bool :=
  let h := cut f r
  let ns := names k f r v
  (v != avoid r v && h.distinctVars.contains v) &&
    (decide (ns.length ≤ k) && sealed h ns)

def markAt (k : Nat) (f : CNF Nat) (r : Clause Nat) (l : Lit) : Names :=
  if checked k f r l.1 then names k f r l.1 else []

def marks (k : Nat) (f : CNF Nat) : Names :=
  f.flatMap (fun r => r.flatMap (markAt k f r))

theorem marked_iff {k : Nat} {f : CNF Nat} {v : Nat} :
    v ∈ marks k f ↔ ∃ r ∈ f, ∃ l ∈ r, checked k f r l.1 = true ∧ v ∈ names k f r l.1 := by
  simp only [marks,List.mem_flatMap,markAt]
  constructor
  · rintro ⟨r,hr,l,hl,hit⟩
    cases ok : checked k f r l.1
    · simp [ok] at hit
    · exact ⟨r,hr,l,hl,ok,by simpa only [ok,ite_true] using hit⟩
  · rintro ⟨r,hr,l,hl,ok,hit⟩
    exact ⟨r,hr,l,hl,by simp [ok,hit]⟩

theorem checked_info {k : Nat} {f : CNF Nat} {r : Clause Nat} {v : Nat}
    (passed : checked k f r v = true) :
    let ns := names k f r v
    ns ⊆ (cut f r).distinctVars ∧ v ∈ ns ∧ ns.length ≤ k ∧ Closed (cut f r) ns := by
  have yes : (v ≠ avoid r v ∧ v ∈ (cut f r).distinctVars) ∧
      ((names k f r v).length ≤ k ∧ sealed (cut f r) (names k f r v) = true) := by
    simpa only [checked,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,decide_eq_true_eq] using passed
  obtain ⟨seen,active,_,_⟩ := TwoTerminal.flood_spec (k := k) (border := (avoid r v,avoid r v))
    yes.1.2 ⟨yes.1.1,yes.1.1⟩
  exact ⟨active,seen,yes.2.1,sealed_exact.mp yes.2.2⟩

/-- A fully closed domain reached from one surviving literal is captured if the
    domain has at most k names and all of it is connected to that literal. -/
theorem checked_of_scope {k : Nat} {f : CNF Nat} {r : Clause Nat} {v : Nat} {ns : Names}
    (start : v ∈ ns) (active : v ∈ (cut f r).distinctVars) (bound : ns.length ≤ k)
    (off : avoid r v ∉ ns) (closed : Closed (cut f r) ns)
    (connected : ∀ ys : Names, v ∈ ys →
      (∀ q ∈ cut f r, ∀ l ∈ q, l.1 ∈ ys → ∀ t ∈ q, t.1 ∈ ns → t.1 ∈ ys) → ns ⊆ ys) :
    checked k f r v = true ∧ ns ⊆ names k f r v := by
  let h := cut f r
  let blocked := avoid r v
  let border := (blocked,blocked)
  let found := names k f r v
  have closure : TwoTerminal.Closed h border ns := by
    intro q hq l hl
    obtain ⟨seen,t,ht,near⟩ := mem_local.mp hq
    exact .inl (closed q seen t ht near l hl)
  have away : v ≠ blocked := fun eq => off ((show v = avoid r v from eq) ▸ start)
  obtain ⟨seen,_,_,nd⟩ := TwoTerminal.flood_spec (k := k) (border := border) active ⟨away,away⟩
  change found.Nodup at nd
  have inside : found ⊆ ns := TwoTerminal.flood_least closure start
  have small : found.length ≤ k := by
    have sub : found.toFinset ⊆ ns.toFinset := fun _ hv =>
      List.mem_toFinset.mpr (inside (List.mem_toFinset.mp hv))
    rw [← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans bound)
  have enough : ns.toFinset.card ≤ k + ([v] : Names).toFinset.card :=
    (List.toFinset_card_le _).trans (by omega)
  have foundClosed : TwoTerminal.Closed h border found :=
    TwoTerminal.grow_enough closure k [v] (by simpa using start) (by simpa using active) enough
  have hClosed : Closed h found := by
    intro q hq l hl hit t ht
    have member := closed q hq l hl (inside hit) t ht
    have safe := foundClosed q (mem_local.mpr ⟨hq,l,hl,hit⟩) t ht
    exact safe.resolve_right (fun eq => off ((show t.1 = avoid r v from eq.elim id id) ▸ member))
  have all : ns ⊆ found := connected found seen (fun q hq l hl hit t ht _ => hClosed q hq l hl hit t ht)
  refine ⟨?_,all⟩
  simp only [checked,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,decide_eq_true_eq]
  exact ⟨⟨away,active⟩,small,sealed_exact.mpr hClosed⟩

theorem cut_used {f : CNF Nat} {r q : Clause Nat} (used : q ∈ f)
    (different : ∃ l ∈ q, l ∉ r) : q ∈ cut f r := by
  obtain ⟨l,hl,off⟩ := different
  apply List.mem_filter.mpr
  refine ⟨used,?_⟩
  cases eq : sameLits q r
  · rfl
  · exact (off ((sameLits_exact ..).mp eq |>.1 hl)).elim

theorem cut_avoids {f : CNF Nat} {r q : Clause Nat} (used : q ∈ cut f r) :
    sameLits q r = false := by simpa [cut] using (List.mem_filter.mp used).2

#print axioms checked_info
#print axioms checked_of_scope

end CanonicalResidual.LocalBinary.CutScopes
