import ResidualSameScopeHorn

/-! Reuse one table per actual scope and keep the preceding binary decision branch. -/
namespace CanonicalResidual.SameScopeTrim

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open ProjectionWidth.ChoiceBipartite.SideProjection

abbrev Entry := Clause Nat × Table
abbrev Cache := List Entry

def headOfScope (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  (f.find? (equalScope r)).getD r

theorem headOfScope_mem {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    headOfScope f r ∈ f ∧ equalScope r (headOfScope f r) = true := by
  unfold headOfScope
  cases h : f.find? (equalScope r) with
  | none => exact ⟨used,equalScope_exact.mpr (fun _ => Iff.rfl)⟩
  | some s => exact ⟨List.mem_of_find?_eq_some h,List.find?_some (p := equalScope r) h⟩

theorem headOfScope_shared {f : CNF Nat} {r s : Clause Nat} (used : r ∈ f) (same : equalScope r s = true) :
    headOfScope f r = headOfScope f s := by
  have eq : equalScope r = equalScope s := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [equalScope_exact]
    exact ⟨fun h v => ((equalScope_exact.mp same) v).symm.trans (h v),
      fun h v => ((equalScope_exact.mp same) v).trans (h v)⟩
  unfold headOfScope
  rw [← eq]
  cases got : f.find? (equalScope r) with
  | none => exact ((List.find?_eq_none.mp got) r used (equalScope_exact.mpr (fun _ => Iff.rfl))).elim
  | some _ => rfl

def cache (f : CNF Nat) : Cache :=
  ((f.map (headOfScope f)).dedup).map (fun r => (r,table f r))

def fetch (c : Cache) (r : Clause Nat) : Table :=
  (((c.find? fun item => equalScope r item.1).map Prod.snd)).getD ([],[])

def fromTable (t : Table) (r : Clause Nat) : Clause Nat :=
  sweep t 3 r.dedup r.dedup

def cachedLowered (f : CNF Nat) : CNF Nat :=
  let indexed := cache f
  f.map fun r => fromTable (fetch indexed r) r

theorem entry_source {f : CNF Nat} {e : Entry} (used : e ∈ cache f) :
    ∃ r ∈ f, e = (headOfScope f r,table f (headOfScope f r)) := by
  obtain ⟨s,present,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,old,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp present)
  exact ⟨r,old,rfl⟩

theorem cache_count (f : CNF Nat) : (cache f).length ≤ f.length := by
  unfold cache
  simpa only [List.length_map] using (List.dedup_sublist (f.map (headOfScope f))).length_le

theorem cache_unique_scope {f : CNF Nat} {p q : Entry} (hp : p ∈ cache f) (hq : q ∈ cache f)
    (same : equalScope p.1 q.1 = true) : p = q := by
  obtain ⟨x,hx,rfl⟩ := entry_source hp
  obtain ⟨y,hy,rfl⟩ := entry_source hq
  obtain ⟨_,eqLeft⟩ := headOfScope_mem hx
  obtain ⟨_,eqRight⟩ := headOfScope_mem hy
  have agree : equalScope x y = true := equalScope_exact.mpr (fun v =>
    ((equalScope_exact.mp eqLeft) v).trans
      (((equalScope_exact.mp same) v).trans ((equalScope_exact.mp eqRight) v).symm))
  rw [headOfScope_shared hx agree]

private theorem cachedEntry {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    ∃ s ∈ f, equalScope r s = true ∧ fetch (cache f) r = table f s := by
  let proposed := headOfScope f r
  have ready : (proposed,table f proposed) ∈ cache f :=
    List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem used))
  unfold fetch
  cases got : (cache f).find? (fun item => equalScope r item.1) with
  | none => exact ((List.find?_eq_none.mp got) _ ready (headOfScope_mem used).2).elim
  | some e =>
    obtain ⟨original,old,rfl⟩ := entry_source (List.mem_of_find?_eq_some got)
    have shape := List.find?_some (p := fun (item : Entry) => equalScope r item.1) got
    exact ⟨_,(headOfScope_mem old).1,shape,rfl⟩

theorem fetch_cached_table {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    ∃ s ∈ f, equalScope r s = true ∧ fetch (cache f) r = table f s := cachedEntry used

private theorem sweep_table_congr {t u : Table} {base : Clause Nat} (budget : Nat)
    (todo current : Clause Nat) (inside : current ⊆ base)
    (agree : ∀ c : Clause Nat, c ⊆ base → consequence t c = consequence u c) :
    sweep t budget todo current = sweep u budget todo current := by
  induction budget generalizing todo current with
  | zero => rfl
  | succ k ih =>
    cases todo with
    | nil => rfl
    | cons l ls =>
      have drop_inside : drop current l ⊆ base := fun _ hl => inside (List.mem_filter.mp hl).1
      have same : tryDrop t current l = tryDrop u current l := by
        simp only [tryDrop,agree _ drop_inside]
      have step_inside : tryDrop u current l ⊆ base := by
        intro x hx
        unfold tryDrop at hx
        split at hx
        · exact drop_inside hx
        · exact inside hx
      simpa only [sweep,same] using ih ls _ step_inside

theorem cached_exact (f : CNF Nat) (small : ∀ r ∈ f, r.length ≤ 3) :
    cachedLowered f = lowered f := by
  unfold cachedLowered lowered
  apply List.map_congr_left
  intro r used
  obtain ⟨s,found,agree,lookup⟩ := cachedEntry used
  rw [lookup]
  apply sweep_table_congr (base := r) 3 _ _ (List.dedup_sublist _).subset
  intro c contained
  have sc := scope_subset contained
  have target : scope c ⊆ scope s := fun _ v => (equalScope_exact.mp agree _).mp (sc v)
  rw [Bool.eq_iff_iff,consequence_exact f (small s found) target,consequence_exact f (small r used) sc,
    groups_same agree]

def endStage (q : CNF Nat) : Option Bool :=
  (PairReadback.terminal q).orElse (fun _ => Orientation.decideHorn q)

theorem endStage_exact {q : CNF Nat} {out : Bool} (answer : endStage q = some out) :
    out = true ↔ q.Satisfiable := by
  cases early : PairReadback.terminal q with
  | none =>
    have hit : Orientation.decideHorn q = some out := by simpa [endStage,early] using answer
    exact ((Orientation.decideHorn_spec q out).mp hit).2
  | some _ => exact PairReadback.terminal_exact (early.trans (by simpa [endStage,early] using answer))

def run (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then endStage (cachedLowered f) else none

theorem run_exact {f : CNF Nat} {out : Bool} (answer : run f = some out) :
    out = true ↔ f.Satisfiable := by
  by_cases checked : NAE.SharedSelectors.widthCheck f = true
  · have hit : endStage (cachedLowered f) = some out := by simpa [run,checked] using answer
    have small : ∀ r ∈ f, r.length ≤ 3 := by
      simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using checked
    rw [endStage_exact hit,cached_exact f small]
    simp only [CNF.Satisfiable,lowered_eval f small]
  · simp [run,checked] at answer

theorem run_of_common_orientation {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 3)
    (closed : ∃ m, ∀ r ∈ f, MeetClosed m (group f r)) : (run f).isSome = true := by
  have width : NAE.SharedSelectors.widthCheck f = true := by
    simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using small
  have orient : TwoSAT.solve (Orientation.checks (cachedLowered f)) = true := by
    rw [cached_exact f small]
    exact (common_orientation f small).mpr closed
  cases early : PairReadback.terminal (cachedLowered f) <;>
    simp [run,width,endStage,early,Orientation.decideHorn,orient]

def afterRecover (q : CNF Nat) : Option Bool :=
  (ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback.recover q).bind run

theorem afterRecover_exact {q : CNF Nat} {out : Bool} (answer : afterRecover q = some out) :
    out = true ↔ q.Satisfiable := by
  cases hit : ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback.recover q with
  | none => simp [afterRecover,hit] at answer
  | some f =>
    have solve : run f = some out := by simpa [afterRecover,hit] using answer
    exact (run_exact solve).trans (PairReadback.recover_sat hit)

end CanonicalResidual.SameScopeTrim
