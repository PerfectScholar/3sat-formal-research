import ResidualChainResourceBinaryDemand

/-! A full demand sweep uses surviving earlier rows and all pending rows, excluding its target. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand

open Cslib.Logic.PL
open BinaryDemand (discharge discharge_exact outside)

set_option maxHeartbeats 700000

abbrev Entry := List Nat × Nat
abbrev Entries := List Entry

def others (rows : Entries) (z : Entry) : Entries := rows.filter fun r => r.2 != z.2

def witnesses (rows : Entries) (z : Entry) : Demands := (others rows z).map Prod.fst

def cut (table : CNF Nat) (rows : Entries) (z : Entry) : Entries :=
  if discharge table (witnesses rows z) z.1 then others rows z else rows

def run (table : CNF Nat) (queue rows : Entries) : Entries := queue.foldl (cut table) rows

def final (table : CNF Nat) (rows : Demands) : Entries := run table rows.zipIdx rows.zipIdx

def trim (table : CNF Nat) (rows : Demands) : Demands := (final table rows).map Prod.fst

theorem cut_sublist (table : CNF Nat) (rows : Entries) (z : Entry) : (cut table rows z).Sublist rows := by
  unfold cut
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem run_sublist (table : CNF Nat) (queue rows : Entries) : (run table queue rows).Sublist rows := by
  induction queue generalizing rows with
  | nil => exact List.Sublist.refl _
  | cons z todo ih => exact (ih (cut table rows z)).trans (cut_sublist ..)

theorem trim_sublist (table : CNF Nat) (rows : Demands) : (trim table rows).Sublist rows := by
  simpa only [trim,final,List.zipIdx_map_fst] using (run_sublist table rows.zipIdx rows.zipIdx).map Prod.fst

private theorem mem_others {rows : Entries} {r z : Entry} :
    r ∈ others rows z ↔ r ∈ rows ∧ r.2 ≠ z.2 := by
  simp [others,bne_iff_ne]

theorem witnesses_mono {xs ys : Entries} (inside : xs ⊆ ys) (z : Entry) :
    witnesses xs z ⊆ witnesses ys z := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hp' := mem_others.mp hp
  exact List.mem_map_of_mem (mem_others.mpr ⟨inside hp'.1,hp'.2⟩)

theorem discharge_mono {f : CNF Nat} {xs ys : Demands} {r : List Nat} (inside : xs ⊆ ys)
    (drops : discharge (collisionTable f) xs r = true) : discharge (collisionTable f) ys r = true := by
  apply (discharge_exact f ys r).mpr
  intro a model all
  exact (discharge_exact f xs r).mp drops a model fun c hc width => all c (inside hc) width

def Resolved (table : CNF Nat) (rows : Entries) (z : Entry) : Prop :=
  z ∈ rows → discharge table (witnesses rows z) z.1 = false

private theorem resolved_shrinks {f : CNF Nat} {old new : Entries} {z : Entry} (sub : new ⊆ old)
    (done : Resolved (collisionTable f) old z) : Resolved (collisionTable f) new z := by
  intro has
  apply Bool.eq_false_of_not_eq_true
  intro bad
  exact Bool.false_ne_true ((done (sub has)).symm.trans (discharge_mono (witnesses_mono sub z) bad))

private theorem cut_resolved (table : CNF Nat) (rows : Entries) (z : Entry) :
    Resolved table (cut table rows z) z := by
  cases ans : discharge table (witnesses rows z) z.1 with
  | false => simp [cut,ans,Resolved]
  | true =>
    intro used
    simp only [cut,ans] at used
    exact ((mem_others.mp used).2 rfl).elim

theorem run_resolved {f : CNF Nat} {queue : Entries} (rows : Entries) {z : Entry} (scheduled : z ∈ queue) :
    Resolved (collisionTable f) (run (collisionTable f) queue rows) z := by
  induction queue generalizing rows with
  | nil => simp at scheduled
  | cons first todo ih =>
    change Resolved (collisionTable f) (run (collisionTable f) todo (cut (collisionTable f) rows first)) z
    rcases List.mem_cons.mp scheduled with rfl | later
    · exact resolved_shrinks (run_sublist ..).subset (cut_resolved (collisionTable f) rows z)
    · exact ih _ later

theorem final_resolved (f : CNF Nat) (rows : Demands) {z : Entry} (used : z ∈ final (collisionTable f) rows) :
    discharge (collisionTable f) (witnesses (final (collisionTable f) rows) z) z.1 = false := by
  have scheduled : z ∈ rows.zipIdx := (run_sublist (collisionTable f) rows.zipIdx rows.zipIdx).subset used
  exact run_resolved rows.zipIdx scheduled used

theorem final_sweep_fixed (f : CNF Nat) (rows : Demands) :
    run (collisionTable f) (final (collisionTable f) rows) (final (collisionTable f) rows) =
      final (collisionTable f) rows := by
  let kept := final (collisionTable f) rows
  have stable (queue : Entries) (subset : queue ⊆ kept) : run (collisionTable f) queue kept = kept := by
    induction queue with
    | nil => rfl
    | cons z rest ih =>
      have one := final_resolved f rows (subset (List.mem_cons_self ..))
      have eq : cut (collisionTable f) kept z = kept := by simp [cut,kept,one]
      change run (collisionTable f) rest (cut (collisionTable f) kept z) = kept
      rw [eq]
      exact ih (fun r hr => subset (List.mem_cons_of_mem _ hr))
  exact stable kept (fun _ h => h)

private def Unique (pool : Entries) : Prop := ∀ p ∈ pool,∀ q ∈ pool,p.2 = q.2 → p = q

private theorem unique_zipIdx (rows : Demands) : Unique rows.zipIdx := by
  rintro ⟨r,i⟩ hr ⟨s,j⟩ hs same
  change i = j at same
  subst j
  have eq := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hr).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp hs))
  subst s
  rfl

private def Pays (a : Nat → Bool) (rows : Entries) : Prop := ∀ z ∈ rows,DemandTrim.Holds a z.1

private theorem cut_exact {f : CNF Nat} {a : Nat → Bool} (model : (collisionTable f).eval a = true)
    {pool rows : Entries} {z : Entry} (unique : Unique pool) (inside : rows ⊆ pool) (used : z ∈ pool) :
    Pays a (cut (collisionTable f) rows z) ↔ Pays a rows := by
  by_cases yes : discharge (collisionTable f) (witnesses rows z) z.1 = true
  · rw [cut,ite_eq_left yes]
    constructor
    · intro all r hr
      by_cases same : r.2 = z.2
      · rw [unique r (inside hr) z used same]
        apply (discharge_exact f _ _).mp yes a model
        intro d hd _
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
        exact all q hq
      · exact all r (mem_others.mpr ⟨hr,same⟩)
    · exact fun all r hr => all r (mem_others.mp hr).1
  · rw [cut,ite_eq_right yes]

private theorem run_exact {f : CNF Nat} {a : Nat → Bool} (model : (collisionTable f).eval a = true)
    {pool queue rows : Entries} (unique : Unique pool) (queueInside : queue ⊆ pool) (inside : rows ⊆ pool) :
    Pays a (run (collisionTable f) queue rows) ↔ Pays a rows := by
  induction queue generalizing rows with
  | nil => rfl
  | cons z todo ih =>
    have tail : todo ⊆ pool := fun r hr => queueInside (List.mem_cons_of_mem z hr)
    have head : z ∈ pool := queueInside (List.mem_cons_self ..)
    have smaller : cut (collisionTable f) rows z ⊆ pool := fun r hr => inside ((cut_sublist ..).subset hr)
    exact (ih tail smaller).trans (cut_exact model unique inside head)

theorem trim_eval {f : CNF Nat} {rows : Demands} {a : Nat → Bool} (model : (collisionTable f).eval a = true) :
    (positiveRows (trim (collisionTable f) rows)).eval a = true ↔ (positiveRows rows).eval a = true := by
  have mapPays (xs : Entries) : Pays a xs ↔ (positiveRows (xs.map Prod.fst)).eval a = true := by
    rw [positiveRows_eval]
    simp only [Pays,List.forall_mem_map,DemandTrim.Holds]
  calc
    _ ↔ Pays a (final (collisionTable f) rows) := (mapPays _).symm
    _ ↔ Pays a rows.zipIdx := run_exact model (unique_zipIdx rows) (fun _ h => h) (fun _ h => h)
    _ ↔ _ := by simpa only [List.zipIdx_map_fst] using mapPays rows.zipIdx

theorem project_trim_eval (f : CNF Nat) (rows : Demands) (a : Nat → Bool) :
    (project f (trim (collisionTable f) rows)).eval a = true ↔ (project f rows).eval a = true := by
  simp only [project,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,(trim_eval h.1).mp h.2⟩,fun h => ⟨h.1,(trim_eval h.1).mpr h.2⟩⟩

theorem project_trim_sat (f : CNF Nat) (rows : Demands) :
    (project f (trim (collisionTable f) rows)).Satisfiable ↔ (project f rows).Satisfiable :=
  exists_congr (project_trim_eval f rows)

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand
