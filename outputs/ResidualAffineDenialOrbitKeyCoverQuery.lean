import ResidualAffineDenialOrbitKeyCover
import ResidualAffineDenialOrbitPeriodReclassifyMeasure

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (Covered)
open PeriodQuotient (Good render compress)

set_option maxRecDepth 18500
set_option maxHeartbeats 3900000

abbrev Work := Equations × List Table

def bankSize (ts : List Table) : Nat := (ts.map fun t => t.2.length).sum

def eraseAgainst (F : Equations) (u t : Table) : Table :=
  if t == u then t else erase (F,(t,u))

def cut (p : Work) (u : Table) : List Table := p.2.map (eraseAgainst p.1 u)

def offer (p : Work) (u : Table) : Option (List Table) :=
  let ts := cut p u
  if bankSize ts < bankSize p.2 then some ts else none

def search (p : Work) : Option (List Table) := p.2.findSome? (offer p)

def chosen (p : Work) : List Table := (search p).getD p.2

def shrink (q : Query) : Query :=
  let ts := chosen (q.1,OrderedOverlap.compileBanks q)
  (q.1,ts.flatMap fun t => render (compress t))

private theorem eraseAgainst_shape (F : Equations) (u t : Table) :
    (eraseAgainst F u t).1 = t.1 ∧ (eraseAgainst F u t).2.Sublist t.2 := by
  unfold eraseAgainst
  split
  · exact ⟨rfl,List.Sublist.refl _⟩
  · exact ⟨rfl,erase_sublist _⟩

private theorem picked {p : Work} {ts : List Table} (found : search p = some ts) :
    ∃ u ∈ p.2, cut p u = ts ∧ bankSize ts < bankSize p.2 := by
  obtain ⟨older,u,newer,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  refine ⟨u,eq.symm ▸ List.mem_append_right older List.mem_cons_self,?_⟩
  unfold offer at hit
  dsimp only [] at hit
  split at hit
  · rename_i small
    have eq := Option.some.inj hit
    exact ⟨eq,eq ▸ small⟩
  · contradiction

private theorem chosen_source {p : Work} {r : Table} (hr : r ∈ chosen p) :
    ∃ t ∈ p.2,r.1 = t.1 ∧ r.2.Sublist t.2 := by
  cases got : search p with
  | none =>
    exact ⟨r,by simpa only [chosen,got,Option.getD_none] using hr,rfl,List.Sublist.refl _⟩
  | some ts =>
    obtain ⟨u,_,rfl,_⟩ := picked got
    simp only [chosen,got,Option.getD_some,cut] at hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact ⟨t,ht,eraseAgainst_shape p.1 u t⟩

private theorem chosen_models (q : Query) (a : Assignment) (fit : q.1.Holds a) :
    (∃ t ∈ chosen (q.1,OrderedOverlap.compileBanks q), signature t.1 a ∈ t.2) ↔
      ∃ t ∈ OrderedOverlap.compileBanks q, signature t.1 a ∈ t.2 := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  change (∃ t ∈ chosen p, signature t.1 a ∈ t.2) ↔ _
  cases found : search p with
  | none => simp [chosen,found,p]
  | some ts =>
    obtain ⟨u,hu,rfl,_⟩ := picked found
    have witness : eraseAgainst q.1 u u = u := by simp [eraseAgainst]
    simp only [chosen,found,Option.getD_some,cut,p]
    constructor
    · rintro ⟨r,hr,bad⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hs,contain⟩ := eraseAgainst_shape q.1 u t
      rw [hs] at bad
      exact ⟨t,ht,contain.subset bad⟩
    · rintro ⟨t,ht,bad⟩
      by_cases self : t = u
      · refine ⟨eraseAgainst q.1 u t,List.mem_map_of_mem ht,?_⟩
        simpa [eraseAgainst,self] using bad
      · rcases (erase_models ht hu fit).mpr (Or.inl bad) with own | other
        · refine ⟨eraseAgainst q.1 u t,List.mem_map_of_mem ht,?_⟩
          simpa [eraseAgainst,self] using own
        · exact ⟨eraseAgainst q.1 u u,List.mem_map_of_mem hu,witness.symm ▸ other⟩

private theorem chosen_good {q : Query} {r : Table} (hr : r ∈ chosen (q.1,OrderedOverlap.compileBanks q)) :
    Good r := by
  obtain ⟨t,ht,key,words⟩ := chosen_source hr
  have original := PeriodQuotient.table_words ht
  exact ⟨words.nodup original.1,fun w hw => key.symm ▸ original.2 w (words.subset hw)⟩

theorem shrink_models (q : Query) (a : Assignment) (base : q.1.Holds a) :
    (∃ d ∈ (shrink q).2,d.Holds a) ↔ ∃ d ∈ q.2,d.Holds a := by
  rw [← OrderedOverlap.banks_models base,← chosen_models q a base]
  constructor
  · rintro ⟨d,hd,fit⟩
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hd
    exact ⟨t,ht,(PeriodQuotient.compress_exact (chosen_good ht) a).mp
      ((PeriodQuotient.render_exact (PeriodQuotient.compress_good t) a).mp ⟨d,h,fit⟩)⟩
  · rintro ⟨t,ht,bad⟩
    obtain ⟨d,hd,fit⟩ := (PeriodQuotient.render_exact (PeriodQuotient.compress_good t) a).mpr
      ((PeriodQuotient.compress_exact (chosen_good ht) a).mpr bad)
    exact ⟨d,List.mem_flatMap.mpr ⟨t,ht,hd⟩,fit⟩

theorem shrink_sat (q : Query) : SAT (shrink q) ↔ SAT q := by
  apply exists_congr
  intro a
  change (q.1.Holds a ∧ ∀ d ∈ (shrink q).2, ¬ d.Holds a) ↔
    (q.1.Holds a ∧ ∀ d ∈ q.2, ¬ d.Holds a)
  apply and_congr_right
  intro fit
  constructor
  · intro accept d hd bad
    obtain ⟨e,he,hit⟩ := (shrink_models q a fit).mpr ⟨d,hd,bad⟩
    exact accept e he hit
  · intro accept d hd bad
    obtain ⟨e,he,hit⟩ := (shrink_models q a fit).mp ⟨d,hd,bad⟩
    exact accept e he hit

theorem shrink_scope {s : Finset Nat} {q : Query} (scope : ∀ d ∈ q.2, Covered s d) :
    ∀ d ∈ (shrink q).2, Covered s d := by
  intro d hd
  obtain ⟨r,hr,use⟩ := List.mem_flatMap.mp hd
  obtain ⟨t,ht,key,_⟩ := chosen_source hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp use
  have hs : Covered s r.1 := key.symm ▸ OrderedOverlap.compiled_scope scope ht
  exact PeriodQuotient.pin_scope (PeriodQuotient.compress_scope hs) w

theorem shrink_width {q : Query} {n : Nat} (bound : ∀ d ∈ q.2,d.length ≤ n) :
    ∀ d ∈ (shrink q).2, d.length ≤ n := by
  intro d hd
  obtain ⟨r,hr,use⟩ := List.mem_flatMap.mp hd
  obtain ⟨t,ht,key,_⟩ := chosen_source hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp use
  rw [TwoKernels.pinned_length ((PeriodQuotient.compress_good r).2 w hw)]
  have keep := (PeriodQuotient.compress_shape (chosen_good hr)).1
  exact keep.trans (key.symm ▸ PeriodQuotient.compiled_width ht bound)

private theorem sum_map_le {A : Type} (xs : List A) (f g : A → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (le x List.mem_cons_self) (ih fun z hz => le z (List.mem_cons_of_mem _ hz))

theorem sum_map_lt {A : Type} (xs : List A) (f g : A → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) (smaller : ∃ x ∈ xs, f x < g x) :
    (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => simp at smaller
  | cons x xs ih =>
    have rest := fun z hz => le z (List.mem_cons_of_mem _ hz)
    have head := le x List.mem_cons_self
    obtain ⟨w,hw,strict⟩ := smaller
    rcases List.mem_cons.mp hw with rfl | tail
    · exact Nat.add_lt_add_of_lt_of_le strict (sum_map_le xs f g rest)
    · exact Nat.add_lt_add_of_le_of_lt head (ih rest ⟨w,tail,strict⟩)

theorem shrink_after_cut {q : Query} {ts : List Table}
    (hit : search (q.1,OrderedOverlap.compileBanks q) = some ts) :
    (shrink q).2.length < q.2.length := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  have mono : (shrink q).2.length ≤ bankSize (chosen p) := by
    have b := sum_map_le (chosen p) (fun t => (compress t).2.length) (fun t => t.2.length)
      (fun r hr => (PeriodQuotient.compress_shape (chosen_good hr)).2)
    simpa [shrink,p,render,bankSize,List.length_flatMap] using b
  obtain ⟨u,hu,_,strict⟩ := picked hit
  have gain : bankSize (chosen p) < bankSize p.2 := by
    simpa only [chosen,show search p = some ts from hit,Option.getD_some] using strict
  exact (mono.trans_lt gain).trans_le (PeriodQuotient.total_cells_le q)

theorem shrink_eq_of_no_cut {q : Query}
    (none : search (q.1,OrderedOverlap.compileBanks q) = Option.none) :
    shrink q = PeriodQuotient.reduced q := by
  simp only [shrink,chosen,none,Option.getD_none,PeriodQuotient.reduced]

theorem covered_cell_gives_cut {q : Query} {t u : Table}
    (ht : t ∈ OrderedOverlap.compileBanks q) (hu : u ∈ OrderedOverlap.compileBanks q) (distinct : t ≠ u)
    {w : Word} (hw : w ∈ t.2)
    (covered : ∀ a : Assignment, q.1.Holds a → signature t.1 a = w → signature u.1 a ∈ u.2)
    (live : XORSAT.Satisfiable q.1) : (search (q.1,OrderedOverlap.compileBanks q)).isSome = true := by
  let p : Work := (q.1,OrderedOverlap.compileBanks q)
  let input : TwoKernels.Input := (q.1,(t,u))
  have data := OrderedOverlap.bank_shape live ht
  have right := OrderedOverlap.bank_shape live hu
  have member := (key_cover_exact right.1 (data.2 _ hw) (fun v hv => (right.2 v hv).1)).mpr covered
  have smaller : (erase input).2.length < t.2.length := by
    rw [erase_filter]
    refine List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,?_⟩
    have yes : (fullKeys (ownMass input) (sharedUnit input) (TwoKernels.marked input).2).contains (leftKey input w) = true :=
      List.contains_iff_mem.mpr member
    simp only [yes,Bool.not_true,Bool.false_eq_true,not_false_eq_true]
  have strict : bankSize (cut p u) < bankSize p.2 := by
    unfold bankSize cut
    rw [List.map_map]
    exact sum_map_lt p.2 (fun x => (eraseAgainst p.1 u x).2.length) (fun t => t.2.length)
      (fun x _ => (eraseAgainst_shape p.1 u x).2.length_le)
      ⟨t,ht,by simpa [eraseAgainst,distinct,p,input] using smaller⟩
  change (p.2.findSome? (offer p)).isSome = true
  rw [List.isSome_findSome?]
  exact List.any_eq_true.mpr ⟨u,hu,by simp [offer,strict]⟩

theorem fixed_no_cross_cover {q : Query}
    (fixed : ¬ (shrink q).2.length < q.2.length)
    {t u : Table} (ht : t ∈ OrderedOverlap.compileBanks q) (hu : u ∈ OrderedOverlap.compileBanks q)
    (distinct : t ≠ u) {w : Word} (hw : w ∈ t.2) (live : XORSAT.Satisfiable q.1) :
    ¬ ∀ a : Assignment, q.1.Holds a → signature t.1 a = w → signature u.1 a ∈ u.2 := by
  intro cover
  have candidate := covered_cell_gives_cut ht hu distinct hw cover live
  cases outcome : search (q.1,OrderedOverlap.compileBanks q) with
  | none => simp [outcome] at candidate
  | some ts => exact fixed (shrink_after_cut outcome)

theorem fixed_no_period {q : Query} (fixed : ¬ (shrink q).2.length < q.2.length)
    {t : Table} (ht : t ∈ OrderedOverlap.compileBanks q) (nonempty : t.2 ≠ []) {v : Word} :
    ¬ PeriodQuotient.Period t.1.length t.2 v := by
  cases s : search (q.1,OrderedOverlap.compileBanks q) with
  | some ts => exact (fixed (shrink_after_cut s)).elim
  | none =>
    rw [shrink_eq_of_no_cut s] at fixed
    exact PeriodQuotient.no_decrease_period_free fixed ht nonempty

#print axioms shrink_models
#print axioms shrink_width
#print axioms shrink_scope
#print axioms fixed_no_cross_cover
#print axioms fixed_no_period
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover
