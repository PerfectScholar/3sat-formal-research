import ResidualAffineCoverAliasContactLearning

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector (triples triples_mem triples_length)

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

def covers (p : CNF Nat × Clause Nat) : Bool :=
  p.1.any fun s => s.all p.2.contains

theorem covers_exact {f : CNF Nat} {r : Clause Nat} :
    covers (f,r) = true ↔ ∃ s ∈ f,s ⊆ r := by
  simp only [covers,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  rfl

def fresh (f : CNF Nat) : CNF Nat :=
  (learned f).dedup.filter fun r => !covers (f,r)

theorem mem_fresh {f : CNF Nat} {r : Clause Nat} :
    r ∈ fresh f ↔ r ∈ learned f ∧ ¬ ∃ s ∈ f,s ⊆ r := by
  simp [fresh,Bool.eq_false_iff,covers_exact]

def advance (f : CNF Nat) : CNF Nat := f ++ fresh f

theorem advance_fixed_iff {f : CNF Nat} :
    advance f = f ↔ ∀ r ∈ learned f,∃ s ∈ f,s ⊆ r := by
  have empty : advance f = f ↔ fresh f = [] := by
    constructor
    · intro same
      have size := congrArg List.length same
      simp only [advance,List.length_append] at size
      exact List.length_eq_zero_iff.mp (by omega)
    · intro nil
      simp [advance,nil]
  rw [empty,List.eq_nil_iff_forall_not_mem]
  simp only [mem_fresh]
  constructor
  · intro no r hr
    exact not_not.mp (fun miss => no r ⟨hr,miss⟩)
  · intro yes r hr
    exact hr.2 (yes r hr.1)

private def write (t : SignedTriple) : Clause Nat := [t.1,t.2.1,t.2.2]

private def opposite (t : SignedTriple) : SignedTriple :=
  (t.1.negate,t.2.1.negate,t.2.2.negate)

private def catalog (f : CNF Nat) : CNF Nat :=
  ((triples f.distinctVars).flatMap signed).map write

def quota (f : CNF Nat) : Nat := (f.distinctVars.length ^ 3) * 8

private theorem catalog_length (f : CNF Nat) : (catalog f).length = quota f := by
  simp [catalog,quota,List.length_flatMap,triples_length,signed,bits,List.map_const']

private theorem uses_of_vars {f g : CNF Nat} (inside : g.vars ⊆ f.vars) {t : Triple}
    (used : Uses g t) : Uses f t :=
  ⟨CNF.mem_distinctVars.mpr (inside (CNF.mem_distinctVars.mp used.1)),
    CNF.mem_distinctVars.mpr (inside (CNF.mem_distinctVars.mp used.2.1)),
    CNF.mem_distinctVars.mpr (inside (CNF.mem_distinctVars.mp used.2.2))⟩

private theorem learned_info {f : CNF Nat} {r : Clause Nat} (hr : r ∈ learned f) :
    ∃ t : SignedTriple,r = write t ∧ Uses f (tagNames t) := by
  obtain ⟨t,seen,rfl⟩ := List.mem_map.mp hr
  exact ⟨opposite t,rfl,(refuted_exact.mp seen).1⟩

theorem learned_width {f : CNF Nat} {r : Clause Nat} (hr : r ∈ learned f) : r.length = 3 := by
  obtain ⟨t,rfl,_⟩ := learned_info hr
  rfl

theorem learned_distinct {f : CNF Nat} {r : Clause Nat} (hr : r ∈ learned f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨⟨⟨u,a⟩,⟨v,b⟩,⟨w,c⟩⟩,found,rfl⟩ := List.mem_map.mp hr
  have distinct := (refuted_exact.mp found).2.1
  simp only [distinctTags,tagNames,Bool.and_eq_true,bne_iff_ne] at distinct
  change [u,v,w].Nodup
  simp [distinct.1,distinct.2.1,distinct.2.2]

private theorem learned_in_catalog {f g : CNF Nat} (inside : g.vars ⊆ f.vars)
    {r : Clause Nat} (hr : r ∈ learned g) : r ∈ catalog f := by
  obtain ⟨t,rfl,uses⟩ := learned_info hr
  exact List.mem_map_of_mem (f := write)
    (List.mem_flatMap.mpr ⟨tagNames t,triples_mem.mpr (uses_of_vars inside uses),signed_mem.mpr rfl⟩)

private theorem literal_in_source {f : CNF Nat} {r : Clause Nat} (hr : r ∈ learned f)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ f.vars := by
  obtain ⟨⟨a,b,c⟩,rfl,uses⟩ := learned_info hr
  simp only [write,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact CNF.mem_distinctVars.mp uses.1
  · exact CNF.mem_distinctVars.mp uses.2.1
  · exact CNF.mem_distinctVars.mp uses.2.2

theorem advance_names (f : CNF Nat) : (advance f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,hl⟩
  · exact literal_in_source (mem_fresh.mp new).1 hl

theorem advance_eval (f : CNF Nat) (a : Nat → Bool) : (advance f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,advance,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩⟩
  have strengthened : (addLearned f).eval a = true := (addLearned_eval _ _).trans model
  exact (CNF.eval_eq_true_iff ..).mp strengthened r (List.mem_append_right _ (mem_fresh.mp hr).1)

private structure Bounded (f g : CNF Nat) : Prop where
  names : g.vars ⊆ f.vars
  added : ∃ extra : CNF Nat,g = f ++ extra ∧ extra.Nodup ∧ extra ⊆ catalog f

private theorem start (f : CNF Nat) : Bounded f f :=
  ⟨fun _ h => h,[],by simp⟩

private theorem bounded_advance {f g : CNF Nat} (h : Bounded f g) : Bounded f (advance g) := by
  obtain ⟨extra,shape,uniq,space⟩ := h.added
  refine ⟨fun _ seen => h.names (advance_names g seen),extra ++ fresh g,?_,?_,?_⟩
  · simp [advance,← List.append_assoc,← shape]
  · refine List.nodup_append.mpr ⟨uniq,(List.nodup_dedup _).filter _,?_⟩
    intro old hold new hnew eq
    subst new
    have present : old ∈ g := shape ▸ List.mem_append_right f hold
    exact (mem_fresh.mp hnew).2 ⟨old,present,fun _ h => h⟩
  · intro r seen
    exact (List.mem_append.mp seen).elim (fun hr => space hr)
      (fun hr => learned_in_catalog h.names (mem_fresh.mp hr).1)

private theorem bounded_length {f g : CNF Nat} (h : Bounded f g) :
    g.length ≤ f.length + quota f := by
  obtain ⟨extra,rfl,uniq,space⟩ := h.added
  rw [List.length_append,← catalog_length]
  exact Nat.add_le_add_left (List.Nodup.length_le_of_subset uniq space) _

private theorem strict_growth {g : CNF Nat} (changed : advance g ≠ g) : g.length < (advance g).length := by
  have nonempty : fresh g ≠ [] := fun nil => changed (by simp [advance,nil])
  have positive := List.length_pos_iff.mpr nonempty
  simpa only [advance,List.length_append] using Nat.lt_add_of_pos_right positive

private theorem stable_after {f g : CNF Nat} (n : Nat) (bound : Bounded f g)
    (enough : f.length + quota f - g.length ≤ n) : advance (advance^[n] g) = advance^[n] g := by
  induction n generalizing g with
  | zero =>
    by_contra changed
    have growth := strict_growth (g := g)
    have cap := bounded_length (bounded_advance bound)
    simp only [Function.iterate_zero, id_eq] at changed
    have greater := growth changed
    omega
  | succ n ih =>
    by_cases halt : advance g = g
    · simpa only [Function.iterate_fixed halt] using halt
    · have greater := strict_growth halt
      rw [Function.iterate_succ_apply]
      exact ih (bounded_advance bound) (by omega)

abbrev State := Bool × CNF Nat

def drive (s : State) : State :=
  if s.1 then s else
    let extra := fresh s.2
    (extra.isEmpty,s.2 ++ extra)

private theorem drive_tracks {s : State} (stopped : s.1 = true → advance s.2 = s.2) :
    (drive s).2 = advance s.2 ∧ ((drive s).1 = true → advance (drive s).2 = (drive s).2) := by
  cases flag : s.1
  · simp only [drive,flag,Bool.false_eq_true,ite_false,List.isEmpty_iff]
    exact ⟨rfl,fun nil => by simp [advance,nil]⟩
  · simp [drive,flag,stopped flag]

theorem drive_iterate (f : CNF Nat) (n : Nat) :
    (drive^[n] (false,f)).2 = advance^[n] f ∧
      ((drive^[n] (false,f)).1 = true → advance (drive^[n] (false,f)).2 = (drive^[n] (false,f)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have tracked := drive_tracks ih.2
    exact ⟨tracked.1.trans (congrArg advance ih.1),tracked.2⟩

def close (f : CNF Nat) : CNF Nat := (drive^[quota f] (false,f)).2

theorem close_iterate (f : CNF Nat) : close f = advance^[quota f] f :=
  (drive_iterate f _).1

theorem close_fixed (f : CNF Nat) : advance (close f) = close f := by
  rw [close_iterate]
  exact stable_after (quota f) (start f) (by omega)

theorem close_eval (f : CNF Nat) (a : Nat → Bool) : (close f).eval a = f.eval a := by
  rw [close_iterate]
  generalize quota f = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',advance_eval,ih]

private theorem iterate_bound (f : CNF Nat) (n : Nat) : Bounded f (advance^[n] f) := by
  induction n with
  | zero => exact start f
  | succ n ih => rw [Function.iterate_succ_apply']; exact bounded_advance ih

theorem iterate_names (f : CNF Nat) (n : Nat) : (advance^[n] f).vars ⊆ f.vars :=
  (iterate_bound f n).names

theorem iterate_length (f : CNF Nat) (n : Nat) : (advance^[n] f).length ≤ f.length + quota f :=
  bounded_length (iterate_bound f n)

theorem iterate_width (f : CNF Nat) (n w : Nat) (three : 3 ≤ w)
    (width : ∀ r ∈ f,(r : Clause Nat).length ≤ w) :
    ∀ r ∈ advance^[n] f,r.length ≤ w := by
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    exact (List.mem_append.mp hr).elim (ih r)
      (fun new => (learned_width (mem_fresh.mp new).1).symm ▸ three)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure
