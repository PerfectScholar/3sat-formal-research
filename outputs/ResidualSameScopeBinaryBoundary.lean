import ResidualSameScopeBinaryLeafSolve

/-! Replace a table by its exact projection onto the variables used by
other tables. The projection keeps a binary constraint even when its
two names are observed by different surviving scopes. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 9500
set_option maxHeartbeats 3300000

def shared (rest : Tables) (v : Nat) : Bool := rest.any fun u => u.1.contains v

def projectWord (keep : Nat → Bool) (ns : Names) (w : List Bool) : List Bool :=
  ((ns.zip w).filter fun pair => keep pair.1).map Prod.snd

def summary (rest : Tables) (t : Table) : Table :=
  (t.1.filter (shared rest),t.2.map (projectWord (shared rest) t.1))

def reducible (ts : Tables) (t : Table) : Bool :=
  decide ((summary (Leaf.strip ts t) t).1.length < t.1.length)

def pick (ts : Tables) : Option Table := ts.find? (reducible ts)

def replace (ts : Tables) (t : Table) : Tables :=
  ts.map fun u => if u == t then summary (Leaf.strip ts t) t else u

def advance (ts : Tables) : Tables := (pick ts).elim ts (replace ts)

def mass (ts : Tables) : Nat := (ts.flatMap Prod.fst).length

def reduce (ts : Tables) : Tables := advance^[mass ts] ts

theorem projectWord_sublist (keep : Nat → Bool) (ns : Names) (w : List Bool) :
    (projectWord keep ns w).Sublist w := by
  induction ns generalizing w with
  | nil => simp [projectWord]
  | cons n ns ih =>
    cases w with
    | nil => simp [projectWord]
    | cons b w =>
      cases h : keep n
      · simpa [projectWord,h] using (ih w).cons b
      · simpa [projectWord,h] using (ih w).cons_cons b

theorem projectWord_value (keep : Nat → Bool) (ns : Names) (w : List Bool) {v : Nat}
    (used : v ∈ ns) (visible : keep v = true) :
    value (ns.filter keep) (projectWord keep ns w) v = value ns w v := by
  induction ns generalizing w with
  | nil => simp at used
  | cons n ns ih =>
    cases w with
    | nil => simp [projectWord,value]
    | cons b w =>
      by_cases eq : n = v
      · subst n
        simp [projectWord,value,visible]
      · have seen : v ∈ ns := (List.mem_cons.mp used).resolve_left (Ne.symm eq)
        cases h : keep n
        · simpa [projectWord,value,List.idxOf_cons,h,eq,Ne.symm eq] using ih w seen
        · simpa [projectWord,value,List.idxOf_cons,h,eq,Ne.symm eq] using ih w seen

theorem summary_names {rest : Tables} {t : Table} {v : Nat} :
    v ∈ (summary rest t).1 ↔ v ∈ t.1 ∧ ∃ u ∈ rest,v ∈ u.1 := by
  simp [summary,shared,List.any_eq_true]

theorem summary_fits {rest : Tables} {t : Table} {a : Nat → Bool} :
    Fits (summary rest t) a ↔ ∃ w ∈ t.2,∀ v ∈ (summary rest t).1,value t.1 w v = a v := by
  constructor
  · rintro ⟨reduced,listed,agrees⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp listed
    exact ⟨w,hw,fun v seen => (projectWord_value _ _ _ (List.mem_filter.mp seen).1
      (List.mem_filter.mp seen).2).symm.trans (agrees v seen)⟩
  · rintro ⟨w,hw,agrees⟩
    exact ⟨_,List.mem_map_of_mem hw,fun v seen => (projectWord_value _ _ _ (List.mem_filter.mp seen).1
      (List.mem_filter.mp seen).2).trans (agrees v seen)⟩

private theorem replace_holds {ts : Tables} {t : Table} (used : t ∈ ts) {a : Nat → Bool} :
    Holds (replace ts t) a ↔ Fits (summary (Leaf.strip ts t) t) a ∧ Holds (Leaf.strip ts t) a := by
  constructor
  · intro model
    constructor
    · have h := model _ (List.mem_map_of_mem (f := fun u => if u == t then summary (Leaf.strip ts t) t else u) used)
      simpa using h
    · intro u hu
      obtain ⟨old,unlike⟩ := List.mem_filter.mp hu
      have ne : u ≠ t := by simpa using unlike
      have h := model _ (List.mem_map_of_mem (f := fun u => if u == t then summary (Leaf.strip ts t) t else u) old)
      simpa [ne] using h
  · rintro ⟨projected,rest⟩ u hu
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hu
    by_cases same : old = t
    · simp [same,projected]
    · simpa [same] using rest old (List.mem_filter.mpr ⟨listed,by simp [same]⟩)

theorem replace_lifts {ts : Tables} {t : Table} (used : t ∈ ts) (a : Nat → Bool) :
    Holds (replace ts t) a ↔
      ∃ b : Nat → Bool,Leaf.Keeps (Leaf.strip ts t) b a ∧ Holds ts b := by
  constructor
  · intro model
    obtain ⟨hit,rest⟩ := (replace_holds used).mp model
    obtain ⟨w,hw,agrees⟩ := summary_fits.mp hit
    let b := fun v => if v ∈ t.1 then value t.1 w v else a v
    have retained : Leaf.Keeps (Leaf.strip ts t) b a := by
      intro u hu v hv
      by_cases inside : v ∈ t.1
      · have seen := summary_names.mpr ⟨inside,u,hu,hv⟩
        simp [b,inside,agrees v seen]
      · simp [b,inside]
    refine ⟨b,retained,?_⟩
    intro u hu
    by_cases same : u = t
    · subst u
      exact ⟨w,hw,by intro v hv; simp [b,hv]⟩
    · have old : u ∈ Leaf.strip ts t := List.mem_filter.mpr ⟨hu,by simp [same]⟩
      obtain ⟨word,listed,match_⟩ := rest u old
      exact ⟨word,listed,fun v hv => (match_ v hv).trans (retained u old v hv).symm⟩
  · rintro ⟨b,retained,model⟩
    apply (replace_holds used).mpr
    obtain ⟨w,hw,agrees⟩ := model t used
    refine ⟨summary_fits.mpr ⟨w,hw,?_⟩,?_⟩
    · intro v seen
      obtain ⟨inside,u,hu,hv⟩ := summary_names.mp seen
      exact (agrees v inside).trans (retained u hu v hv)
    · intro u hu
      obtain ⟨word,listed,match_⟩ := model u (List.mem_filter.mp hu).1
      exact ⟨word,listed,fun v hv => (match_ v hv).trans (retained u hu v hv)⟩

theorem replace_sat {ts : Tables} {t : Table} (used : t ∈ ts) :
    (∃ a : Nat → Bool,Holds (replace ts t) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,h⟩ := (replace_lifts used a).mp model
    exact ⟨b,h⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(replace_lifts used a).mpr ⟨a,fun _ _ _ _ => rfl,model⟩⟩

theorem advance_sat (ts : Tables) :
    (∃ a : Nat → Bool,Holds (advance ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  cases h : pick ts with
  | none => simp [advance,h]
  | some t => simpa [advance,h] using replace_sat (List.mem_of_find?_eq_some h)

theorem reduce_sat (ts : Tables) :
    (∃ a : Nat → Bool,Holds (reduce ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  have byRounds (n : Nat) : (∃ a : Nat → Bool,Holds (advance^[n] ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]
  exact byRounds (mass ts)

private theorem mass_cons (t : Table) (ts : Tables) : mass (t :: ts) = t.1.length + mass ts := by
  simp [mass]

private theorem mass_map_le (update : Table → Table) (ts : Tables)
    (bounded : ∀ t ∈ ts,(update t).1.length ≤ t.1.length) :
    mass (ts.map update) ≤ mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,mass_cons,mass_cons]
    exact Nat.add_le_add (bounded t (by simp)) (ih fun u hu => bounded u (by simp [hu]))

private theorem mass_map_lt (update : Table → Table) (ts : Tables)
    (bounded : ∀ t ∈ ts,(update t).1.length ≤ t.1.length) {t : Table} (used : t ∈ ts)
    (shrinks : (update t).1.length < t.1.length) : mass (ts.map update) < mass ts := by
  induction ts with
  | nil => simp at used
  | cons u ts ih =>
    rw [List.map_cons,mass_cons,mass_cons]
    have tail : ∀ v ∈ ts,(update v).1.length ≤ v.1.length := fun v hv => bounded v (by simp [hv])
    rcases List.mem_cons.mp used with rfl | later
    · exact Nat.add_lt_add_of_lt_of_le shrinks (mass_map_le update ts tail)
    · exact Nat.add_lt_add_of_le_of_lt (bounded u (by simp)) (ih tail later)

theorem advance_progress {ts : Tables} {t : Table} (got : pick ts = some t) :
    mass (advance ts) < mass ts := by
  have smaller := of_decide_eq_true (List.find?_some (p := reducible ts) got)
  rw [advance,got]
  change mass (replace ts t) < mass ts
  apply mass_map_lt _ _ _ (List.mem_of_find?_eq_some got)
  · simpa using smaller
  · intro u _
    by_cases same : u = t
    · simpa [same] using Nat.le_of_lt smaller
    · simp [same]

theorem reduce_stops (ts : Tables) : pick (reduce ts) = none := by
  have finish (n : Nat) (cur : Tables) (bound : mass cur ≤ n) : pick (advance^[n] cur) = none := by
    induction n generalizing cur with
    | zero =>
      change pick cur = none
      cases got : pick cur with
      | none => rfl
      | some t => have := advance_progress got; omega
    | succ n ih =>
      cases got : pick cur with
      | none =>
        have fixed : advance cur = cur := by simp [advance,got]
        rwa [Function.iterate_fixed fixed]
      | some t =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have := advance_progress got; omega)
  exact finish _ _ le_rfl

theorem advance_small {ts : Tables} (small : Small ts) : Small (advance ts) := by
  cases got : pick ts with
  | none => simpa [advance,got] using small
  | some t =>
    simp only [advance,got,Option.elim_some,Small,replace] at *
    intro u hu
    obtain ⟨old,h,rfl⟩ := List.mem_map.mp hu
    by_cases same : old = t
    · have kept : t ∈ ts := same ▸ h
      simpa [same,summary] using (List.length_filter_le (shared (Leaf.strip ts t)) t.1).trans (small _ kept)
    · simpa [same] using small _ h

theorem reduce_small {ts : Tables} (small : Small ts) : Small (reduce ts) := by
  unfold reduce
  generalize mass ts = n
  induction n with
  | zero => exact small
  | succ n ih => rw [Function.iterate_succ_apply']; exact advance_small ih

end CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

