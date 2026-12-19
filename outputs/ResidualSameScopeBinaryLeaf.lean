import ResidualSameScopeBinaryClosureSolve

/-! Remove a scope whose entire overlap with the remaining scopes is binary
and is covered by a single remaining scope. The original fixed point
provides the agreement guarantee throughout the removal sequence. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

def strip (ts : Tables) (t : Table) : Tables := ts.filter (· != t)

def sharedNames (rest : Tables) (t : Table) : Names :=
  t.1.dedup.filter fun v => rest.any fun u => u.1.contains v

def anchored (rest : Tables) (ns : Names) : Bool :=
  rest.any fun u => ns.all u.1.contains

def removable (rest : Tables) (t : Table) : Bool :=
  let ns := sharedNames rest t
  ns.isEmpty || (decide (ns.length ≤ 2) && anchored rest ns)

def pick (ts : Tables) : Option Table := ts.find? fun t => removable (strip ts t) t

def prune (ts : Tables) : Tables := (pick ts).elim ts (strip ts)

def peel (ts : Tables) : Tables := prune^[ts.length] ts

def Keeps (ts : Tables) (next prior : Nat → Bool) : Prop :=
  ∀ t ∈ ts,∀ v ∈ t.1,next v = prior v

private def paste (t : Table) (w : List Bool) (a : Nat → Bool) (v : Nat) : Bool :=
  if t.1.contains v then value t.1 w v else a v

theorem sharedNames_exact {rest : Tables} {t : Table} {v : Nat} :
    v ∈ sharedNames rest t ↔ v ∈ t.1 ∧ ∃ u ∈ rest,v ∈ u.1 := by
  simp only [sharedNames,List.mem_filter,List.mem_dedup,List.any_eq_true,List.contains_iff_mem]

theorem anchored_exact {rest : Tables} {ns : Names} :
    anchored rest ns = true ↔ ∃ u ∈ rest,ns ⊆ u.1 := by
  simp [anchored,List.any_eq_true,List.all_eq_true,List.subset_def]

theorem removable_exact {rest : Tables} {t : Table} :
    removable rest t = true ↔
      sharedNames rest t = [] ∨ ((sharedNames rest t).length ≤ 2 ∧ ∃ u ∈ rest,sharedNames rest t ⊆ u.1) := by
  simp only [removable,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,anchored_exact]

private theorem fitting_of_keeps {ts : Tables} {a b : Nat → Bool}
    (agree : Keeps ts b a) (model : Holds ts b) : Holds ts a := by
  intro t used
  obtain ⟨w,kept,same⟩ := model t used
  exact ⟨w,kept,fun v seen => (same v seen).trans (agree t used v seen)⟩

private theorem choose_word {root rest : Tables} (fixed : step root = root) (inside : rest ⊆ root)
    {t : Table} (source : t ∈ root) (live : t.2 ≠ []) (good : removable rest t = true)
    {a : Nat → Bool} (model : Holds rest a) :
    ∃ w ∈ t.2,∀ v ∈ sharedNames rest t,value t.1 w v = a v := by
  rcases removable_exact.mp good with disjoint | ⟨thin,u,listed,parent⟩
  · obtain ⟨w,used⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨w,used,by simp [disjoint]⟩
  · obtain ⟨w,used,same⟩ := model u listed
    obtain ⟨new,retained,match_⟩ := closed_words_agree_on_binary_overlap fixed (inside listed) source thin
      parent (fun _ hv => (sharedNames_exact.mp hv).1) used
    exact ⟨new,retained,fun v hv => (match_ v hv).trans (same v (parent hv))⟩

theorem leaf_projection_exact {root : Tables} (fixed : step root = root)
    {rest : Tables} (inside : rest ⊆ root) {t : Table} (source : t ∈ root) (live : t.2 ≠ [])
    (good : removable rest t = true) (a : Nat → Bool) :
    Holds rest a ↔ ∃ b : Nat → Bool,Keeps rest b a ∧ Fits t b ∧ Holds rest b := by
  refine ⟨?_,fun ⟨b,same,_,model⟩ => fitting_of_keeps same model⟩
  intro model
  obtain ⟨w,used,agree⟩ := choose_word fixed inside source live good model
  let b := paste t w a
  have kept : Keeps rest b a := by
    intro u listed v hv
    by_cases h : v ∈ t.1
    · have tied := sharedNames_exact.mpr ⟨h,u,listed,hv⟩
      simpa [b,paste,h] using agree v tied
    · simp [b,paste,h]
  have final : Fits t b := ⟨w,used,fun v hv => by simp [b,paste,hv]⟩
  exact ⟨b,kept,final,fitting_of_keeps (fun u hu v hv => (kept u hu v hv).symm) model⟩

theorem strip_sublist (ts : Tables) (t : Table) : (strip ts t).Sublist ts := List.filter_sublist

theorem prune_sublist (ts : Tables) : (prune ts).Sublist ts := by
  cases got : pick ts with
  | none => simp [prune,got]
  | some t => simpa [prune,got] using strip_sublist ts t

theorem rounds_sublist (ts : Tables) (n : Nat) : ((prune^[n]) ts).Sublist ts := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (prune_sublist _).trans ih

theorem prune_progress {ts : Tables} {t : Table} (got : pick ts = some t) :
    (prune ts).length < ts.length := by
  have used : t ∈ ts := List.mem_of_find?_eq_some got
  apply lt_of_le_of_ne (prune_sublist ts).length_le
  intro same
  have unchanged := (prune_sublist ts).eq_of_length same
  have no : t ∉ prune ts := by simp [prune,got,strip]
  exact no (unchanged.symm ▸ used)

theorem peel_stops (ts : Tables) : pick (peel ts) = none := by
  have fixed (n : Nat) (curr : Tables) (bound : curr.length ≤ n) : pick (prune^[n] curr) = none := by
    induction n generalizing curr with
    | zero =>
      change pick curr = none
      have nil : curr = [] := List.length_eq_zero_iff.mp (by omega)
      rw [nil]
      rfl
    | succ n ih =>
      cases got : pick curr with
      | none =>
        have still : prune curr = curr := by simp [prune,got]
        rw [Function.iterate_fixed still]
        exact got
      | some t =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have := prune_progress got; omega)
  exact fixed _ _ le_rfl

private theorem prune_lift {root ts : Tables} (fixed : step root = root) (inside : ts ⊆ root)
    (live : ∀ t ∈ root,t.2 ≠ []) {a : Nat → Bool} (model : Holds (prune ts) a) :
    ∃ b : Nat → Bool,Keeps (prune ts) b a ∧ Holds ts b := by
  cases got : pick ts with
  | none => exact ⟨a,fun _ _ _ _ => rfl,by simpa [prune,got] using model⟩
  | some t =>
    have source := inside (List.mem_of_find?_eq_some got)
    have chosen := List.find?_some (p := fun u => removable (strip ts u) u) got
    have kept : Holds (strip ts t) a := by simpa [prune,got] using model
    obtain ⟨b,same,added,rest⟩ := (leaf_projection_exact fixed
      (fun _ used => inside ((strip_sublist ts t).subset used)) source (live t source) chosen a).mp kept
    refine ⟨b,by simpa [prune,got] using same,?_⟩
    intro u used
    by_cases eq : u = t
    · exact eq.symm ▸ added
    · exact rest u (List.mem_filter.mpr ⟨used,by simp [eq]⟩)

theorem peel_exact {ts : Tables} (fixed : step ts = ts) (live : ∀ t ∈ ts,t.2 ≠ []) (a : Nat → Bool) :
    Holds (peel ts) a ↔ ∃ b : Nat → Bool,Keeps (peel ts) b a ∧ Holds ts b := by
  refine ⟨?_,?_⟩
  · have restore (n : Nat) (u : Nat → Bool) (holds : Holds (prune^[n] ts) u) :
        ∃ v : Nat → Bool,Keeps (prune^[n] ts) v u ∧ Holds ts v := by
      induction n generalizing u with
      | zero => exact ⟨u,fun _ _ _ _ => rfl,holds⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply'] at holds ⊢
        obtain ⟨working,keep,prior⟩ := prune_lift fixed (rounds_sublist ts n).subset live holds
        obtain ⟨v,back,original⟩ := ih working prior
        exact ⟨v,fun t used name pv =>
          (back t ((prune_sublist _).subset used) name pv).trans (keep t used name pv),original⟩
    exact restore ts.length a
  · rintro ⟨b,same,model⟩
    exact fitting_of_keeps same (fun t used => model t ((rounds_sublist ts ts.length).subset used))

end CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

