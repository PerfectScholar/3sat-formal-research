import ResidualProbeNative

/-! Compute the name support that can take part in unit propagation before choosing pin values. -/
namespace CanonicalResidual.Probe.SupportClosure

open Cslib.Logic.PL

abbrev Names := List Nat
abbrev Input := CNF Nat × Names
abbrev Frame := CNF Nat × Names
abbrev State := Frame × Names

def missing (s : Names) (r : Clause Nat) : Names :=
  ((r.map Prod.fst).filter fun v => !s.contains v).dedup

theorem missing_iff {s : Names} {r : Clause Nat} {v : Nat} :
    v ∈ missing s r ↔ v ∈ r.map Prod.fst ∧ v ∉ s := by
  simp [missing,List.mem_filter]

def proposal (s : Names) (r : Clause Nat) : Names :=
  let off := missing s r
  if off.length ≤ 1 then off else []

def proposals (f : CNF Nat) (s : Names) : Names := f.flatMap (proposal s)

def grow (d : Frame) (s : Names) : Names :=
  let found := proposals d.1 s
  d.2.filter fun v => s.contains v || found.contains v

def inventory (q : Input) : Names := (q.2 ++ q.1.vars).dedup

def prepare (q : Input) : State :=
  let u := inventory q
  ((q.1,u),u.filter q.2.contains)

def tick (s : State) : State := (s.1,grow s.1 s.2)

abbrev CachedState := State × Bool

def walk (s : CachedState) : CachedState :=
  if s.2 then s else
    let next := tick s.1
    (next,next.2 == s.1.2)

def close (q : Input) : Names := ((walk^[(inventory q).length] (prepare q,false)).1).2

theorem walk_stops (s : State) : walk (s,true) = (s,true) := rfl

private theorem walk_step (s : CachedState) (ready : s.2 = true → tick s.1 = s.1) :
    (walk s).1 = tick s.1 ∧ ((walk s).2 = true → tick (walk s).1 = (walk s).1) := by
  rcases s with ⟨s,b⟩
  cases b
  · constructor
    · rfl
    · intro marked
      have sameScope : (tick s).2 = s.2 := by simpa [walk] using marked
      have same : tick s = s := Prod.ext rfl sameScope
      simp [walk,same]
  · have same := ready rfl
    simp [walk,same]

private theorem walk_projection (q : Input) (n : Nat) :
    (walk^[n] (prepare q,false)).1 = tick^[n] (prepare q) ∧
      ((walk^[n] (prepare q,false)).2 = true → tick (walk^[n] (prepare q,false)).1 = (walk^[n] (prepare q,false)).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have next := walk_step _ ih.2
    exact ⟨next.1.trans (congrArg tick ih.1),next.2⟩

theorem close_projection_tick (q : Input) : close q = (tick^[(inventory q).length] (prepare q)).2 :=
  congrArg Prod.snd (walk_projection q (inventory q).length).1

def Closed (f : CNF Nat) (s : Names) : Prop :=
  ∀ r ∈ f, (missing s r).length ≤ 1 → missing s r = []

theorem grow_sublist (d : Frame) (s : Names) : (grow d s).Sublist d.2 := List.filter_sublist

theorem grow_keeps {d : Frame} {s : Names} (h : s.Sublist d.2) : s.Sublist (grow d s) := by
  let test (v : Nat) := s.contains v || (proposals d.1 s).contains v
  have kept : s.filter test = s := List.filter_eq_self.mpr fun v hv =>
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hv))
  have result := h.filter test
  rw [kept] at result
  exact result

private theorem close_projection (q : Input) (n : Nat) :
    (tick^[n] (prepare q)).1 = (q.1,inventory q) ∧
    (tick^[n] (prepare q)).2 = (grow (q.1,inventory q))^[n] ((inventory q).filter q.2.contains) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨ih.1,by simp only [tick,ih.1,ih.2]⟩

theorem grow_eventually_fixed (d : Frame) {s : Names} (sub : s.Sublist d.2) {n : Nat}
    (fuel : d.2.length ≤ s.length+n) : grow d ((grow d)^[n] s) = (grow d)^[n] s := by
  induction n generalizing s with
  | zero =>
    have longer := (grow_keeps sub).length_le
    have cap := (grow_sublist d s).length_le
    exact ((grow_keeps sub).eq_of_length (by omega)).symm
  | succ n ih =>
    by_cases h : grow d s = s
    · simpa only [Function.iterate_fixed h] using h
    have lt : s.length < (grow d s).length := by
      have keep := grow_keeps sub
      have le := keep.length_le
      by_contra! tie
      exact h (keep.eq_of_length (by omega)).symm
    rw [Function.iterate_succ_apply]
    exact ih (grow_sublist d s) (by omega)

theorem close_keeps (q : Input) : q.2 ⊆ close q := by
  let d := (q.1,inventory q)
  let base := (inventory q).filter q.2.contains
  have extending (k : Nat) : ((grow d)^[k] base).Sublist d.2 ∧ base ⊆ (grow d)^[k] base := by
    induction k with
    | zero => exact ⟨List.filter_sublist,fun _ h => h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨grow_sublist _ _,fun _ h => (grow_keeps ih.1).subset (ih.2 h)⟩
  rw [close_projection_tick,(close_projection q _).2]
  intro v hv
  exact (extending _).2 (List.mem_filter.mpr
    ⟨List.mem_dedup.mpr (List.mem_append_left _ hv),List.contains_iff_mem.mpr hv⟩)

theorem close_closed (q : Input) : Closed q.1 (close q) := by
  have stable : grow (q.1,inventory q) (close q) = close q := by
    rw [close_projection_tick,(close_projection q _).2]
    apply grow_eventually_fixed _ List.filter_sublist
    change (inventory q).length ≤ ((inventory q).filter q.2.contains).length + (inventory q).length
    omega
  intro r hr cap
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨appears,off⟩ := missing_iff.mp hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp appears
  have accessible : l.1 ∈ inventory q := List.mem_dedup.mpr
    (List.mem_append_right _ (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))
  have offered : l.1 ∈ proposals q.1 (close q) := List.mem_flatMap.mpr
    ⟨r,hr,by simpa [proposal,cap] using hv⟩
  apply off
  rw [← stable]
  exact List.mem_filter.mpr ⟨accessible,Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr offered))⟩

theorem missing_length_antitone {s t : Names} (included : s ⊆ t) (r : Clause Nat) :
    (missing t r).length ≤ (missing s r).length := by
  have sub : (missing t r).toFinset ⊆ (missing s r).toFinset := by
    intro v hv
    obtain ⟨occurs,off⟩ := missing_iff.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (missing_iff.mpr ⟨occurs,fun h => off (included h)⟩)
  have ht : (missing t r).Nodup := List.nodup_dedup _
  have hs : (missing s r).Nodup := List.nodup_dedup _
  simpa only [List.toFinset_card_of_nodup ht,List.toFinset_card_of_nodup hs] using Finset.card_le_card sub

theorem close_least (q : Input) {s : Names} (closed : Closed q.1 s) (seeded : q.2 ⊆ s) : close q ⊆ s := by
  have advancing {g : Names} (inside : g ⊆ s) : grow (q.1,inventory q) g ⊆ s := by
    intro v hv
    have near := (List.mem_filter.mp hv).2
    rcases Bool.or_eq_true_iff.mp near with prior | recent
    · exact inside (List.contains_iff_mem.mp prior)
    · obtain ⟨r,hr,added⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp recent)
      by_cases small : (missing g r).length ≤ 1
      · have appears := (missing_iff.mp (by simpa [proposal,small] using added)).1
        by_contra off
        have escapes := missing_iff.mpr ⟨appears,off⟩
        rw [closed r hr ((missing_length_antitone inside r).trans small)] at escapes
        simp at escapes
      · simp [proposal,small] at added
  have bounded (k : Nat) : ((grow (q.1,inventory q))^[k] ((inventory q).filter q.2.contains)) ⊆ s := by
    induction k with
    | zero => exact fun _ h => seeded (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    | succ k ih => rw [Function.iterate_succ_apply']; exact advancing ih
  rw [close_projection_tick,(close_projection q _).2]
  exact bounded _

def internal (f : CNF Nat) (s : Names) : CNF Nat := f.filter fun r => r.all fun l => s.contains l.1

theorem internal_iff {f : CNF Nat} {s : Names} {r : Clause Nat} :
    r ∈ internal f s ↔ r ∈ f ∧ ∀ l ∈ r,l.1 ∈ s := by
  simp [internal,List.mem_filter,List.all_eq_true]

def focus (q : Input) : CNF Nat := internal q.1 (close q)

private theorem carries_source {f : CNF Nat} {pins : Clause Nat} {r : Clause Nat}
    (used : r ∈ f.restrictList pins) : ∃ src ∈ f,
      (∀ g : CNF Nat, src ∈ g → r ∈ g.restrictList pins) ∧
      ∀ l ∈ src,l.1 ∉ pins.map Prod.fst → l ∈ r := by
  induction pins generalizing f r with
  | nil => exact ⟨r,used,fun _ h => h,fun _ h _ => h⟩
  | cons pin rest ih =>
    obtain ⟨mid,hm,supply,retained⟩ := ih (f := f.restrict pin.1 pin.2) used
    obtain ⟨old,ho,off,eq⟩ := CNF.mem_restrict.mp hm
    refine ⟨old,ho,fun g h => supply _ (CNF.mem_restrict.mpr ⟨old,h,off,eq⟩),?_⟩
    intro l hl free
    have pinFree : l.1 ≠ pin.1 := fun same => free (List.mem_cons.mpr (.inl same))
    have unequal : l ≠ (pin.1,!pin.2) := by
      intro same
      have name := congrArg (fun p : Literal Nat => p.1) same
      exact pinFree name
    have remain : l ∈ mid := by rw [← eq]; exact List.mem_filter.mpr ⟨hl,bne_iff_ne.mpr unequal⟩
    exact retained l remain (fun h => free (List.mem_cons_of_mem _ h))

private theorem retains_short {f : CNF Nat} {s : Names} (closed : Closed f s)
    {pins : Clause Nat} (planted : ∀ l ∈ pins,l.1 ∈ s) {r : Clause Nat}
    (used : r ∈ f.restrictList pins) (short : r.length ≤ 1) :
    r ∈ (internal f s).restrictList pins ∧ ∀ l ∈ r,l.1 ∈ s := by
  obtain ⟨src,source,supply,preserved⟩ := carries_source used
  have count : (missing s src).length ≤ 1 := by
    have sub : (missing s src).toFinset ⊆ (r.map Prod.fst).toFinset := by
      intro v hv
      obtain ⟨live,out⟩ := missing_iff.mp (List.mem_toFinset.mp hv)
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp live
      have free : l.1 ∉ pins.map Prod.fst := by
        intro same
        obtain ⟨pin,hp,eq⟩ := List.mem_map.mp same
        exact out (eq ▸ planted pin hp)
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (preserved l hl free))
    have size := (Finset.card_le_card sub).trans (List.toFinset_card_le (r.map Prod.fst))
    have distinct : (missing s src).Nodup := List.nodup_dedup _
    rw [List.toFinset_card_of_nodup distinct,List.length_map] at size
    exact size.trans short
  have inScope (l : Literal Nat) (hl : l ∈ src) : l.1 ∈ s := by
    by_contra off
    have impossible := missing_iff.mpr ⟨List.mem_map_of_mem hl,off⟩
    rw [closed src source count] at impossible
    simp at impossible
  have kept := supply _ (internal_iff.mpr ⟨source,inScope⟩)
  refine ⟨kept,?_⟩
  have restrictInside (g : CNF Nat) (path : Clause Nat) (all : ∀ c ∈ g, ∀ lit ∈ c,lit.1 ∈ s) :
      ∀ c ∈ g.restrictList path,∀ lit ∈ c,lit.1 ∈ s := by
    induction path generalizing g with
    | nil => exact all
    | cons p rest ih =>
      apply ih
      intro c hc lit appear
      obtain ⟨old,ho,_,rfl⟩ := CNF.mem_restrict.mp hc
      exact all old ho lit (List.mem_filter.mp appear).1
  exact restrictInside _ _ (fun c hc => (internal_iff.mp hc).2) r kept

private theorem restrict_snoc (f : CNF Nat) (pins : Clause Nat) (l : Literal Nat) :
    f.restrictList (pins ++ [l]) = (f.restrictList pins).restrict l.1 l.2 := by
  induction pins generalizing f with
  | nil => rfl
  | cons p rest ih => exact ih (f.restrict p.1 p.2)

private theorem trace_internal {f : CNF Nat} {s : Names} (closed : Closed f s)
    {k : Nat} {g : CNF Nat} (trace : Trace k g) (zero : k = 0) (pins : Clause Nat)
    (source : g = f.restrictList pins) (planted : ∀ l ∈ pins,l.1 ∈ s) : Trace 0 ((internal f s).restrictList pins) := by
  induction trace generalizing pins with
  | empty used =>
    exact .empty (retains_short closed planted (source ▸ used) (by decide)).1
  | unit l used _ ih =>
    obtain ⟨kept,inside⟩ := retains_short closed planted (source ▸ used) (by simp)
    apply Trace.unit l kept
    have placed : ∀ p ∈ pins ++ [l],p.1 ∈ s := by
      intro p hp
      rcases List.mem_append.mp hp with old | next
      · exact planted p old
      · exact inside p next
    have next := ih zero (pins ++ [l]) (by rw [restrict_snoc,source]) placed
    simpa only [restrict_snoc] using next
  | split => omega

theorem scan_internal_eq {f : CNF Nat} {s : Names} (closed : Closed f s)
    (pins : Clause Nat) (planted : ∀ l ∈ pins,l.1 ∈ s) :
    Probe.scan 0 ((internal f s).restrictList pins) = Probe.scan 0 (f.restrictList pins) := by
  apply Bool.eq_iff_iff.mpr
  rw [Probe.scan_iff,Probe.scan_iff]
  constructor
  · intro h
    have sub (g h : CNF Nat) (ps : Clause Nat) (le : g ⊆ h) : g.restrictList ps ⊆ h.restrictList ps := by
      induction ps generalizing g h with
      | nil => exact le
      | cons p rest ih => exact ih _ _ (Probe.restrict_mono le p.1 p.2)
    exact h.mono (sub _ _ _ fun _ hr => (internal_iff.mp hr).1)
  · intro h
    exact trace_internal closed h rfl pins rfl planted

theorem scan_focus_eq (q : Input) (pins : Clause Nat) (planted : ∀ l ∈ pins,l.1 ∈ q.2) :
    Probe.scan 0 ((focus q).restrictList pins) = Probe.scan 0 (q.1.restrictList pins) :=
  scan_internal_eq (close_closed q) pins (fun l h => close_keeps q (planted l h))

end CanonicalResidual.Probe.SupportClosure
