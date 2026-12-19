import ResidualChoiceAffinePairBinaryReplay

/-! Partial assignments on which unit propagation has no next move. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay

open Cslib.Logic.PL

abbrev Lit := Literal Nat
abbrev Partial := Nat → Option Bool

def kept (a : Partial) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => a l.1 != some (!l.2)

def RowOpen (a : Partial) (r : Clause Nat) : Prop :=
  (∃ l ∈ r, a l.1 = some l.2) ∨ 2 ≤ (kept a r).length

def Open (a : Partial) (f : CNF Nat) : Prop := ∀ r ∈ f, RowOpen a r

def pin (a : Partial) (l : Lit) : Partial :=
  fun v => if v = l.1 then some l.2 else a v

theorem not_fixed_name {r : Clause Nat} {l k : Lit} (miss : l ∉ r)
    (hk : k ∈ r.filter (· ≠ Unate.flip l)) : k.1 ≠ l.1 := by
  obtain ⟨v,b⟩ := l
  obtain ⟨w,c⟩ := k
  have h := List.mem_filter.mp hk
  intro same
  change w = v at same
  subst w
  cases b <;> cases c <;> simp_all [Unate.flip]

private theorem row_transfer {a b : Partial} {r q : Clause Nat} (sub : q.Sublist r)
    (same : ∀ l ∈ q, a l.1 = b l.1) (good : RowOpen a q) : RowOpen b r := by
  rcases good with ⟨l,hl,yes⟩ | stays
  · exact Or.inl ⟨l,sub.subset hl,(same l hl).symm.trans yes⟩
  · apply Or.inr
    have sameFilter : kept a q = kept b q := by
      apply List.filter_congr
      intro l hl
      rw [same l hl]
    exact stays.trans (sameFilter ▸ (sub.filter _).length_le)

theorem open_pin {a : Partial} {f : CNF Nat} (l : Lit)
    (good : Open a (f.restrict l.1 l.2)) : Open (pin a l) f := by
  intro r used
  by_cases occurs : l ∈ r
  · exact Or.inl ⟨l,occurs,by simp [pin]⟩
  · let q := r.filter (· ≠ Unate.flip l)
    have stays : q ∈ f.restrict l.1 l.2 := CNF.mem_restrict.mpr ⟨r,used,occurs,rfl⟩
    exact row_transfer List.filter_sublist
      (fun k hk => by simp [pin,not_fixed_name occurs hk]) (good _ stays)

theorem open_restrict {a : Partial} {f : CNF Nat} {l : Lit}
    (good : Open a f) (sets : a l.1 = some l.2) : Open a (f.restrict l.1 l.2) := by
  intro q used
  obtain ⟨r,hr,miss,rfl⟩ := CNF.mem_restrict.mp used
  have opposite : a (Unate.flip l).1 = some (!(Unate.flip l).2) := by
    rcases l with ⟨v,b⟩
    simpa [Unate.flip] using sets
  rcases good r hr with ⟨k,hk,yes⟩ | stays
  · apply Or.inl
    have apart : k ≠ Unate.flip l := by
      intro eq
      subst k
      rw [opposite] at yes
      cases (Unate.flip l).2 <;> simp at yes
    exact ⟨k,List.mem_filter.mpr ⟨hk,decide_eq_true apart⟩,yes⟩
  · apply Or.inr
    have eq : kept a (r.filter (· ≠ Unate.flip l)) = kept a r := by
      rw [kept,List.filter_filter,kept]
      apply List.filter_congr
      intro k _
      by_cases same : k = Unate.flip l
      · simp [same,opposite]
      · simp [same]
    exact eq.symm ▸ stays

theorem forces_unit {a : Partial} {l : Lit} (good : RowOpen a [l]) :
    a l.1 = some l.2 := by
  rcases good with ⟨k,hk,yes⟩ | stays
  · simpa using (List.mem_singleton.mp hk ▸ yes)
  · have short := List.length_filter_le (fun k : Lit => a k.1 != some (!k.2)) [l]
    change (kept a [l]).length ≤ 1 at short
    omega

theorem trace_excludes {f : CNF Nat} (trace : Probe.Trace 0 f) (a : Partial) :
    ¬ Open a f := by
  generalize same : 0 = n at trace
  induction trace with
  | empty used =>
    intro good
    simpa [RowOpen,kept] using good [] used
  | unit l used _ ih =>
    intro good
    exact ih same (open_restrict good (forces_unit (good [l] used)))
  | split => cases same

theorem model_of_no_scan {f : CNF Nat} (no : Probe.scan 0 f = false) :
    ∃ a : Partial, Open a f := by
  induction f using CNF.unitPropagate_ind with
  | base f none =>
    refine ⟨fun _ => Option.none,fun r used => Or.inr ?_⟩
    have noUnit := CNF.findUnit?_eq_none_iff.mp none r used
    have noEmpty : [] ∉ f := by
      intro hit
      have yes := (Probe.scan_iff 0 f).mpr (Probe.Trace.empty hit)
      simp [no] at yes
    have positive := List.length_pos_iff.mpr (fun h => noEmpty (h ▸ used))
    have eq : kept (fun _ => Option.none) r = r := by
      apply List.filter_eq_self.mpr
      intro l _
      rfl
    rw [eq]
    omega
  | step f l found ih =>
    have smaller : Probe.scan 0 (f.restrict l.1 l.2) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have bad := (Probe.scan_iff 0 f).mpr
        (.unit l (CNF.mem_of_findUnit?_eq_some found) ((Probe.scan_iff 0 _).mp yes))
      simp [no] at bad
    obtain ⟨a,good⟩ := ih smaller
    exact ⟨_,open_pin l good⟩

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay
