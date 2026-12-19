import ResidualWideAuxiliaryChain

/-! A minimally unsatisfiable CNF has at least two literal occurrences per clause after the first. -/
namespace CanonicalResidual.WideAuxiliary.CriticalCore

open Cslib.Logic.PL

def mass (f : CNF Nat) : Nat := f.flatten.length

structure Critical (f : CNF Nat) : Prop where
  unsat : ¬ f.Satisfiable
  proper : ∀ g : CNF Nat, g.Sublist f → g.length < f.length → g.Satisfiable

theorem exists_core {f : CNF Nat} (bad : ¬ f.Satisfiable) : ∃ g, g.Sublist f ∧ Critical g := by
  classical
  have sizes : ∃ n, ∃ g : CNF Nat, g.Sublist f ∧ ¬ g.Satisfiable ∧ g.length = n :=
    ⟨f.length,f,List.Sublist.refl _,bad,rfl⟩
  obtain ⟨g,sub,unsat,size⟩ := Nat.find_spec sizes
  refine ⟨g,sub,unsat,?_⟩
  intro h subset short
  by_contra off
  have smallest := Nat.find_min' sizes ⟨h,subset.trans sub,off,rfl⟩
  omega

private theorem perm_sat {f g : CNF Nat} (same : f.Perm g) : f.Satisfiable ↔ g.Satisfiable := by
  apply exists_congr
  intro a
  simp only [CNF.eval_eq_true_iff,same.mem_iff]

theorem Critical.perm {f g : CNF Nat} (bad : Critical f) (same : f.Perm g) : Critical g := by
  refine ⟨fun on => bad.unsat ((perm_sat same).mpr on),?_⟩
  intro h sub short
  obtain ⟨k,ordered,inF⟩ := List.exists_perm_sublist sub same.symm
  have small : k.length < f.length := by rw [ordered.length_eq,same.length_eq]; exact short
  exact (perm_sat ordered).mp (bad.proper k inF small)

private theorem nil_present_small {f : CNF Nat} (critical : Critical f) (empty : [] ∈ f) : f.length ≤ 1 := by
  by_contra tooMany
  have yes := critical.proper [[]] (List.singleton_sublist.mpr empty) (by simpa using tooMany)
  obtain ⟨a,on⟩ := yes
  simp at on

private theorem sat_unit {l : Literal Nat} {g : CNF Nat} {a : Nat → Bool} :
    CNF.eval a ([l] :: g) = true ↔ a l.1 = l.2 ∧ g.eval a = true := by
  simp [CNF.eval_cons,Clause.eval_cons,Literal.eval]

private theorem no_same_literal {g : CNF Nat} {l : Literal Nat} (crit : Critical ([l] :: g)) :
    ∀ r ∈ g, l ∉ r := by
  classical
  intro r used hit
  let kept := g.filter (fun r => decide (l ∉ r))
  have shorter : kept.length < g.length := List.length_filter_lt_length_iff_exists.mpr ⟨r,used,by simp [hit]⟩
  have reduced : ([l] :: kept).Sublist ([l] :: g) := (List.filter_sublist ..).cons_cons [l]
  obtain ⟨a,model⟩ := crit.proper _ reduced (by simpa using shorter)
  obtain ⟨on,others⟩ := sat_unit.mp model
  refine crit.unsat ⟨a,sat_unit.mpr ⟨on,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro r used
  by_cases yes : l ∈ r
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,yes,on⟩
  · exact (CNF.eval_eq_true_iff ..).mp others r (List.mem_filter.mpr ⟨used,by simp [yes]⟩)

private def eraseOpposite (l : Literal Nat) (r : Clause Nat) : Clause Nat := r.filter (fun p => p ≠ (l.1,!l.2))

private theorem restrict_unit_eq {g : CNF Nat} {l : Literal Nat} (crit : Critical ([l] :: g)) :
    g.restrict l.1 l.2 = g.map (eraseOpposite l) := by
  have keep : g.filter (fun r => decide ((l.1,l.2) ∉ r)) = g := by
    apply List.filter_eq_self.mpr
    intro r used
    exact decide_eq_true (no_same_literal crit r used)
  unfold CNF.restrict eraseOpposite
  rw [keep]

private theorem restore_unit {g : CNF Nat} {l : Literal Nat} :
    (g.restrict l.1 l.2).Satisfiable ↔ CNF.Satisfiable ([l] :: g) := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨Function.update a l.1 l.2,sat_unit.mpr ⟨by simp,?_⟩⟩
    rwa [CNF.eval_restrict] at model
  · rintro ⟨a,model⟩
    obtain ⟨atUnit,good⟩ := sat_unit.mp model
    exact ⟨a,(CNF.eval_restrict_of_eq atUnit).trans good⟩

private theorem opposite_present {g : CNF Nat} {l : Literal Nat} (crit : Critical ([l] :: g)) :
    (l.1,!l.2) ∈ g.flatten := by
  classical
  by_contra none
  have no (r : Clause Nat) (used : r ∈ g) : (l.1,!l.2) ∉ r :=
    fun inR => none (List.mem_flatten.mpr ⟨r,used,inR⟩)
  have same : g.restrict l.1 l.2 = g := by
    rw [restrict_unit_eq crit]
    conv_rhs => rw [← List.map_id g]
    apply List.map_congr_left
    intro r used
    apply List.filter_eq_self.mpr
    intro p inside
    exact decide_eq_true (fun h => no r used (h ▸ inside))
  obtain ⟨a,model⟩ := crit.proper g (List.sublist_cons_self ..) (by simp)
  have possible : (g.restrict l.1 l.2).Satisfiable := ⟨a,by rw [same]; exact model⟩
  exact crit.unsat (restore_unit.mp possible)

theorem Critical.unit_step {g : CNF Nat} {l : Literal Nat} (crit : Critical ([l] :: g)) :
    Critical (g.restrict l.1 l.2) ∧ (g.restrict l.1 l.2).length = g.length ∧
      mass (g.restrict l.1 l.2) + 2 ≤ mass ([l] :: g) := by
  have exactRows := restrict_unit_eq crit
  have sameLength : (g.restrict l.1 l.2).length = g.length := by rw [exactRows,List.length_map]
  refine ⟨⟨fun h => crit.unsat (restore_unit.mp h),?_⟩,sameLength,?_⟩
  · intro h sub short
    rw [exactRows] at sub
    obtain ⟨rs,kept,rfl⟩ := List.sublist_map_iff.mp sub
    have less : rs.length < g.length := by simpa only [List.length_map,sameLength] using short
    obtain ⟨a,model⟩ := crit.proper ([l] :: rs) (kept.cons_cons [l]) (by simpa using less)
    obtain ⟨setting,yes⟩ := sat_unit.mp model
    have hardTail : Critical ([l] :: g) := crit
    have eq : CNF.restrict rs l.1 l.2 = rs.map (eraseOpposite l) := by
      have keep : rs.filter (fun r => decide ((l.1,l.2) ∉ r)) = rs := by
        apply List.filter_eq_self.mpr
        exact fun r inRs => decide_eq_true (no_same_literal hardTail r (kept.subset inRs))
      unfold CNF.restrict eraseOpposite
      rw [keep]
    exact ⟨a,eq ▸ (CNF.eval_restrict_of_eq (φ := rs) setting).trans yes⟩
  · have flatten (rs : CNF Nat) : (rs.map (eraseOpposite l)).flatten =
        rs.flatten.filter (fun p => p ≠ (l.1,!l.2)) := by
      induction rs with
      | nil => rfl
      | cons r rs ih => simp only [List.map_cons,List.flatten_cons,List.filter_append,eraseOpposite,ih]
    have smaller : ((g.flatten).filter (fun p => decide (p ≠ (l.1,!l.2)))).length < g.flatten.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨(l.1,!l.2),opposite_present crit,by simp⟩
    rw [mass,mass,exactRows,flatten]
    simp only [List.flatten_cons,List.length_append,List.length_singleton]
    omega

private theorem all_wide_mass {f : CNF Nat} (each : ∀ r ∈ f, 2 ≤ r.length) : 2 * f.length ≤ mass f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have head := each r (by simp)
    have rest := ih (fun c used => each c (List.mem_cons_of_mem _ used))
    simp only [mass,List.flatten_cons,List.length_append,List.length_cons] at rest ⊢
    omega

theorem Critical.mass_lower {f : CNF Nat} (crit : Critical f) : 2 * f.length ≤ mass f + 2 := by
  suffices bound : ∀ n, ∀ g : CNF Nat, g.length = n → Critical g → 2 * g.length ≤ mass g + 2 from
    bound f.length f rfl crit
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g size bad
    by_cases empty : [] ∈ g
    · have small := nil_present_small bad empty
      omega
    by_cases unit : ∃ l, [l] ∈ g
    · obtain ⟨l,used⟩ := unit
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem used
      let tail : CNF Nat := pre ++ post
      have moved : (pre ++ [l] :: post).Perm ([l] :: tail) := List.perm_middle
      obtain ⟨next,nLen,nMass⟩ := (bad.perm moved).unit_step
      have shorter : (tail.restrict l.1 l.2).length < n := by
        have eq := moved.length_eq
        simp only [List.length_cons] at eq
        omega
      have bound := ih _ shorter _ rfl next
      have rows := moved.length_eq
      have sameMass := moved.flatten.length_eq
      unfold mass at nMass bound
      simp only [mass,List.length_cons] at rows ⊢
      omega
    · have each (r : Clause Nat) (used : r ∈ g) : 2 ≤ r.length := by
        cases r with
        | nil => exact (empty used).elim
        | cons l ls =>
          cases ls with
          | nil => exact (unit ⟨l,used⟩).elim
          | cons n ns => simp
      have bound := all_wide_mass each
      omega

theorem Critical.tight_support {f : CNF Nat} (crit : Critical f) (tight : mass f < 2 * f.length) :
    f.length ≤ f.vars.toFinset.card + 1 := by
  suffices bound : ∀ n, ∀ g : CNF Nat, g.length = n → Critical g → mass g < 2 * g.length →
      g.length ≤ g.vars.toFinset.card + 1 from bound f.length f rfl crit tight
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g size bad near
    by_cases small : g.length ≤ 1
    · omega
    have noEmpty : [] ∉ g := fun used => small (nil_present_small bad used)
    have unit : ∃ l, [l] ∈ g := by
      by_contra no
      have each (r : Clause Nat) (used : r ∈ g) : 2 ≤ r.length := by
        cases r with
        | nil => exact (noEmpty used).elim
        | cons l ls =>
          cases ls with
          | nil => exact (no ⟨l,used⟩).elim
          | cons k ks => simp
      exact (Nat.not_lt_of_ge (all_wide_mass each)) near
    obtain ⟨l,used⟩ := unit
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem used
    let tail : CNF Nat := pre ++ post
    let trimmed := tail.restrict l.1 l.2
    have moved : (pre ++ [l] :: post).Perm ([l] :: tail) := List.perm_middle
    obtain ⟨next,nLen,nMass⟩ := (bad.perm moved).unit_step
    have rows := moved.length_eq
    have sameMass := moved.flatten.length_eq
    simp only [List.length_cons] at rows
    have fewer : trimmed.length < n := by
      change trimmed.length = tail.length at nLen
      omega
    have stays : mass trimmed < 2 * trimmed.length := by
      change mass trimmed + 2 ≤ mass ([l] :: tail) at nMass
      change trimmed.length = tail.length at nLen
      unfold mass at nMass near ⊢
      omega
    have found := ih _ fewer trimmed rfl next stays
    have sub : trimmed.vars.toFinset ⊆ tail.vars.toFinset.erase l.1 := CNF.vars_restrict_subset
    have removed : l.1 ∉ trimmed.vars.toFinset := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
    have every : insert l.1 trimmed.vars.toFinset ⊆ (CNF.vars (pre ++ [l] :: post)).toFinset := by
      intro w added
      rcases Finset.mem_insert.mp added with rfl | carried
      · have pos : (l.1,l.2) ∈ ([l] : Clause Nat) := by rcases l with ⟨v,b⟩; simp
        exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨[l],moved.mem_iff.mpr (by simp),l.2,pos⟩)
      · have seen := List.mem_toFinset.mp (Finset.mem_erase.mp (sub carried)).2
        obtain ⟨r,inTail,s,on⟩ := CNF.mem_vars.mp seen
        exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,moved.mem_iff.mpr (List.mem_cons_of_mem _ inTail),s,on⟩)
    have count := Finset.card_le_card every
    rw [Finset.card_insert_of_notMem removed] at count
    change trimmed.length = tail.length at nLen
    omega

end CanonicalResidual.WideAuxiliary.CriticalCore

#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.Critical.mass_lower
#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.Critical.tight_support
