import ResidualProbeTrace
import ResidualTwoLayerRecovery

/-! Certified erasures preserve the number of decisions needed by a refutation. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL AutarkyWidth

private theorem restrict_names (f : CNF Nat) (v : Nat) (b : Bool) :
    f.restrict v b = (f.filter fun r => decide ((v,b) ∉ r)).map
      (List.filter fun l => decide (l.1 ≠ v)) := by
  unfold CNF.restrict
  apply List.map_congr_left
  intro r hr
  have notUsed := of_decide_eq_true (List.mem_filter.mp hr).2
  apply List.filter_congr
  intro l hl
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rcases l with ⟨w,s⟩
  change (w,s) ≠ (v,!b) ↔ w ≠ v
  constructor
  · intro different same
    subst w
    cases b <;> cases s <;> simp_all
  · intro different same
    exact different (congrArg Prod.fst same)

private def fix (f : CNF Nat) (names : List Nat) (value : Nat → Bool) : CNF Nat :=
  (f.filter fun r => decide (¬ ∃ l ∈ r, l.1 ∈ names ∧ value l.1 = l.2)).map
    (List.filter fun l => decide (l.1 ∉ names))

private theorem fix_cons (f : CNF Nat) (v : Nat) (names : List Nat) (value : Nat → Bool) :
    fix f (v::names) value = fix (f.restrict v (value v)) names value := by
  unfold fix
  rw [restrict_names,List.filter_map,List.map_map,List.filter_filter]
  simp only [Function.comp_def,List.filter_filter]
  have keep (r : Clause Nat) :
      (decide (¬ ∃ l ∈ r, l.1 ∈ v::names ∧ value l.1 = l.2)) =
        (decide (¬ ∃ l ∈ r.filter (fun (l : Literal Nat) => decide (l.1 ≠ v)),
          l.1 ∈ names ∧ value l.1 = l.2) && decide ((v,value v) ∉ r)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_filter]
    constructor
    · intro no
      exact ⟨fun ⟨l,hr,hn,hb⟩ => no ⟨l,hr.1,List.mem_cons_of_mem _ hn,hb⟩,
        fun hv => no ⟨(v,value v),hv,List.mem_cons_self,rfl⟩⟩
    · rintro ⟨no,notHere⟩ ⟨⟨w,b⟩,hr,hn,hb⟩
      change w ∈ v::names at hn
      change value w = b at hb
      by_cases same : w = v
      · subst w
        exact notHere (hb.symm ▸ hr)
      · exact no ⟨(w,b),⟨hr,same⟩,(List.mem_cons.mp hn).resolve_left same,hb⟩
  simp only [keep]
  apply List.map_congr_left
  intro r _
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

private theorem fix_path (f : CNF Nat) (names : List Nat) (value : Nat → Bool) :
    fix f names value = f.restrictList (names.map fun v => (v,value v)) := by
  induction names generalizing f with
  | nil =>
    simp [fix]
    have same : (List.filter fun (_ : Literal Nat) => true) = id := by
      funext r
      apply List.filter_eq_self.mpr
      simp
    rw [same,List.map_id]
  | cons v rest ih => rw [fix_cons,ih,List.map_cons,CNF.restrictList_cons]

theorem erase_eq_path {f : CNF Nat} {names : List Nat} {value : Nat → Bool}
    (safe : Autarky f names.toFinset value) :
    UniformAutarky.erase names f = f.restrictList (names.map fun v => (v,value v)) := by
  rw [← fix_path]
  unfold fix UniformAutarky.erase
  have same : f.filter (fun r => decide (¬ ∃ l ∈ r, l.1 ∈ names ∧ value l.1 = l.2)) =
      f.filter (fun r => !UniformAutarky.touches names r) := by
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
      List.mem_toFinset]
    constructor
    · intro no ⟨l,hl,marked⟩
      obtain ⟨q,hq,member,hit⟩ := safe r hr ⟨l,hl,List.mem_toFinset.mpr marked⟩
      exact no ⟨q,hq,List.mem_toFinset.mp member,hit⟩
    · exact fun no ⟨l,hl,marked,_⟩ => no ⟨l,hl,marked⟩
  rw [same]
  symm
  calc
    _ = (f.filter (fun r => !UniformAutarky.touches names r)).map id := by
      apply List.map_congr_left
      intro r hr
      apply List.filter_eq_self.mpr
      intro l hl
      apply decide_eq_true
      have free := (UniformAutarky.mem_erase.mp hr).2 l hl
      exact fun a => free (List.mem_toFinset.mpr a)
    _ = _ := List.map_id _

theorem Trace.erase {k : Nat} {f : CNF Nat} {names : List Nat} {value : Nat → Bool}
    (h : Trace k f) (safe : Autarky f names.toFinset value) :
    Trace k (UniformAutarky.erase names f) := by
  rw [erase_eq_path safe]
  exact h.restrictList _

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.erase_eq_path
#print axioms CanonicalResidual.Probe.Trace.erase
