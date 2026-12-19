import ResidualSingletonScopeNative
import ResidualUniformAutarkyRecoveryNative

/-! Eliminate a name using only assignments to its actual neighbors. -/
namespace CanonicalResidual.LowDegreeProjection

open Cslib.Logic.PL Finset DistinctSupports
open TwoTerminal (Names bits localRows outsideRows mem_local mem_outside)
open SingletonScope (neighbors neighbors_mem low pool)
open UniformAutarky (read)
open PropagationRepair (opposite)

abbrev Input := CNF Nat × Nat

def pins (ns : Names) (b : Bool × Bool) : Clause Nat := ns.zip [b.1,b.2]

def admits (f : CNF Nat) (v : Nat) (p : Clause Nat) : Bool :=
  f.eval (read ((v,false)::p)) || f.eval (read ((v,true)::p))

def summary (p : Input) : CNF Nat :=
  ((bits.map (pins (neighbors p.1 p.2))).filter (fun ps => !admits (localRows p.1 [p.2]) p.2 ps)).map
    (List.map opposite)

def eliminate (p : Input) : CNF Nat := outsideRows p.1 [p.2] ++ summary p

private theorem pins_length (ns : Names) (p : Bool × Bool) : (pins ns p).length ≤ 2 := by
  simp [pins,List.length_zip]

private theorem pins_names {ns : Names} (small : ns.length ≤ 2) (p : Bool × Bool) :
    (pins ns p).map Prod.fst = ns := by
  cases ns with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => rfl
    | cons y rest =>
      have h : rest.length = 0 := by simp only [List.length_cons] at small; omega
      obtain rfl := List.length_eq_zero_iff.mp h
      rfl

private theorem pins_cover {ns : Names} (small : ns.length ≤ 2) (a : Nat → Bool) :
    ∃ p : Bool × Bool, ∀ l ∈ pins ns p, a l.1 = l.2 := by
  cases ns with
  | nil => exact ⟨(false,false),by simp [pins]⟩
  | cons x xs =>
    cases xs with
    | nil =>
      refine ⟨(a x,false),?_⟩
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rfl
    | cons y rest =>
      have h : rest.length = 0 := by simp only [List.length_cons] at small; omega
      obtain rfl := List.length_eq_zero_iff.mp h
      refine ⟨(a x,a y),?_⟩
      intro l hl
      change l ∈ [(x,a x),(y,a y)] at hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> rfl

private theorem matching_read {ps : Clause Nat} {a : Nat → Bool}
    (agree : ∀ l ∈ ps, a l.1 = l.2) {v : Nat} (found : v ∈ ps.map Prod.fst) :
    read ps v = a v := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp found
  cases hit : ps.find? (fun r => r.1 == v) with
  | none => exact ((List.find?_eq_none.mp hit l hl) (beq_iff_eq.mpr eq)).elim
  | some chosen =>
    have name := beq_iff_eq.mp (List.find?_some (p := fun r : Literal Nat => r.1 == v) hit)
    have bit := agree chosen (List.mem_of_find?_eq_some hit)
    simpa [UniformAutarky.read,hit,name] using bit.symm

private theorem forbid_false (ps : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (ps.map opposite) = false ↔ ∀ l ∈ ps, a l.1 = l.2 := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no l hl
    by_contra bad
    have on : a l.1 = !l.2 := by
      cases left : a l.1 <;> cases right : l.2 <;> simp_all
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨opposite l,List.mem_map_of_mem hl,on⟩)
  · intro yes eval
    obtain ⟨m,hm,on⟩ := (Clause.eval_eq_true_iff ..).mp eval
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    have notSame : a l.1 = !l.2 := on
    rw [yes l hl] at notSame
    have impossible : ∀ b : Bool, b ≠ !b := by decide +kernel
    exact impossible _ notSame

private theorem match_eval {p : Input} {ps : Clause Nat} {a : Nat → Bool}
    (names : ps.map Prod.fst = neighbors p.1 p.2) (good : ∀ l ∈ ps, a l.1 = l.2) (b : Bool) :
    (localRows p.1 [p.2]).eval (read ((p.2,b)::ps)) =
      (localRows p.1 [p.2]).eval (Function.update a p.2 b) := by
  apply CNF.eval_congr
  intro v hv
  have all : ∀ l ∈ (p.2,b)::ps, Function.update a p.2 b l.1 = l.2 := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp
    · have member : l.1 ∈ neighbors p.1 p.2 := names ▸ List.mem_map_of_mem hl
      rw [Function.update_of_ne (neighbors_mem.mp member).1]
      exact good l hl
  apply matching_read all
  by_cases eq : v = p.2
  · exact List.mem_cons.mpr (.inl eq)
  · obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp hv
    obtain ⟨original,m,hm,has⟩ := mem_local.mp hr
    exact List.mem_cons.mpr (.inr (names.symm ▸ neighbors_mem.mpr
      ⟨eq,r,original,support_mem.mpr ⟨m,hm,List.mem_singleton.mp has⟩,
        support_mem.mpr ⟨(v,c),hl,rfl⟩⟩))

theorem summary_exact {p : Input} (good : low p.1 p.2 = true) (a : Nat → Bool) :
    (summary p).eval a = true ↔ ∃ b : Bool, (localRows p.1 [p.2]).eval (Function.update a p.2 b) = true := by
  have width : (neighbors p.1 p.2).length ≤ 2 := of_decide_eq_true good
  have reads (bits' : Bool × Bool) (agree : ∀ l ∈ pins (neighbors p.1 p.2) bits', a l.1 = l.2) :
      admits (localRows p.1 [p.2]) p.2 (pins (neighbors p.1 p.2) bits') = true ↔
        ∃ b : Bool, (localRows p.1 [p.2]).eval (Function.update a p.2 b) = true := by
    rw [admits,Bool.or_eq_true,Bool.exists_bool]
    rw [match_eval (pins_names width _) agree false,match_eval (pins_names width _) agree true]
  constructor
  · intro model
    obtain ⟨choice,agrees⟩ := pins_cover width a
    apply (reads choice agrees).mp
    apply Bool.eq_true_of_ne_false
    intro no
    have rejected : pins (neighbors p.1 p.2) choice ∈
        ((bits.map (pins (neighbors p.1 p.2))).filter (fun ps => !admits (localRows p.1 [p.2]) p.2 ps)) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem
        (f := pins (neighbors p.1 p.2)) (TwoTerminal.bits_complete choice.1 choice.2),by simp [no]⟩
    have row := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem rejected)
    rw [(forbid_false ..).mpr agrees] at row
    contradiction
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨ps,rejected,rfl⟩ := List.mem_map.mp hr
    obtain ⟨listed,fails⟩ := List.mem_filter.mp rejected
    obtain ⟨choice,_,rfl⟩ := List.mem_map.mp listed
    apply Bool.eq_true_of_ne_false
    intro bad
    have agrees := (forbid_false ..).mp bad
    have allowed := (reads choice agrees).mpr yes
    simp [allowed] at fails

theorem eliminate_exact {p : Input} (good : low p.1 p.2 = true) (a : Nat → Bool) :
    (eliminate p).eval a = true ↔ ∃ w : Nat → Bool, (∀ v ≠ p.2, w v = a v) ∧ p.1.eval w = true := by
  have equivalence : (summary p).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ ([p.2] : Names), w v = a v) ∧ (localRows p.1 [p.2]).eval w = true := by
    rw [summary_exact good]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨Function.update a p.2 b,fun v hv => Function.update_of_ne (fun e => hv (List.mem_singleton.mpr e)) ..,h⟩
    · rintro ⟨w,same,h⟩
      have eq : Function.update a p.2 (w p.2) = w := by
        funext v
        by_cases atV : v = p.2
        · subst v
          simp
        · rw [Function.update_of_ne atV,← same v (by simp [atV])]
      exact ⟨w p.2,eq.symm ▸ h⟩
  simpa only [eliminate,List.mem_singleton] using TwoTerminal.combine_exact a equivalence

theorem eliminate_sat {p : Input} (good : low p.1 p.2 = true) :
    (eliminate p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,holds⟩ := (eliminate_exact good a).mp model
    exact ⟨w,holds⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(eliminate_exact good w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

theorem summary_count (p : Input) : (summary p).length ≤ 4 := by
  rw [summary,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [bits])

theorem summary_row {p : Input} {r : Clause Nat} (listed : r ∈ summary p) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ neighbors p.1 p.2 := by
  obtain ⟨ps,hp,rfl⟩ := List.mem_map.mp listed
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  refine ⟨by simpa only [List.length_map] using pins_length (neighbors p.1 p.2) b,?_⟩
  intro l hl
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp hm
  have limit : i < (neighbors p.1 p.2).length := by
    have lim : (pins (neighbors p.1 p.2) b).length ≤ (neighbors p.1 p.2).length := by
      simp [pins,List.length_zip]
    exact valid.trans_le lim
  have same : (neighbors p.1 p.2)[i] = m.1 := by
    have e := congrArg (fun l : Literal Nat => l.1) eq
    simpa only [pins,List.getElem_zip] using e
  rw [show (opposite m).1 = m.1 from rfl,← same]
  exact List.getElem_mem _

theorem eliminate_vars (p : Input) :
    ∀ v ∈ (eliminate p).distinctVars, v ∈ p.1.distinctVars ∧ v ≠ p.2 := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with unchanged | created
  · obtain ⟨old,away⟩ := mem_outside.mp unchanged
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,b,hl⟩),
      fun eq => away _ hl (List.mem_singleton.mpr eq)⟩
  · obtain ⟨apart,q,hq,_,used⟩ := neighbors_mem.mp ((summary_row created).2 _ hl)
    obtain ⟨⟨w,c⟩,hc,eq⟩ := support_mem.mp used
    change w = v at eq
    subst w
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,c,hc⟩),apart⟩

end CanonicalResidual.LowDegreeProjection
