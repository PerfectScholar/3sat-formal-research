import ResidualSameScopeCache
import ResidualAffineDenialFusion
import ResidualScopeFormulaHullTriple
import ResidualSilentPivot

/-! Exact propagation between small scope tables through their shared
binary consequences. A surviving table word is kept until its Boolean
coordinates conflict with the common binary formula. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineDenialFusion (shorts shorts_mem)
open SignedPropagationSubstitution (tautology)
open PinSummary.ClauseHull.Formula (unitPins eval_unitPins)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

abbrev Tables := List Table

def Agrees (t : Table) (w : List Bool) (a : Nat → Bool) : Prop :=
  ∀ v ∈ t.1, value t.1 w v = a v

def Fits (t : Table) (a : Nat → Bool) : Prop :=
  ∃ w ∈ t.2, Agrees t w a

def Holds (ts : Tables) (a : Nat → Bool) : Prop :=
  ∀ t ∈ ts,Fits t a

def Small (ts : Tables) : Prop := ∀ t ∈ ts,t.1.length ≤ 3

def tables (f : CNF Nat) : Tables := (cache f).map Prod.snd

def alphabet (ns : Names) : Clause Nat := ns.flatMap fun v => [(v,false),(v,true)]

def binary (t : Table) : CNF Nat := (shorts (alphabet t.1) 2).filter (fun r => !tautology r && consequence t r)

def scaffold (ts : Tables) : CNF Nat := ts.flatMap binary

def pinned (t : Table) (w : List Bool) : CNF Nat :=
  unitPins (t.1.map fun v => (v,value t.1 w v))

private def fastChoose (b : CNF Nat) (seen : Clause Nat) (v : Nat) : Clause Nat :=
  if seen.contains (v,true) || seen.contains (v,false) then seen else
    let root : Lit := (v,!(TwoSAT.reach b (v,true)).contains (v,false))
    let reached := TwoSAT.reach b root
    (TwoSAT.lits b).filter fun m => seen.contains m || reached.contains m

def fastTwo (b : CNF Nat) : Bool :=
  let g : CNF Nat := b.dedup
  let found := g.vars.foldl (fastChoose g) []
  g.all (fun r => decide (r.length ≤ 2)) && g.eval (fun v => found.contains (v,true))

theorem fastTwo_same (b : CNF Nat) : fastTwo b = TwoSAT.solve b := by
  have same : fastTwo b = TwoSAT.solve b.dedup := rfl
  rw [same,Bool.eq_iff_iff,TwoSAT.solve_eq_true_iff,TwoSAT.solve_eq_true_iff]
  simp only [CNF.Satisfiable,CNF.eval_eq_true_iff,List.mem_dedup]

def probe (b : CNF Nat) (t : Table) (w : List Bool) : Bool := fastTwo (b ++ pinned t w)

def tighten (b : CNF Nat) (t : Table) : Table := (t.1,t.2.filter (probe b t))

def step (ts : Tables) : Tables :=
  let b := scaffold ts
  ts.map (tighten b)

def tally (ts : Tables) : Nat := (ts.flatMap Prod.snd).length

def close (ts : Tables) : Tables := step^[tally ts] ts

def Binary (b : CNF Nat) : Prop := ∀ c ∈ b,c.length ≤ 2

private theorem alphabet_mem {ns : Names} {l : Lit} : l ∈ alphabet ns ↔ l.1 ∈ ns := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [alphabet]

theorem binary_width (t : Table) : Binary (binary t) :=
  fun _ used => (shorts_mem.mp (List.mem_filter.mp used).1).1

theorem scaffold_width (ts : Tables) : Binary (scaffold ts) := by
  intro r used
  obtain ⟨t,_,hr⟩ := List.mem_flatMap.mp used
  exact binary_width t r hr

private theorem eval_local_congr {t : Table} {a b : Nat → Bool} {r : Clause Nat}
    (scope : ∀ l ∈ r,l.1 ∈ t.1) (same : ∀ v ∈ t.1,a v = b v) :
    r.eval a = r.eval b :=
  Clause.eval_congr (fun l used => same l.1 (scope l used))

theorem binary_sound {t : Table} {a : Nat → Bool} (model : Fits t a) : (binary t).eval a = true := by
  obtain ⟨w,allowed,same⟩ := model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨candidates,implied⟩ := List.mem_filter.mp hr
  have scope : ∀ l ∈ r,l.1 ∈ t.1 := fun l used =>
    alphabet_mem.mp ((shorts_mem.mp candidates).2 l used)
  exact (eval_local_congr scope same).symm.trans (List.all_eq_true.mp (Bool.and_eq_true_iff.mp implied).2 w allowed)

theorem local_binary_included {t : Table} {r : Clause Nat}
    (short : r.length ≤ 2) (scope : ∀ l ∈ r,l.1 ∈ t.1) (plain : tautology r = false)
    (law : ∀ a : Nat → Bool,Fits t a → r.eval a = true) : r ∈ binary t := by
  refine List.mem_filter.mpr ⟨shorts_mem.mpr ⟨short,fun l used => alphabet_mem.mpr (scope l used)⟩,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨by simp [plain],
    List.all_eq_true.mpr (fun w hw => law _ ⟨w,hw,fun _ _ => rfl⟩)⟩

theorem scaffold_sound {ts : Tables} {a : Nat → Bool} (model : Holds ts a) :
    (scaffold ts).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp used
  exact (CNF.eval_eq_true_iff ..).mp (binary_sound (model t ht)) r hr

theorem fits_table_exact {f : CNF Nat} {r : Clause Nat} (small : r.length ≤ 3) (a : Nat → Bool) :
    Fits (table f r) a ↔ (group f r).eval a = true := by
  have transfer (w : List Bool) (same : Agrees (table f r) w a) :
      (group f r).eval (value (scope r) w) = (group f r).eval a := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨row,hr,b,hl⟩ := CNF.mem_vars.mp used
    have inside := ((equalScope_exact.mp (List.mem_filter.mp hr).2) v).mpr (List.mem_map_of_mem hl)
    exact same v inside
  constructor
  · rintro ⟨w,used,same⟩
    exact (transfer w same).symm.trans (List.mem_filter.mp used).2
  · intro model
    obtain ⟨w,used,same⟩ := words_complete (scope r) (by simpa [scope] using small) a
    exact ⟨w,List.mem_filter.mpr ⟨used,(transfer w same).trans model⟩,same⟩

theorem tables_exact {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    Holds (tables f) a ↔ f.eval a = true := by
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    let s := headOfScope f r
    obtain ⟨old,same⟩ := headOfScope_mem used
    have keyed : (s,table f s) ∈ cache f := List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem used))
    have fits := model _ (List.mem_map_of_mem keyed)
    have whole := (fits_table_exact (small s old) a).mp fits
    exact (CNF.eval_eq_true_iff ..).mp (groups_same same ▸ whole : (group f r).eval a = true) r (group_self used)
  · intro model t used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,hr,rfl⟩ := entry_source he
    have old := (headOfScope_mem hr).1
    exact (fits_table_exact (small _ old) a).mpr
      ((CNF.eval_eq_true_iff ..).mpr (fun row atGroup => (CNF.eval_eq_true_iff ..).mp model row
        (List.mem_filter.mp atGroup).1))

theorem tables_small {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) : Small (tables f) := by
  intro t used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,hr,rfl⟩ := entry_source he
  simpa only [table,scope,List.length_map] using small _ (headOfScope_mem hr).1

theorem pinned_exact (t : Table) (w : List Bool) (a : Nat → Bool) :
    (pinned t w).eval a = true ↔ Agrees t w a := by
  rw [pinned,eval_unitPins]
  refine ⟨fun h v hv => (h (v,value t.1 w v) (List.mem_map_of_mem hv)).symm,?_⟩
  intro h l hl
  obtain ⟨v,used,rfl⟩ := List.mem_map.mp hl
  exact (h v used).symm

theorem probe_exact {b : CNF Nat} (width : Binary b) (t : Table) (w : List Bool) :
    probe b t w = true ↔ ∃ a : Nat → Bool,b.eval a = true ∧ Agrees t w a := by
  have narrow : ∀ r ∈ b ++ pinned t w,r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with old | unit
    · exact width r old
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unit
      simp
  rw [probe,fastTwo_same,TwoSAT.solve_eq_true_iff,and_iff_right narrow]
  exact exists_congr (fun a => by rw [CNF.eval_append,Bool.and_eq_true,pinned_exact])

theorem step_exact (ts : Tables) (a : Nat → Bool) : Holds (step ts) a ↔ Holds ts a := by
  constructor
  · intro model t used
    have hit := model (tighten (scaffold ts) t) (List.mem_map_of_mem used)
    obtain ⟨w,hw,agree⟩ := hit
    exact ⟨w,(List.mem_filter.mp hw).1,agree⟩
  · intro model u used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,hw,agree⟩ := model t ht
    have feasible := (probe_exact (scaffold_width ts) t w).mpr ⟨a,scaffold_sound model,agree⟩
    exact ⟨w,List.mem_filter.mpr ⟨hw,feasible⟩,agree⟩

theorem step_binary_monotone (ts : Tables) : scaffold ts ⊆ scaffold (step ts) := by
  intro r used
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp used
  obtain ⟨candidate,law⟩ := List.mem_filter.mp hr
  obtain ⟨plain,allowed⟩ := Bool.and_eq_true_iff.mp law
  exact List.mem_flatMap.mpr ⟨tighten (scaffold ts) t,List.mem_map_of_mem ht,
    List.mem_filter.mpr ⟨candidate,Bool.and_eq_true_iff.mpr ⟨plain,List.all_eq_true.mpr (fun w hw =>
      List.all_eq_true.mp allowed w (List.mem_filter.mp hw).1)⟩⟩⟩

private theorem tally_cons (t : Table) (ts : Tables) : tally (t::ts) = t.2.length + tally ts := by
  simp only [tally,List.flatMap_cons,List.length_append]

private theorem map_tally (b : CNF Nat) (ts : Tables) :
    tally (ts.map (tighten b)) ≤ tally ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,tally_cons,tally_cons]
    change (t.2.filter (probe b t)).length + tally (ts.map (tighten b)) ≤ t.2.length + tally ts
    exact Nat.add_le_add (List.length_filter_le ..) ih

private theorem map_eq_of_tally (b : CNF Nat) (ts : Tables)
    (same : tally (ts.map (tighten b)) = tally ts) : ts.map (tighten b) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,tally_cons,tally_cons] at same
    change (t.2.filter (probe b t)).length + tally (ts.map (tighten b)) = t.2.length + tally ts at same
    have head := List.length_filter_le (l := t.2) (p := probe b t)
    have tail := map_tally b ts
    have h : (t.2.filter (probe b t)).length = t.2.length := by omega
    have eq : tighten b t = t := Prod.ext rfl (List.Sublist.eq_of_length List.filter_sublist h)
    rw [List.map_cons,eq,ih (by omega)]

theorem step_decreases {ts : Tables} (different : step ts ≠ ts) : tally (step ts) < tally ts := by
  exact lt_of_le_of_ne (map_tally (scaffold ts) ts) (fun same => different (map_eq_of_tally (scaffold ts) ts same))

private theorem fixed_after (n : Nat) (ts : Tables) (enough : tally ts ≤ n) :
    step (step^[n] ts) = step^[n] ts := by
  induction n generalizing ts with
  | zero =>
    change step ts = ts
    by_contra different
    have drop := step_decreases different
    omega
  | succ n ih =>
    by_cases fixed : step ts = ts
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih (step ts) (by have := step_decreases fixed; omega)

theorem close_fixed (ts : Tables) : step (close ts) = close ts := fixed_after _ _ le_rfl

theorem close_exact (ts : Tables) (a : Nat → Bool) : Holds (close ts) a ↔ Holds ts a := by
  unfold close
  generalize tally ts = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_exact,ih]

theorem close_small {ts : Tables} (small : Small ts) : Small (close ts) := by
  unfold close
  generalize tally ts = n
  induction n with
  | zero => exact small
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro u used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    exact ih t ht

theorem closed_word_extends {ts : Tables} (fixed : step ts = ts) {t : Table} (used : t ∈ ts)
    {w : List Bool} (retained : w ∈ t.2) :
    ∃ a : Nat → Bool,(scaffold ts).eval a = true ∧ Agrees t w a := by
  have h (b : CNF Nat) (ls : Tables) (eq : ls.map (tighten b) = ls) (t : Table) (used : t ∈ ls) :
      tighten b t = t := by
    induction ls with
    | nil => simp at used
    | cons a as ih =>
      obtain ⟨front,tail⟩ := List.cons.inj eq
      rcases List.mem_cons.mp used with rfl | later
      · exact front
      · exact ih tail later
  have each := h (scaffold ts) ts fixed t used
  have pinCheck : probe (scaffold ts) t w = true := by
    have inRefined : w ∈ (tighten (scaffold ts) t).2 := each.symm ▸ retained
    exact (List.mem_filter.mp inRefined).2
  exact (probe_exact (scaffold_width ts) t w).mp pinCheck

end CanonicalResidual.SameScopeTrim.BinaryClosure

