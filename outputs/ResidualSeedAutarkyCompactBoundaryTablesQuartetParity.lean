import ResidualSeedAutarkyCompactBoundaryTablesParityChain

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

abbrev Names := List Nat

def labels (r : Clause Nat) : Names := (r.map Prod.fst).dedup

def union (u v : Names) : Names :=
  ((u ++ v).dedup).insertionSort (· ≤ ·)

def unions (ls : List Names) : List Names :=
  ls.flatMap (fun u => ls.map (union u))

def scopes (f : CNF Nat) : List Names :=
  let ls := (f.map labels).dedup
  ((unions ls).filter (fun s => s.length == 4)).dedup

def enclosed (f : CNF Nat) (s : Names) : CNF Nat :=
  f.filter fun r => r.all (fun l => s.contains l.1)

def words (f : CNF Nat) (s : Names) : List Names :=
  let core := enclosed f s
  (Pendant.alternatives 4 s).filter fun key => core.eval key.contains

def parity (s key : Names) : Bool := (s.map key.contains).sum

def equation (s : Names) (b : Bool) : AffineEquation Nat := ⟨s,b⟩

def fits (s : Names) (ws : List Names) (b : Bool) : Bool :=
  ws.all fun key => parity s key == b

def localRows (f : CNF Nat) (s : Names) : XORSAT.System :=
  let ws := words f s
  ([false,true].filter (fits s ws)).map (equation s)

def learn (f : CNF Nat) : XORSAT.System :=
  (scopes f).flatMap (localRows f)

theorem scopes_width {f : CNF Nat} {s : Names} (used : s ∈ scopes f) : s.length = 4 := by
  exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_dedup.mp used)).2

private theorem enclosed_names {f : CNF Nat} {s : Names} {v : Nat}
    (used : v ∈ (enclosed f s).vars) : v ∈ s := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have vote := List.all_eq_true.mp (List.mem_filter.mp hr).2 (v,b) hl
  exact List.contains_iff_mem.mp vote

private theorem enclosed_model {f : CNF Nat} (s : Names) {a : Nat → Bool}
    (model : f.eval a = true) : (enclosed f s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1

private theorem word_mem {f : CNF Nat} {s : Names} (small : s.length ≤ 4) {a : Nat → Bool}
    (model : (enclosed f s).eval a = true) : s.filter a ∈ words f s := by
  unfold words
  apply List.mem_filter.mpr
  constructor
  · rw [Pendant.alternatives_complete small]
    exact List.mem_sublists'.mpr List.filter_sublist
  · have same : (enclosed f s).eval (s.filter a).contains = (enclosed f s).eval a := by
      apply CNF.eval_congr
      intro v hv
      have inScope := enclosed_names hv
      simp [inScope]
    exact same.trans model

theorem local_exact (f : CNF Nat) {s : Names} (small : s.length ≤ 4) (b : Bool) :
    equation s b ∈ localRows f s ↔
      ∀ a : Nat → Bool,(enclosed f s).eval a = true → (equation s b).Holds a := by
  have membership : equation s b ∈ localRows f s ↔ fits s (words f s) b = true := by
    constructor
    · intro h
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
      have same : c = b := congrArg AffineEquation.rhs eq
      exact same ▸ (List.mem_filter.mp hc).2
    · intro check
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by cases b <;> simp,check⟩)
  rw [membership]
  constructor
  · intro check a model
    have possible := word_mem small model
    have holds := beq_iff_eq.mp (List.all_eq_true.mp check (s.filter a) possible)
    change (s.map a).sum = b
    have sameMap {xs : Names} {g h : Nat → Bool}
        (same : ∀ v ∈ xs,g v = h v) : xs.map g = xs.map h := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons]
        rw [same x (by simp),ih (fun v hv => same v (by simp [hv]))]
    rw [sameMap (h := (s.filter a).contains) (fun v hv => by simp [hv])]
    exact holds
  · intro all
    apply List.all_eq_true.mpr
    intro key used
    exact beq_iff_eq.mpr (all key.contains (List.mem_filter.mp used).2)

theorem learn_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (learn f).Holds a := by
  intro e used
  obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp used
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
  exact (local_exact f (scopes_width hs).le b).mp he a (enclosed_model s model)

theorem learn_width {f : CNF Nat} {e : AffineEquation Nat} (used : e ∈ learn f) :
    e.vars.length = 4 := by
  obtain ⟨s,hs,he⟩ := List.mem_flatMap.mp used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  exact scopes_width hs

theorem local_count (f : CNF Nat) (s : Names) : (localRows f s).length ≤ 2 := by
  unfold localRows
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem scope_count (f : CNF Nat) : (scopes f).length ≤ f.length * f.length := by
  let ls := (f.map labels).dedup
  have leRows : ls.length ≤ f.length := by
    simpa [ls] using List.Sublist.length_le (List.dedup_sublist (f.map labels))
  have count : (unions ls).length = ls.length * ls.length := by
    unfold unions
    rw [List.length_flatMap]
    simp only [List.length_map,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul]
  change ((unions ls).filter _).dedup.length ≤ _
  exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans
    (count.le.trans (Nat.mul_le_mul leRows leRows)))

theorem learn_count (f : CNF Nat) : (learn f).length ≤ 2 * (f.length * f.length) := by
  have bound (ss : List Names) : (ss.flatMap (localRows f)).length ≤ 2 * ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have local_ := local_count f s
      omega
  exact (bound (scopes f)).trans (Nat.mul_le_mul_left 2 (scope_count f))

#print axioms scopes_width
#print axioms local_exact
#print axioms learn_sound
#print axioms learn_width
#print axioms local_count
#print axioms scope_count
#print axioms learn_count

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity
