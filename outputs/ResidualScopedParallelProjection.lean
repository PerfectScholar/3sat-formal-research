import ResidualParallelProjection

/-! Overlapping interiors can share a priority order when all ports remain exterior. -/
namespace CanonicalResidual.ScopedParallelProjection

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names Region Allowed Closed localRows outsideRows mem_local mem_outside)
open ParallelProjection (Presentation interiors mem_interiors project_eval)

structure Valid (k : Nat) (p : Presentation) : Prop where
  allowed : ∀ q ∈ p.2, Allowed p.1 k q.1 q.2
  exterior : ∀ q ∈ p.2, q.1.1 ∉ interiors p.2 ∧ q.1.2 ∉ interiors p.2

private theorem local_of_global {k : Nat} {p : Presentation} (valid : Valid k p)
    {q : Region} (hq : q ∈ p.2) {r : Clause Nat} (row : r ∈ localRows p.1 q.2)
    {l : Literal Nat} (hl : l ∈ r) (on : l.1 ∈ interiors p.2) : l.1 ∈ q.2 := by
  have h := (valid.allowed q hq).2.2.2.2.2.2 r row l hl
  exact h.resolve_right fun side => side.elim
    (fun eq => (valid.exterior q hq).1 (eq ▸ on)) (fun eq => (valid.exterior q hq).2 (eq ▸ on))

theorem project_exact {k : Nat} {p : Presentation} (valid : Valid k p) (a : Nat → Bool) :
    (ParallelProjection.project k p).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∉ interiors p.2, w v = a v) ∧ p.1.eval w = true := by
  classical
  rw [project_eval]
  constructor
  · rintro ⟨core,phases⟩
    have existsModel (q : Region) (hq : q ∈ p.2) :
        ∃ w : Nat → Bool, (∀ v ∉ q.2, w v = a v) ∧ (localRows p.1 q.2).eval w = true :=
      (TwoTerminal.summary_exact (valid.allowed q hq) a).mp (phases q hq)
    let model (q : Region) := if hq : q ∈ p.2 then Classical.choose (existsModel q hq) else a
    have localModel (q : Region) (hq : q ∈ p.2) :
        (∀ v ∉ q.2, model q v = a v) ∧ (localRows p.1 q.2).eval (model q) = true := by
      simpa only [model,dite_eq_left hq] using Classical.choose_spec (existsModel q hq)
    let first (v : Nat) := p.2.find? (fun q => q.2.contains v)
    let w (v : Nat) := (first v).elim (a v) (fun q => model q v)
    have outside (v : Nat) (off : v ∉ interiors p.2) : w v = a v := by
      have none : first v = none := List.find?_eq_none.mpr fun q hq used =>
        off (mem_interiors.mpr ⟨q,hq,List.contains_iff_mem.mp used⟩)
      simp [w,none]
    have sameOwner {r : Clause Nat} (hr : r ∈ p.1) {l m : Literal Nat}
        (hl : l ∈ r) (hm : m ∈ r) (left : l.1 ∈ interiors p.2) (right : m.1 ∈ interiors p.2) :
        first l.1 = first m.1 := by
      apply List.find?_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact ⟨fun used => local_of_global valid hq (mem_local.mpr ⟨hr,l,hl,used⟩) hm right,
        fun used => local_of_global valid hq (mem_local.mpr ⟨hr,m,hm,used⟩) hl left⟩
    refine ⟨w,outside,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases touched : ∃ l ∈ r, l.1 ∈ interiors p.2
    · obtain ⟨l,hl,hit⟩ := touched
      cases chosen : first l.1 with
      | none =>
        obtain ⟨q,hq,used⟩ := mem_interiors.mp hit
        exact ((List.find?_eq_none.mp chosen q hq) (List.contains_iff_mem.mpr used)).elim
      | some q =>
        have hq : q ∈ p.2 := List.mem_of_find?_eq_some chosen
        have chosenAt : l.1 ∈ q.2 := List.contains_iff_mem.mp
          (List.find?_some (p := fun q : Region => q.2.contains l.1) chosen)
        have row := (CNF.eval_eq_true_iff ..).mp (localModel q hq).2 r
          (mem_local.mpr ⟨hr,l,hl,chosenAt⟩)
        obtain ⟨m,hm,truth⟩ := (Clause.eval_eq_true_iff ..).mp row
        have agrees : w m.1 = model q m.1 := by
          by_cases on : m.1 ∈ interiors p.2
          · have other : first m.1 = some q := (sameOwner hr hl hm hit on).symm.trans chosen
            simp [w,other]
          · exact (outside _ on).trans ((localModel q hq).1 _
              (fun used => on (mem_interiors.mpr ⟨q,hq,used⟩))).symm
        exact (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,agrees.trans truth⟩
    · have kept := mem_outside.mpr ⟨hr,fun l hl hit => touched ⟨l,hl,hit⟩⟩
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp core r kept)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(outside _ (fun hit => touched ⟨l,hl,hit⟩)).trans truth⟩
  · rintro ⟨w,agree,holds⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r hr
      obtain ⟨original,off⟩ := mem_outside.mp hr
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp holds r original)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agree _ (off _ hl)).symm.trans truth⟩
    · intro q hq
      let adjusted (v : Nat) := if v ∈ q.2 then w v else a v
      refine (TwoTerminal.summary_exact (valid.allowed q hq) a).mpr
        ⟨adjusted,fun v off => ite_eq_right off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp holds r (mem_local.mp hr).1)
      have same : adjusted l.1 = w l.1 := by
        by_cases on : l.1 ∈ interiors p.2
        · exact ite_eq_left (local_of_global valid hq hr hl on)
        · exact (ite_eq_right (fun used => on (mem_interiors.mpr ⟨q,hq,used⟩))).trans (agree _ on).symm
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,same.trans truth⟩

abbrev Problem := CNF Nat × Names

def inScope (scope : Names) (q : Region) : Bool :=
  scope.contains q.1.1 && scope.contains q.1.2 && q.2.all (fun v => !scope.contains v)

theorem inScope_iff {scope : Names} {q : Region} :
    inScope scope q = true ↔ q.1.1 ∈ scope ∧ q.1.2 ∈ scope ∧ ∀ v ∈ q.2, v ∉ scope := by
  simp [inScope,List.all_eq_true,and_assoc]

def accepts (k : Nat) (p : Problem) (q : Region) : Bool :=
  inScope p.2 q && TwoTerminal.valid k p.1 q

def discover (k : Nat) (p : Problem) : List Region :=
  ((TwoTerminal.candidates k p.1).filter (accepts k p)).dedup

theorem discover_nodup (k : Nat) (p : Problem) : (discover k p).Nodup :=
  List.nodup_dedup _

def compile (k : Nat) (p : Problem) : Presentation := (p.1,discover k p)
def prepare (k : Nat) (p : Problem) : CNF Nat := ParallelProjection.project k (compile k p)

theorem discover_valid (k : Nat) (p : Problem) : Valid k (compile k p) := by
  have found {q : Region} (hq : q ∈ discover k p) :
      (q.1.1 ∈ p.2 ∧ q.1.2 ∈ p.2 ∧ ∀ v ∈ q.2, v ∉ p.2) ∧ Allowed p.1 k q.1 q.2 := by
    have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_dedup.mp hq)).2
    exact ⟨inScope_iff.mp both.1,(TwoTerminal.valid_iff ..).mp both.2⟩
  refine ⟨fun q hq => (found hq).2,fun q hq => ?_⟩
  have off (v : Nat) (vIn : v ∈ p.2) : v ∉ interiors (discover k p) := by
    intro used
    obtain ⟨r,hr,inside⟩ := mem_interiors.mp used
    exact (found hr).1.2.2 v inside vIn
  exact ⟨off _ (found hq).1.1,off _ (found hq).1.2.1⟩

theorem prepare_exact (k : Nat) (p : Problem) (a : Nat → Bool) :
    (prepare k p).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∉ interiors (discover k p), w v = a v) ∧ p.1.eval w = true :=
  project_exact (discover_valid k p) a

theorem cover_seed {k : Nat} {p : Problem} {q : Region} {seed : Nat}
    (left : q.1.1 ∈ p.1.distinctVars) (right : q.1.2 ∈ p.1.distinctVars)
    (inside : seed ∈ q.2) (scopeOK : inScope p.2 q = true) (good : Allowed p.1 k q.1 q.2) :
    seed ∈ interiors (discover k p) := by
  obtain ⟨listed,ok,sub⟩ := TwoTerminal.candidate_of_allowed left right good inside
  obtain ⟨leftScope,rightScope,away⟩ := inScope_iff.mp scopeOK
  let made : Region := (q.1,TwoTerminal.flood k p.1 q.1 seed)
  have scope : inScope p.2 made = true :=
    inScope_iff.mpr ⟨leftScope,rightScope,fun v hv => away v (sub hv)⟩
  have yes : accepts k p made = true :=
    Bool.and_eq_true_iff.mpr ⟨scope,(TwoTerminal.valid_iff ..).mpr ok⟩
  have found := TwoTerminal.flood_spec (good.2.2.2.2.1 inside)
    ⟨fun eq => good.2.1 (eq ▸ inside),fun eq => good.2.2.1 (eq ▸ inside)⟩ (k := k)
  exact mem_interiors.mpr ⟨made,List.mem_dedup.mpr (List.mem_filter.mpr ⟨listed,yes⟩),found.1⟩

def Covered (k : Nat) (p : Problem) : Prop :=
  ∀ r ∈ p.1, 2 < r.length →
    ∃ q : Region, q.1.1 ∈ p.1.distinctVars ∧ q.1.2 ∈ p.1.distinctVars ∧
      inScope p.2 q = true ∧ Allowed p.1 k q.1 q.2 ∧ ∃ l ∈ r, l.1 ∈ q.2

theorem width_of_covered {k : Nat} {p : Problem} (cover : Covered k p) :
    ∀ r ∈ prepare k p, r.length ≤ 2 := by
  apply ParallelProjection.project_width
  intro r hr
  obtain ⟨listed,off⟩ := mem_outside.mp hr
  by_contra! wide
  obtain ⟨q,left,right,scopeOK,good,l,hl,hit⟩ := cover r listed wide
  exact off l hl (cover_seed left right hit scopeOK good)

theorem covered_iff_width (k : Nat) (p : Problem) :
    Covered k p ↔ ∀ r ∈ prepare k p, r.length ≤ 2 := by
  refine ⟨width_of_covered,?_⟩
  intro binary r hr wide
  have touched : ∃ l ∈ r, l.1 ∈ interiors (discover k p) := by
    by_contra no
    have stays : r ∈ outsideRows p.1 (interiors (discover k p)) :=
      mem_outside.mpr ⟨hr,fun l hl on => no ⟨l,hl,on⟩⟩
    have remains : r ∈ prepare k p := List.mem_append_left _ stays
    exact (not_le_of_gt wide) (binary r remains)
  obtain ⟨l,hl,on⟩ := touched
  obtain ⟨q,hq,hit⟩ := mem_interiors.mp on
  obtain ⟨fromCandidate,checks⟩ := List.mem_filter.mp (List.mem_dedup.mp hq)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fromCandidate
  have live := TwoTerminal.mem_seeds.mp hs
  have passed := Bool.and_eq_true_iff.mp checks
  exact ⟨_,live.1,live.2.1,passed.1,(TwoTerminal.valid_iff ..).mp passed.2,l,hl,hit⟩

end CanonicalResidual.ScopedParallelProjection
