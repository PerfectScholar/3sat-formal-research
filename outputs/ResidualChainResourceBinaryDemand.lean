import ResidualChainResourceDemandTrim
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Falsifying a target can expose a binary consequence test in the earlier demand rows. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 710000

def outside (target r : List Nat) : List Nat := r.filter fun x => !target.contains x

def binaryRows (target : List Nat) (rows : Demands) : Demands :=
  (rows.map (outside target)).filter fun q => decide (q.length ≤ 2)

def query (table : CNF Nat) (rows : Demands) (target : List Nat) : CNF Nat :=
  table ++ positiveRows (binaryRows target rows)

theorem width_query {table : CNF Nat} {rows : Demands} {target : List Nat}
    (width : ∀ c ∈ table,c.length ≤ 2) : ∀ c ∈ query table rows target,c.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with base | short
  · exact width _ base
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp short
    simpa using of_decide_eq_true (List.mem_filter.mp hq).2

theorem table_width (f : CNF Nat) : ∀ r ∈ collisionTable f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨x,y,_,rfl⟩ := table_row hr
  exact le_rfl

private theorem outside_mem {target r : List Nat} {x : Nat} : x ∈ outside target r ↔ x ∈ r ∧ x ∉ target := by
  simp [outside]

private def erase (target : List Nat) (a : Nat → Bool) (x : Nat) : Bool :=
  !target.contains x && a x

private theorem table_erase {f : CNF Nat} {a : Nat → Bool} (model : (collisionTable f).eval a = true)
    (target : List Nat) : (collisionTable f).eval (erase target a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have before := (CNF.eval_eq_true_iff ..).mp model _ hr
  obtain ⟨x,y,_,rfl⟩ := table_row hr
  have disj : a x = false ∨ a y = false := by simpa [Clause.eval_cons,Literal.eval,Bool.or_eq_true] using before
  rcases disj with off | off <;> simp [Clause.eval_cons,Literal.eval,erase,off]

theorem query_sat (f : CNF Nat) (rows : Demands) (target : List Nat) :
    (query (collisionTable f) rows target).Satisfiable ↔ ∃ a,
      (collisionTable f).eval a = true ∧ ¬ DemandTrim.Holds a target ∧
        ∀ r ∈ rows, (outside target r).length ≤ 2 → DemandTrim.Holds a r := by
  constructor
  · rintro ⟨a,model⟩
    rw [query,CNF.eval_append,Bool.and_eq_true,positiveRows_eval] at model
    refine ⟨erase target a,table_erase model.1 target,?_,?_⟩
    · rintro ⟨x,hx,on⟩
      simp [erase] at on
      exact on.1 hx
    · intro r hr width
      have selected : outside target r ∈ binaryRows target rows := List.mem_filter.mpr
        ⟨List.mem_map_of_mem hr,decide_eq_true width⟩
      obtain ⟨x,hx,on⟩ := model.2 _ selected
      have place := outside_mem.mp hx
      exact ⟨x,place.1,by simp [erase,place.2,on]⟩
  · rintro ⟨a,model,denied,prior⟩
    refine ⟨a,?_⟩
    rw [query,CNF.eval_append,Bool.and_eq_true,positiveRows_eval]
    refine ⟨model,?_⟩
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    obtain ⟨x,hx,on⟩ := prior r hr (of_decide_eq_true (List.mem_filter.mp hq).2)
    exact ⟨x,outside_mem.mpr ⟨hx,fun present => denied ⟨x,present,on⟩⟩,on⟩

def discharge (table : CNF Nat) (rows : Demands) (target : List Nat) : Bool :=
  !TwoSAT.solve (query table rows target)

theorem discharge_exact (f : CNF Nat) (rows : Demands) (target : List Nat) :
    discharge (collisionTable f) rows target = true ↔ ∀ a,
      (collisionTable f).eval a = true →
      (∀ r ∈ rows,(outside target r).length ≤ 2 → DemandTrim.Holds a r) → DemandTrim.Holds a target := by
  have width := width_query (rows := rows) (target := target) (table_width f)
  have solve := (TwoSAT.solve_eq_true_iff _).trans (and_iff_right width)
  classical
  have negative : discharge (collisionTable f) rows target = true ↔
      ¬ TwoSAT.solve (query (collisionTable f) rows target) = true := by
    cases result : TwoSAT.solve (query (collisionTable f) rows target) <;> simp [discharge,result]
  rw [negative,solve,query_sat]
  constructor
  · intro clear a model prior
    by_contra off
    exact clear ⟨a,model,off,prior⟩
  · rintro all ⟨a,model,denied,prior⟩
    exact denied (all a model prior)

def keep (table : CNF Nat) (rows : Demands) (p : List Nat × Nat) : Bool :=
  !discharge table (rows.take p.2) p.1

def trim (table : CNF Nat) (rows : Demands) : Demands :=
  (rows.zipIdx.filter (keep table rows)).map Prod.fst

theorem trim_sublist (table : CNF Nat) (rows : Demands) : (trim table rows).Sublist rows := by
  have sub := (List.filter_sublist (p := keep table rows) (l := rows.zipIdx)).map Prod.fst
  simpa [trim,List.zipIdx_map_fst] using sub

theorem trim_eval {f : CNF Nat} {rows : Demands} {a : Nat → Bool} (model : (collisionTable f).eval a = true) :
    (positiveRows (trim (collisionTable f) rows)).eval a = true ↔ (positiveRows rows).eval a = true := by
  rw [positiveRows_eval,positiveRows_eval]
  constructor
  · intro survives
    have live (i : Nat) : ∀ hi : i < rows.length,DemandTrim.Holds a rows[i] := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases drops : discharge (collisionTable f) (rows.take i) rows[i] = true
        · apply (discharge_exact f _ _).mp drops a model
          intro r hr _
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
          have inRows : j < rows.length := hj.trans_le (List.length_take_le' i rows)
          have earlier : j < i := hj.trans_le (List.length_take_le _ _)
          simpa [List.getElem_take] using ih j earlier inRows
        · apply survives
          apply List.mem_map.mpr
          refine ⟨(rows[i],i),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
          · exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
          · simp [keep,drops]
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    exact live i hi
  · intro all r hr
    exact all r ((trim_sublist ..).subset hr)

theorem project_trim_eval (f : CNF Nat) (rows : Demands) (a : Nat → Bool) :
    (project f (trim (collisionTable f) rows)).eval a = true ↔ (project f rows).eval a = true := by
  simp only [project,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,(trim_eval h.1).mp h.2⟩,fun h => ⟨h.1,(trim_eval h.1).mpr h.2⟩⟩

theorem project_trim_sat (f : CNF Nat) (rows : Demands) :
    (project f (trim (collisionTable f) rows)).Satisfiable ↔ (project f rows).Satisfiable :=
  exists_congr (project_trim_eval f rows)

end CanonicalResidual.ChainMatching.Resources.Lifting.BinaryDemand
