import ResidualAffinePropagationBarrier

/-! A series of three parallel guarded edges per stage can encode an arbitrary 3-CNF. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)
open AffinePropagationBarrier (row selector original)

def vertex (m i : Nat) : Eqn :=
  ⟨(if 0 < i then (row (i-1)).vars else []) ++ (if i < m then (row i).vars else []),
    decide (i = 0) ^^ decide (i = m)⟩

def board (m : Nat) : Equations := (List.range (m+1)).map (vertex m)

def encode (f : CNF Nat) : Query := (board f.length,(AffinePropagationBarrier.encode f).2)

private def stage (a : Assignment) (i : Nat) : Bool := ((row i).vars.map a).sum

private theorem first {m : Nat} (hm : 0 < m) (a : Assignment) :
    (vertex m 0).Holds a ↔ stage a 0 = true := by
  have ne : m ≠ 0 := by omega
  simp [vertex,AffineEquation.Holds,stage,hm,Ne.symm ne]

private theorem interior {m i : Nat} (start : 0 < i) (stop : i < m) (a : Assignment) :
    (vertex m i).Holds a ↔ stage a (i-1) = stage a i := by
  have firstNe : i ≠ 0 := by omega
  have lastNe : i ≠ m := by omega
  simp [vertex,AffineEquation.Holds,start,stop,firstNe,lastNe]
  change stage a (i-1) + stage a i = false ↔ _
  cases stage a (i-1) <;> cases stage a i <;> decide

private theorem last {m : Nat} (hm : 0 < m) (a : Assignment) :
    (vertex m m).Holds a ↔ stage a (m-1) = true := by
  have ne : m ≠ 0 := by omega
  simp [vertex,AffineEquation.Holds,stage,hm,ne]

private theorem rows_iff (m : Nat) (a : Assignment) :
    (board m).Holds a ↔ ∀ i < m, stage a i = true := by
  constructor
  · intro valid i
    induction i with
    | zero =>
      intro hi
      apply (first hi a).mp
      exact valid _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
    | succ i ih =>
      intro hi
      have positive : 0 < i+1 := by omega
      have ok : (vertex m (i+1)).Holds a :=
        valid _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
      have eq := (interior positive hi a).mp ok
      rw [← eq]
      exact ih (by omega)
  · intro valid e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have bound := List.mem_range.mp hi
    by_cases zero : m = 0
    · have eq : i = 0 := by omega
      subst m
      subst i
      rfl
    by_cases start : i = 0
    · subst i
      have hm : 0 < m := by omega
      exact (first hm a).mpr (valid 0 hm)
    by_cases stop : i = m
    · subst i
      exact (last (by omega) a).mpr (valid _ (by omega))
    · exact (interior (by omega) (by omega) a).mpr ((valid _ (by omega)).trans (valid _ (by omega)).symm)

theorem holds_iff (f : CNF Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (encode f) a ↔
      AffineUnitPropagation.Holds (AffinePropagationBarrier.encode f) a := by
  have previous : (AffinePropagationBarrier.encode f).1.Holds a ↔
      ∀ i < f.length, stage a i = true := by
    constructor
    · intro valid i hi
      have idx : i < f.zipIdx.length := by simpa using hi
      have present : (f[i],i) ∈ f.zipIdx := by simpa using (List.getElem_mem idx)
      exact valid (row i) (List.mem_map_of_mem present)
    · intro valid e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact valid _ (List.mem_zipIdx' hp).1
  exact (rows_iff f.length a).trans previous.symm |>.and Iff.rfl

theorem projection (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    (∃ b : Assignment, b ∘ original = a ∧ AffineUnitPropagation.Holds (encode f) b) ↔ f.eval a = true :=
  (exists_congr fun b => Iff.rfl.and (holds_iff f b)).trans (AffinePropagationBarrier.pointwise f valid a)

theorem sat_iff (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    AffineClauseVolume.Satisfiable (encode f) ↔ f.Satisfiable :=
  (exists_congr fun a => holds_iff f a).trans (AffinePropagationBarrier.sat_iff f valid)

private theorem stage_contains {i j k : Nat} (small : k ≤ 2) :
    selector i k ∈ (row j).vars ↔ i = j := by
  constructor
  · intro present
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with eq | eq | eq <;> unfold selector at eq <;> omega
  · rintro rfl
    have choices : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases choices with rfl | rfl | rfl <;> simp [row]

theorem selector_incidence {m i j k : Nat} (stageBound : i < m) (small : k ≤ 2) :
    selector i k ∈ (vertex m j).vars ↔ j = i ∨ j = i+1 := by
  by_cases positive : 0 < j <;> by_cases bound : j < m <;>
    simp [vertex,positive,bound,List.mem_append,stage_contains small] <;> omega

theorem row_shape {m j : Nat} (inBoard : j ≤ m) :
    (vertex m j).vars.Nodup ∧
      ∀ v ∈ (vertex m j).vars, ∃ i < m, ∃ k ≤ 2, v = selector i k := by
  have localNodup (i : Nat) : (row i).vars.Nodup := by
    simp [row,selector]
  have nonempty (i : Nat) {v : Nat} (h : v ∈ (row i).vars) : ∃ k ≤ 2, v = selector i k := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq | eq | eq
    · exact ⟨0,by decide,eq⟩
    · exact ⟨1,by decide,eq⟩
    · exact ⟨2,by decide,eq⟩
  by_cases positive : 0 < j <;> by_cases bound : j < m <;>
    simp only [vertex,positive,bound,ite_true,ite_false,List.nil_append,List.append_nil]
  · refine ⟨?_,?_⟩
    · rw [List.nodup_append]
      refine ⟨localNodup _,localNodup _,?_⟩
      rintro v hv _ hw rfl
      exact AffinePropagationBarrier.rows_disjoint (i := j-1) (j := j) (by omega) v hv hw
    · intro v hv
      rcases List.mem_append.mp hv with left | right
      · exact ⟨j-1,by omega,nonempty _ left⟩
      · exact ⟨j,bound,nonempty _ right⟩
  · refine ⟨localNodup _,?_⟩
    intro v hv
    exact ⟨j-1,by omega,nonempty _ hv⟩
  · exact ⟨localNodup _,fun _ hv => ⟨j,bound,nonempty _ hv⟩⟩
  · simp

theorem guard_width (f : CNF Nat) : ∀ c ∈ (encode f).2, c.length = 2 :=
  fun c hc => ((AffinePropagationBarrier.widths_and_live f).2 c hc).1

theorem labelled_guard (f : CNF Nat) {c : Clause Nat} (present : c ∈ (encode f).2) :
    ∃ i < f.length, ∃ k ≤ 2, ∃ l : Literal Nat, c = [(selector i k,false),(original l.1,l.2)] := by
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp present
  have hi := (List.mem_zipIdx' hp).1
  simp only [AffinePropagationBarrier.links,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact ⟨p.2,hi,0,by decide,_,rfl⟩
  · exact ⟨p.2,hi,1,by decide,_,rfl⟩
  · exact ⟨p.2,hi,2,by decide,_,rfl⟩

theorem vertices_count (f : CNF Nat) : (encode f).1.length = f.length+1 := by
  simp [encode,board]

theorem column_occurrences (f : CNF Nat) {i k : Nat} (hi : i < f.length) (hk : k ≤ 2)
    (j : Fin (encode f).1.length) :
    selector i k ∈ ((encode f).1[j.val]'j.isLt).vars ↔ j.val = i ∨ j.val = i+1 := by
  simpa only [encode,board,List.getElem_map,List.getElem_range] using selector_incidence (j := j.val) hi hk

theorem original_absent (f : CNF Nat) (v : Nat) (j : Fin (encode f).1.length) :
    original v ∉ ((encode f).1[j.val]'j.isLt).vars := by
  have bound : j.val ≤ f.length := by
    have lt : j.val < f.length+1 := j.isLt.trans_eq (vertices_count f)
    omega
  intro occurs
  have hit : original v ∈ (vertex f.length j.val).vars := by
    simpa only [encode,board,List.getElem_map,List.getElem_range] using occurs
  obtain ⟨i,_,k,hk,eq⟩ := (row_shape bound).2 _ hit
  unfold original selector at eq
  omega

end CanonicalResidual.PhaseJoin.GuardedParityPath

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.projection
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.selector_incidence
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.column_occurrences
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.original_absent
