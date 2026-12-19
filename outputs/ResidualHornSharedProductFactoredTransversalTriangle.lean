import ResidualHornSharedProductFactoredTransversalFansEncoded
import ResidualHornSharedProductFactoredTransversalFixed

/-! Complete each odd triple with internal exclusions. They enforce exactly
    one selected occurrence and provide shared support without external fans. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedJoinHardness (Frames Joint pick)
open Fans (conflictEdges)

set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

def triangle (i : Nat) : Fans.Graph :=
  [(slot i 0,slot i 1),(slot i 0,slot i 2),(slot i 1,slot i 2)]

def localEdges (f : CNF Nat) : Fans.Graph := (List.range (f.length+1)).flatMap triangle

def graph (f : CNF Nat) : Fans.Graph := localEdges f ++ conflictEdges (marks f)

def edgeRows (g : Fans.Graph) : CNF Nat := g.map fun p => edge p.1 p.2

def encode (f : CNF Nat) : Frames := (edgeRows (graph f),board f)

theorem local_mem {f : CNF Nat} {p : Nat × Nat} :
    p ∈ localEdges f ↔ ∃ i < f.length+1, p ∈ triangle i := by
  simp [localEdges]

theorem triangle_mem {i : Nat} {u v : Nat} (used : (u,v) ∈ triangle i) :
    ∃ j < 3, ∃ k < 3, j < k ∧ u = slot i j ∧ v = slot i k := by
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
  rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,by decide,1,by decide,by decide,rfl,rfl⟩
  · exact ⟨0,by decide,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨1,by decide,2,by decide,by decide,rfl,rfl⟩

theorem graph_shaped (f : CNF Nat) : Fans.Shaped f (graph f) := by
  rintro ⟨u,v⟩ used
  rcases List.mem_append.mp used with inside | between
  · obtain ⟨i,hi,there⟩ := local_mem.mp inside
    obtain ⟨j,hj,k,hk,less,rfl,rfl⟩ := triangle_mem there
    refine ⟨?_,?_,?_⟩
    · dsimp [slot]; omega
    · simpa only [Fans.slot_block i hj] using hi
    · simpa only [Fans.slot_block i hk] using hi
  · exact Fans.packed_shape f (u,v) (List.mem_append_right _ between)

theorem ordinary_eq (f : CNF Nat) :
    (encode f).1 = edgeRows (localEdges f) ++ conflicts (marks f) := by
  simp [encode,graph,edgeRows,conflictEdges,conflicts,List.map_flatMap,List.map_map,Function.comp_def]

theorem source_eq (f : CNF Nat) : source (encode f) = Fans.query f (graph f) := by
  simp [source,encode,Fans.query,edgeRows,List.map_map,Function.comp_def]

theorem exactly_one {f : CNF Nat} {a : Assignment} (ord : (encode f).1.eval a = true)
    (aff : (board f).Holds a) {i : Nat} (small : i < f.length+1) :
    (a (slot i 0),a (slot i 1),a (slot i 2)) =
      (true,false,false) ∨
    (a (slot i 0),a (slot i 1),a (slot i 2)) =
      (false,true,false) ∨
    (a (slot i 0),a (slot i 1),a (slot i 2)) =
      (false,false,true) := by
  have reads (u v : Nat) (h : (u,v) ∈ triangle i) : ¬ (a u = true ∧ a v = true) :=
    (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ord _
      (List.mem_map_of_mem (List.mem_append_left _ (local_mem.mpr ⟨i,small,h⟩))))
  have p01 := reads (slot i 0) (slot i 1) (by simp [triangle])
  have p02 := reads (slot i 0) (slot i 2) (by simp [triangle])
  have p12 := reads (slot i 1) (slot i 2) (by simp [triangle])
  have odd := (row_exact i a).mp (aff _ (List.mem_map_of_mem (List.mem_range.mpr small)))
  cases a0 : a (slot i 0) <;> cases a1 : a (slot i 1) <;> cases a2 : a (slot i 2) <;> simp_all

private theorem extend_in_triangle {f : CNF Nat} (a : Assignment) {i : Nat}
    (live : i < f.length+1) {u v : Nat} (t : (u,v) ∈ triangle i) :
    (edge u v).eval (extend f a) = true := by
  obtain ⟨j,hj,k,hk,less,rfl,rfl⟩ := triangle_mem t
  apply (edge_exact ..).mpr
  have options : (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) ∨ (j = 1 ∧ k = 2) := by omega
  cases i with
  | zero => rcases options with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [extend,slot]
  | succ i =>
    have within : i < f.length := by omega
    let c := f[i]
    have entry : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem within)
    rw [extend_mark entry hj,extend_mark entry hk]
    have exclusive (x y z : Bool) :
        ¬ (pick j x y z = true ∧ pick k x y z = true) := by
      rcases options with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        cases x <;> cases y <;> cases z <;> decide
    exact exclusive ((c.getD 0 (0,false)).eval a) ((c.getD 1 (0,false)).eval a)
      ((c.getD 2 (0,false)).eval a)

theorem extend_accepts (f : CNF Nat) (a : Assignment) :
    (encode f).1.eval (extend f a) = true := by
  rw [ordinary_eq,CNF.eval_eq_true_iff]
  intro c hc
  rcases List.mem_append.mp hc with inside | others
  · obtain ⟨⟨u,v⟩,edgeUsed,rfl⟩ := List.mem_map.mp inside
    obtain ⟨i,hi,t⟩ := local_mem.mp edgeUsed
    exact extend_in_triangle a hi t
  · exact (CNF.eval_eq_true_iff ..).mp (extend_ordinary f a) c (List.mem_append_right _ others)

def resetDummy (a : Assignment) : Assignment := fun v => if v < 3 then v == 1 else a v

theorem reset_affine {f : CNF Nat} {a : Assignment} (on : (board f).Holds a) :
    (board f).Holds (resetDummy a) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  cases i with
  | zero => exact (row_exact ..).mpr rfl
  | succ i =>
    have same (j : Nat) : resetDummy a (slot (i+1) j) = a (slot (i+1) j) := by
      have enough : ¬ slot (i+1) j < 3 := by dsimp [slot]; omega
      exact ite_eq_right enough
    have parity := (row_exact ..).mp (on _ hr)
    apply (row_exact ..).mpr
    rw [same 0,same 1,same 2]
    exact parity

theorem reset_accepts {f : CNF Nat} {a : Assignment} (ord : (encode f).1.eval a = true) :
    (ordinary f).eval (resetDummy a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  simp only [ordinary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((rfl | rfl) | attached) | conflict
  · exact (edge_exact ..).mpr (fun h => Bool.false_ne_true h.1)
  · exact (edge_exact ..).mpr (fun h => Bool.false_ne_true h.1)
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp attached
    exact (edge_exact ..).mpr (fun h => Bool.false_ne_true h.1)
  · obtain ⟨l,hl,r,hr,_,rfl⟩ := conflict_mem.mp conflict
    have forOld : edge l.1 r.1 ∈ (encode f).1 := by
      rw [ordinary_eq]
      exact List.mem_append_right _ conflict
    have both := (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ord _ forOld)
    apply (edge_exact ..).mpr
    simpa [resetDummy,Nat.not_lt_of_ge (mark_lower hl),Nat.not_lt_of_ge (mark_lower hr)] using both

theorem encode_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length = 3) :
    Joint (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ord,aff⟩
    exact ⟨_,project_models width (reset_accepts ord) (reset_affine aff)⟩
  · rintro ⟨a,on⟩
    exact ⟨_,extend_accepts f a,extend_affine width on⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle
