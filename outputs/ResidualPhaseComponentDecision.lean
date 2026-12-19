import ResidualPhaseComponentFlags

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases names model)
open Implicate (Binary pair)

def offers (a b : Table) (f : Flag) : Bool :=
  a.any (fun x => b.any (fun y => add x y == f))

def merge (a b : Table) : Table := flags.filter (offers a b)

theorem merge_spec {a b : Table} {f : Flag} :
    f ∈ merge a b ↔ ∃ x ∈ a, ∃ y ∈ b, add x y = f := by
  simp only [merge,offers,List.mem_filter,mem_flags,true_and,List.any_eq_true,beq_iff_eq]

theorem merge_count (a b : Table) : (merge a b).length ≤ 4 := List.length_filter_le ..

def fold (ts : List Table) : Table := ts.reverse.foldl (fun tail head => merge head tail) [zero]

theorem fold_nil : fold [] = [zero] := rfl

theorem fold_cons (a : Table) (ts : List Table) : fold (a::ts) = merge a (fold ts) := by
  simp [fold,List.foldl_append]

theorem fold_count (ts : List Table) : (fold ts).length ≤ 4 := by
  cases ts
  · decide
  · rw [fold_cons]; exact merge_count ..

theorem fold_collect {ps : Board} {a : Nat → Bool} (menu : Phases → Table)
    (each : ∀ p ∈ ps, status p a ∈ menu p) : status (join ps) a ∈ fold (ps.map menu) := by
  induction ps with
  | nil => simp [join,collect,status,fold,zero]
  | cons p ps ih =>
    rw [List.map_cons,fold_cons,status_cons]
    exact merge_spec.mpr ⟨status p a,each p List.mem_cons_self,status (join ps) a,
      ih (fun q h => each q (List.mem_cons_of_mem _ h)),rfl⟩

theorem fold_witness {ps : Board} (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p) (menu : Phases → Table)
    (valid : ∀ p ∈ ps, ∀ f ∈ menu p, ExistsStatus p f) {f : Flag} (hit : f ∈ fold (ps.map menu)) :
    ∃ a, (∀ p ∈ ps, Safe p a) ∧ status (join ps) a = f := by
  induction ps generalizing f with
  | nil =>
    have same : f = zero := List.mem_singleton.mp hit
    subst f
    exact ⟨fun _ => false,by simp,rfl⟩
  | cons p ps ih =>
    obtain ⟨independent,tail⟩ := List.pairwise_cons.mp disjoint
    rw [List.map_cons,fold_cons,merge_spec] at hit
    obtain ⟨x,hx,y,hy,rfl⟩ := hit
    obtain ⟨a,aOK,aBits⟩ := valid p List.mem_cons_self x hx
    obtain ⟨b,bOK,bBits⟩ := ih tail (fun q h => binary q (List.mem_cons_of_mem _ h))
      (fun q h => valid q (List.mem_cons_of_mem _ h)) hy
    let z (v : Nat) := if v ∈ names p then a v else b v
    have headAgrees : ∀ v ∈ names p, z v = a v := fun v h => by simp [z,h]
    have tailAgrees : ∀ q ∈ ps, ∀ v ∈ names q, z v = b v := by
      intro q hq v hv
      have absent : v ∉ names p := fun hp => independent q hq v hp hv
      simp [z,absent]
    refine ⟨z,fun q hq => ?_,?_⟩
    · have shape := binary q hq
      rcases List.mem_cons.mp hq with rfl | next
      · exact safe_congr shape headAgrees aOK
      · exact safe_congr shape (tailAgrees q next) (bOK q next)
    · have agrees (v : Nat) (hv : v ∈ names (join ps)) : z v = b v := by
        obtain ⟨q,hq,inside⟩ := names_join.mp hv
        exact tailAgrees q hq v inside
      rw [status_cons,status_congr headAgrees,status_congr agrees,aBits,bBits]

theorem join_binary {ps : Board} (h : ∀ p ∈ ps, Binary p) : Binary (join ps) := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp hr
    exact (h p hp).1 r used
  · intro r hr
    obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp hr
    exact (h p hp).2 r used

def both (p : Phases) : Bool := TwoSAT.solve p.1 && TwoSAT.solve p.2

theorem both_exact {p : Phases} (h : Binary p) : both p = true ↔ BothSat p := by
  simp only [both, Bool.and_eq_true, TwoSAT.solve_eq_true_iff_mem, mem_TwoSAT, and_iff_right h.1,
    and_iff_right h.2, BothSat]

theorem both_pieces {ps : Board} (h : BothSat (join ps)) : ∀ p ∈ ps, BothSat p := by
  obtain ⟨⟨a, left⟩,⟨b,right⟩⟩ := h
  exact fun p hp => ⟨⟨a,(collect_eval ..).mp left p hp⟩,⟨b,(collect_eval ..).mp right p hp⟩⟩

theorem unsat_easy {p : Phases} (h : Binary p) (no : ¬ BothSat p) : Unate.WidthThree p := by
  classical
  by_cases left : p.1.Satisfiable
  · refine ⟨p.1, fun r hr => ((h.1 r hr).trans (by decide)), fun _ hv => name_side (b := false) hv, fun a => ?_⟩
    exact ⟨Or.inl,fun good => good.elim id (fun other => (no ⟨left,⟨a,other⟩⟩).elim)⟩
  · refine ⟨p.2, fun r hr => ((h.2 r hr).trans (by decide)), fun _ hv => name_side (b := true) hv, fun a => ?_⟩
    exact ⟨Or.inr,fun good => good.elim (fun other => (left ⟨a,other⟩).elim) id⟩

def reaches (k : Nat) (unknown : Bool) (prepared : Board) : Bool :=
  (fold (prepared.map (table k unknown))).contains full

def decidePrepared (k : Nat) (prepared : Board) : Option Bool :=
  if reaches k false prepared then some false else if reaches k true prepared then none else some true

def recognizeBoard (k : Nat) (ps : Board) : Option Bool :=
  if both (join ps) then decidePrepared k (ps.map pair) else some true

theorem lower_reaches {ps : Board} {k : Nat} (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p)
    (sat : BothSat (join ps)) (h : reaches k false (ps.map pair) = true) :
    ¬ Unate.WidthThree (join ps) := by
  have hit : full ∈ fold (ps.map (table k false ∘ pair)) := by
    simpa only [reaches,List.map_map,List.contains_iff_mem] using h
  obtain ⟨a,good,bits⟩ := fold_witness disjoint binary (table k false ∘ pair) (fun p hp _ hf =>
    lower_sound (binary p hp) hf) hit
  exact (hole_iff disjoint binary (both_pieces sat)).mpr ⟨a,good,(total_failure _ _).mp bits⟩

theorem upper_reaches {ps : Board} {k : Nat} (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p)
    (sat : BothSat (join ps)) (h : ¬ Unate.WidthThree (join ps)) : reaches k true (ps.map pair) = true := by
  obtain ⟨a,good,fail⟩ := (hole_iff disjoint binary (both_pieces sat)).mp h
  have hit := fold_collect (table k true ∘ pair) (fun p hp =>
    upper_complete (binary p hp) ⟨a,good p hp,rfl⟩)
  rw [(total_failure _ _).mpr fail] at hit
  simpa only [reaches,List.map_map,List.contains_iff_mem] using hit

theorem recognizeBoard_exact {ps : Board} {k : Nat} {b : Bool}
    (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p) (h : recognizeBoard k ps = some b) :
    b = true ↔ Unate.WidthThree (join ps) := by
  classical
  unfold recognizeBoard decidePrepared at h
  split at h
  · rename_i sat
    have live := (both_exact (join_binary binary)).mp sat
    split at h
    · rename_i rejected
      cases Option.some.inj h
      exact ⟨fun bad => (Bool.false_ne_true bad).elim,fun good => (lower_reaches disjoint binary live rejected good).elim⟩
    · split at h
      · contradiction
      · rename_i upper
        cases Option.some.inj h
        exact ⟨fun _ => by by_contra bad; exact upper (upper_reaches (k := k) disjoint binary live bad),fun _ => rfl⟩
  · rename_i unsat
    cases Option.some.inj h
    exact ⟨fun _ => unsat_easy (join_binary binary) (fun s => unsat ((both_exact (join_binary binary)).mpr s)),
      fun _ => rfl⟩

theorem recognizeBoard_total {ps : Board} (k : Nat) (cap : ∀ p ∈ ps, (Mixed.impure (pair p)).length ≤ k) :
    (recognizeBoard k ps).isSome = true := by
  have tables : (ps.map pair).map (table k false) = (ps.map pair).map (table k true) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun p hp => tables_agree k (pair p) (cap p hp)
  have levels : reaches k false (ps.map pair) = reaches k true (ps.map pair) := by
    simp only [reaches,tables]
  cases sat : both (join ps) <;> cases exactResult : reaches k true (ps.map pair) <;>
    simp [recognizeBoard,decidePrepared,levels,exactResult,sat]

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.recognizeBoard_exact
#print axioms CanonicalResidual.ProjectionWidth.Component.recognizeBoard_total
