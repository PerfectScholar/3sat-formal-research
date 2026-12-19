import ModThreeResidueBoundaryAliasFixedNative

/-! Read the sparse ternary cells directly from the forced-pivot
construction. Their unordered three-position supports never repeat. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard

open Cslib.Logic.PL Cslib.Complexity
open DenseCode (Supported count width left right job)
open ResiduePairs (Entry)
open Peel (Accepts)

set_option maxHeartbeats 3700000
set_option maxRecDepth 21200

abbrev Address := Nat × Bool

def addresses (q : ResidueReadouts.Input) : List Address :=
  (List.range (count q)).flatMap fun j => [(j,false),(j,true)]

def endpoint (q : ResidueReadouts.Input) (a : Address) : Entry :=
  if a.2 then (job q a.1).2 else (job q a.1).1

def cell (q : ResidueReadouts.Input) (a : Address) : Cell :=
  let p := endpoint q a
  ⟨left q p.1,right q p.1,a.1,p.2⟩

def cells (q : ResidueReadouts.Input) : List Cell := (addresses q).map (cell q)

def graphCells (g : Graph) : List Cell := cells (Hard.encode g)

theorem address_mem {q : ResidueReadouts.Input} {a : Address} :
    a ∈ addresses q ↔ a.1 < count q := by
  constructor
  · intro used
    obtain ⟨j,hj,arm⟩ := List.mem_flatMap.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at arm
    rcases arm with rfl | rfl <;> exact List.mem_range.mp hj
  · rintro h
    rcases a with ⟨j,b⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr h,by cases b <;> simp⟩

theorem addresses_nodup (q : ResidueReadouts.Input) : (addresses q).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => by simp,List.nodup_range.imp ?_⟩
  intro j k ne
  apply List.disjoint_left.mpr
  intro a aj ak
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aj ak
  have isJ : a.1 = j := aj.elim (congrArg Prod.fst) (congrArg Prod.fst)
  have isK : a.1 = k := ak.elim (congrArg Prod.fst) (congrArg Prod.fst)
  exact ne (isJ.symm.trans isK)

theorem endpoint_scope {q : ResidueReadouts.Input} (good : Supported q) {s : Address}
    (fit : s.1 < count q) : (endpoint q s).1 < q.1.length := by
  have scope := good.2 _ (DenseCode.job_mem fit)
  cases h : s.2 with
  | false => simpa [endpoint,h] using scope.1
  | true => simpa [endpoint,h] using scope.2.1

theorem cell_scope {q : ResidueReadouts.Input} (good : Supported q) {s : Address}
    (fit : s.1 < count q) : Scoped (width q) (cell q s) := by
  let v := (endpoint q s).1
  have interior := endpoint_scope good fit
  refine ⟨DenseCode.bound_left interior,DenseCode.bound_right interior,DenseCode.pivot_in_width fit,?_⟩
  change left q v ≠ right q v ∧ left q v ≠ s.1 ∧ right q v ≠ s.1
  simp only [right,left]
  omega

theorem cells_scoped {q : ResidueReadouts.Input} (good : Supported q) :
    ∀ c ∈ cells q,Scoped (width q) c := by
  intro c used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  exact cell_scope good (address_mem.mp hs)

theorem cells_valid {q : ResidueReadouts.Input} (good : Supported q) : Valid (width q) (cells q) := by
  intro k fit
  apply cells_scoped good
  unfold readCell
  rw [List.getD_eq_getElem _ _ fit]
  exact List.getElem_mem _

private theorem atom_present {q : ResidueReadouts.Input} {s : Address} (fit : s.1 < count q) :
    DenseCode.atom q s.1 (endpoint q s) ∈ DenseCode.dense q := by
  apply DenseCode.dense_member.mpr
  refine ⟨s.1,fit,?_⟩
  cases h : s.2 <;> simp [endpoint,h]

theorem cell_value {q : ResidueReadouts.Input} (good : Supported q) {s : Address}
    (fit : s.1 < count q) (a : Nat → Bool) :
    Alias.Holds (cell q s) a ↔ value (DenseCode.atom q s.1 (endpoint q s)) (seed (width q) a) ≠ 2 :=
  (DenseCode.atom_exact fit (endpoint q s) (endpoint_scope good fit) a).symm

theorem cells_models {q : ResidueReadouts.Input} (good : Supported q) (a : Nat → Bool) :
    Alias.Models (cells q) a ↔ ∀ r ∈ DenseCode.dense q,value r (seed (width q) a) ≠ 2 := by
  constructor
  · intro models r used
    obtain ⟨j,fit,rfl | rfl⟩ := DenseCode.dense_member.mp used
    · have hit : cell q (j,false) ∈ cells q := List.mem_map_of_mem (address_mem.mpr fit)
      exact (cell_value good (s := (j,false)) fit a).mp (models _ hit)
    · have hit : cell q (j,true) ∈ cells q := List.mem_map_of_mem (address_mem.mpr fit)
      exact (cell_value good (s := (j,true)) fit a).mp (models _ hit)
  · intro allowed c used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    have fit := address_mem.mp hs
    exact (cell_value good fit a).mpr (allowed _ (atom_present fit))

theorem cells_exact {q : ResidueReadouts.Input} (good : Supported q) :
    (∃ a : Nat → Bool,Alias.Models (cells q) a) ↔ Accepts (width q) (DenseCode.dense q) :=
  exists_congr (cells_models good)

theorem graph_exact (g : Graph) :
    (∃ a : Nat → Bool,Alias.Models (graphCells g) a) ↔ g ∈ ThreeColoring :=
  (cells_exact (DenseCode.graph_supported g)).trans (DenseCode.encodeGraph_exact g)

theorem assembled_graph_exact (g : Graph) :
    (assemble (width (Hard.encode g)) (graphCells g)).OneSatisfiable ↔ g ∈ ThreeColoring := by
  have valid := cells_valid (DenseCode.graph_supported g)
  exact (assembled_exact valid).trans
    ((exists_congr (Alias.models_accepts (graphCells g))).symm.trans (graph_exact g))

/-- The pivot is the only coordinate below the pivot count. Within a pivot,
the two endpoints have disjoint blocks, so the support also identifies the arm. -/
theorem support_injective {q : ResidueReadouts.Input} (good : Supported q) {a b : Address}
    (ha : a ∈ addresses q) (hb : b ∈ addresses q)
    (same : Alias.key (cell q a) = Alias.key (cell q b)) : a = b := by
  have perm := (Alias.key_exact _ _).mp same
  let u := (endpoint q a).1
  let v := (endpoint q b).1
  have haFit := address_mem.mp ha
  have hbFit := address_mem.mp hb
  have hitZ : a.1 ∈ [left q v,right q v,b.1] :=
    perm.mem_iff.mp (show a.1 ∈ Alias.ports (cell q a) by simp [Alias.ports,cell])
  have hitX : left q u ∈ [left q v,right q v,b.1] :=
    perm.mem_iff.mp (show left q u ∈ Alias.ports (cell q a) by simp [Alias.ports,cell,u])
  simp only [List.mem_cons,List.not_mem_nil,or_false,left,right] at hitZ hitX
  have pivots : a.1 = b.1 := by omega
  have endpoints : (endpoint q a).1 = (endpoint q b).1 := by
    change u = v
    omega
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  change i = j at pivots
  subst j
  have apart := (good.2 _ (DenseCode.job_mem haFit)).2.2
  cases s <;> cases t <;> simp [endpoint] at endpoints ⊢
  · exact apart endpoints
  · exact apart endpoints.symm

theorem distinct_supports {q : ResidueReadouts.Input} (good : Supported q) :
    ((cells q).map Alias.key).Nodup := by
  rw [cells,List.map_map]
  exact (List.nodup_map_iff_inj_on (addresses_nodup q)).mpr
    (fun _ ha _ hb same => support_injective good ha hb same)

private theorem cannot_self_match (c : Cell) : Alias.matched c c = false := by
  have phase : ∀ p : F,((p == 1 && p == 2) || (p == 2 && p == 1)) = false := by
    decide +kernel
  simp [Alias.matched,phase]

theorem no_matches_of_distinct {cs : List Cell} (distinct : (cs.map Alias.key).Nodup)
    {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs) : Alias.matched c d = false := by
  cases hit : Alias.matched c d
  · rfl
  · have sameKey := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
    have same := List.inj_on_of_nodup_map distinct hc hd sameKey
    subst d
    rw [cannot_self_match] at hit
    contradiction

theorem no_matches {q : ResidueReadouts.Input} (good : Supported q)
    {c d : Cell} (hc : c ∈ cells q) (hd : d ∈ cells q) : Alias.matched c d = false :=
  no_matches_of_distinct (distinct_supports good) hc hd

theorem stable_of_distinct {cs : List Cell} (distinct : (cs.map Alias.key).Nodup) :
    Alias.normalize cs = cs :=
  (Alias.Fixed.stable_exact _).mpr (fun c hc d hd hit => by
    rw [no_matches_of_distinct distinct hc hd] at hit
    contradiction)

theorem cells_stable {q : ResidueReadouts.Input} (good : Supported q) :
    Alias.normalize (cells q) = cells q :=
  stable_of_distinct (distinct_supports good)

theorem saturation_of_stable {cs : List Cell} (fixed : Alias.normalize cs = cs) :
    Alias.Fixed.saturate cs = cs := by
  rw [Alias.Fixed.saturate_eq]
  generalize Alias.Fixed.budget cs = k
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,fixed,ih]

theorem saturation_fixed_input {q : ResidueReadouts.Input} (good : Supported q) :
    Alias.Fixed.saturate (cells q) = cells q :=
  saturation_of_stable (cells_stable good)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard
