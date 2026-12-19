import ModThreeResidueLayout

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout

open Peel (patch reads owners Accepts)
open PlanePivot (tail)

set_option maxHeartbeats 2750000
set_option maxRecDepth 19000

def atCoordinate (ws : List Word) (i : Nat) : Option Word :=
  ws.find? (fun w => w.getD i 0 != 0)

def restore (js : List Nat) (ws : List Word) (w : Nat → List Bool) (b : Nat → Bool) (i : Nat) : Bool :=
  if js.contains i then b i
  else (atCoordinate ws i).elim false (fun u => (w (ws.idxOf u)).getD i false)

private theorem atCoordinate_exact {ws : List Word} (safe : disjoint ws = true)
    {u : Word} (hu : u ∈ ws) {i : Nat} (active : u.getD i 0 ≠ 0) : atCoordinate ws i = some u := by
  cases h : atCoordinate ws i with
  | none =>
    have no := List.find?_eq_none.mp h u hu
    exact (no (bne_iff_ne.mpr active)).elim
  | some v =>
    have hv : v ∈ ws := List.mem_of_find?_eq_some h
    have on : v.getD i 0 ≠ 0 :=
      bne_iff_ne.mp (List.find?_some (p := fun w : Word => w.getD i 0 != 0) h)
    have eq : v = u := by
      by_contra ne
      obtain off | off := disjoint_at safe hv hu ne i
      · exact on off
      · exact active off
    exact congrArg some eq

theorem restore_selected_reads {n : Nat} {rows : System} {js : List Nat}
    (subset : js ⊆ pivots n rows) (cover : covered rows js = true)
    (safe : disjoint (blockList rows js) = true)
    {u : Word} (hu : u ∈ blockList rows js) {i : Nat} (active : u.getD i 0 ≠ 0)
    (w : Nat → List Bool) (b : Nat → Bool) :
    restore js (blockList rows js) w b i = (w ((blockList rows js).idxOf u)).getD i false := by
  have off : i ∉ js := fun h => active (block_ignores_selected subset cover hu h)
  simp [restore,off,atCoordinate_exact safe hu active]

theorem restore_reads {n : Nat} {rows : System}
    (cover : covered rows (pivots n rows) = true)
    (safe : disjoint (blockList rows (pivots n rows)) = true)
    {u : Word} (hu : u ∈ blockList rows (pivots n rows)) {i : Nat} (active : u.getD i 0 ≠ 0)
    (w : Nat → List Bool) (b : Nat → Bool) :
    restore (pivots n rows) (blockList rows (pivots n rows)) w b i =
      (w ((blockList rows (pivots n rows)).idxOf u)).getD i false :=
  restore_selected_reads (fun _ h => h) cover safe hu active w b

private theorem dot_of_agreement {n : Nat} {u : Word} (size : u.length = n)
    (a : Nat → Bool) (z : List Bool)
    (equal : ∀ i,u.getD i 0 ≠ 0 → a i = z.getD i false) :
    dot u (seed n a) = dot u (z.map bit) := by
  have expand (ys : List F) : dot u ys =
      ((CoordinateMasks.active u 0).map (fun p => p.1 * ys.getD p.2 0)).sum := by
    simpa [value] using CoordinateMasks.value_active ⟨u,0⟩ ys
  rw [expand,expand]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have seen : (⟨u,0⟩ : Row).coeffs.length = n := size
  rw [bit_at _ (active_lt seen hp)]
  have slot := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hp).1
  have coeff : u.getD p.2 0 = p.1 := by simp [List.getD_eq_getElem?_getD,slot]
  have nz : u.getD p.2 0 ≠ 0 := coeff ▸ bne_iff_ne.mp (List.mem_filter.mp hp).2
  have mapped : (z.map bit).getD p.2 0 = bit (z.getD p.2 false) :=
    List.getD_map z false bit (n := p.2)
  rw [mapped,equal p.2 nz]

private theorem patch_same (a : Nat → Bool) (j : Nat) : patch a j (a j) = a := by
  funext i
  by_cases same : i = j <;> simp [patch,same]

private theorem full_block {ws : List Word} {rows : System} {js : List Nat} {u : Word}
    (hu : u ∈ ws) :
    ResidueReadouts.block (ws,links rows js ws) (ws.idxOf u) = u :=
  List.getD_idxOf hu []

theorem selected_exact {n : Nat} {rows : System} {js : List Nat}
    (size : Width n rows) (subset : js ⊆ pivots n rows)
    (cover : covered rows js = true) (safe : disjoint (blockList rows js) = true) :
    ResidueReadouts.Satisfiable (blockList rows js,links rows js (blockList rows js)) ↔ Accepts n rows := by
  let ws := blockList rows js
  let data : ResidueReadouts.Input := (ws,links rows js ws)
  change ResidueReadouts.Satisfiable data ↔ Accepts n rows
  have width (u : Word) (hu : u ∈ ws) : u.length = n := selected_block_width size subset hu
  have blockRead (u : Word) (hu : u ∈ ws) (bs : List Bool) :
      ResidueReadouts.read data (ws.idxOf u) bs = dot u (bs.map bit) := by
    unfold ResidueReadouts.read
    rw [full_block hu]
  constructor
  · rintro ⟨w,_,valid⟩
    classical
    have pair (j : Nat) (hj : j ∈ js) :=
      valid (packet rows ws j) (List.mem_map_of_mem hj)
    let b (j : Nat) : Bool := if h : j ∈ js then Classical.choose (pair j h) else false
    let a := restore js ws w b
    have sameBit (j : Nat) (hj : j ∈ js) : a j = Classical.choose (pair j hj) := by
      simp [a,restore,hj,b]
    have decoded (u : Word) (hu : u ∈ ws) :
        ResidueReadouts.read data (ws.idxOf u) (w (ws.idxOf u)) = dot u (seed n a) := by
      rw [blockRead u hu]
      exact (dot_of_agreement (width u hu) a _ (fun i hi => restore_selected_reads subset cover safe hu hi w b)).symm
    have axis {j : Nat} (hj : j ∈ js) {r : Row} (used : r ∈ rows) (pivot : reads r j = true)
        (source : tail j r ∈ ws)
        (h : ResidueReadouts.read data (ws.idxOf (tail j r)) (w (ws.idxOf (tail j r))) +
          bit (Classical.choose (pair j hj)) ≠ ParallelPivot.pole j r) :
        value r (seed n a) ≠ 2 := by
      rw [decoded _ source,← sameBit j hj] at h
      have ok := (ParallelPivot.row_exact (size r used) pivot rfl a (a j)).mpr h
      exact (patch_same a j) ▸ ok
    refine ⟨a,fun r hr => ?_⟩
    obtain ⟨j,hj,pivot,_⟩ := covered_exact cover hr
    have axisRows : r ∈ [(axes rows j).1,(axes rows j).2] :=
      axes_members (subset hj) ▸ List.mem_filter.mpr ⟨hr,pivot⟩
    have choices := Classical.choose_spec (pair j hj)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at axisRows
    rcases axisRows with rfl | rfl
    · exact axis hj hr pivot (source_block hj).1 choices.1
    · exact axis hj hr pivot (source_block hj).2 choices.2
  · rintro ⟨a,model⟩
    let w (_ : Nat) := (List.range n).map a
    have encoded : ((List.range n).map a).map bit = seed n a := by simp [seed,List.map_map]
    have validWidth (v : Nat) (hv : v ∈ ResiduePairs.names data.2) :
        (w v).length = (ResidueReadouts.block data v).length := by
      obtain ⟨e,used,which⟩ := ResiduePairs.names_exact.mp hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      rcases which with e | e
      · rw [← e]
        change ((List.range n).map a).length = (ResidueReadouts.block data (ws.idxOf (tail j (axes rows j).1))).length
        rw [full_block (source_block hj).1,width _ (source_block hj).1]
        simp
      · rw [← e]
        change ((List.range n).map a).length = (ResidueReadouts.block data (ws.idxOf (tail j (axes rows j).2))).length
        rw [full_block (source_block hj).2,width _ (source_block hj).2]
        simp
    have axis {j : Nat} {r : Row} (hr : r ∈ rows) (seen : reads r j = true) (hu : tail j r ∈ ws) :
        ResidueReadouts.read data (ws.idxOf (tail j r)) (w (ws.idxOf (tail j r))) +
          bit (a j) ≠ ParallelPivot.pole j r := by
      rw [blockRead _ hu,show (w (ws.idxOf (tail j r))).map bit = seed n a from encoded]
      apply (ParallelPivot.row_exact (size r hr) seen rfl a (a j)).mp
      rw [patch_same a j]
      exact model r hr
    refine ⟨w,validWidth,fun e used => ?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,hr,s,hs⟩ := axes_owned (subset hj)
    exact ⟨a j,axis r hr (source_block hj).1,axis s hs (source_block hj).2⟩

theorem scan_exact {n : Nat} {rows : System} {q : ResidueReadouts.Input}
    (size : Width n rows) (hit : scan n rows = some q) :
    ResidueReadouts.Satisfiable q ↔ Accepts n rows := by
  obtain ⟨cover,safe,rfl⟩ := scan_spec hit
  exact selected_exact size (fun _ h => h) cover safe

theorem solve_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : solve n rows = some b) : b = true ↔ Accepts n rows := by
  obtain ⟨q,found,yes⟩ := Option.bind_eq_some_iff.mp hit
  exact (ResidueReadouts.solve_exact yes).trans (scan_exact size found)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout
