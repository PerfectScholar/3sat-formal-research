import ResidualAffinePhaseMaskSeparator

/-! Every parity word over a minimum bridge is realized by the affine board. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)

abbrev Word (rows : Equations) := Fin rows.length → Bool

def readWord (cut : Names) (rows : Equations) (a : Assignment) : Word rows :=
  fun i => ((leftVars cut rows[i.val]).map a).sum

private theorem other_row_mem {rows : Equations} {i j : Fin rows.length} (different : j ≠ i) :
    rows[j.val] ∈ rows.eraseIdx i.val := by
  have hi := i.isLt
  have hj := j.isLt
  have shorter := List.length_eraseIdx_of_lt (l := rows) hi
  have sep : j.val ≠ i.val := fun same => different (Fin.ext same)
  by_cases earlier : j.val < i.val
  · have within : j.val < (rows.eraseIdx i.val).length := by omega
    rw [← List.getElem_eraseIdx_of_lt within earlier]
    exact List.getElem_mem within
  · have within : j.val - 1 < (rows.eraseIdx i.val).length := by omega
    have atLeast : i.val ≤ j.val - 1 := by omega
    have next : j.val - 1 + 1 = j.val := by omega
    have same := List.getElem_eraseIdx_of_ge within atLeast
    simp only [next] at same
    rw [← same]
    exact List.getElem_mem within

theorem essential_bridge_row {F : Equations} (cut : Names) (live : XORSAT.Satisfiable F)
    (i : Fin (bridge F cut).length) :
    ∃ a : Assignment, (background F cut).Holds a ∧
      AffineSystem.Holds ((bridge F cut).eraseIdx i.val) a ∧ ¬ (bridge F cut)[i.val].Holds a := by
  classical
  let rows := bridge F cut
  let rest : Equations := rows.eraseIdx i.val
  by_contra absent
  have recovered : AffineRelativeBasis.Presents (background F cut) F rest := by
    intro a bg
    rw [← bridge_exact F cut a bg]
    constructor
    · intro keep e he
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
      let k : Fin rows.length := ⟨j,hj⟩
      change rows[k.val].Holds a
      by_cases same : k = i
      · have get (p : Fin rows.length) (atRow : p = i) : rows[p.val].Holds a := by
          subst p
          by_contra missing
          exact absent ⟨a,bg,keep,missing⟩
        exact get k same
      · exact keep _ (other_row_mem same)
    · exact fun full e he => full e (List.eraseIdx_subset he)
  have count := bridge_minimal cut live recovered
  have within : i.val < rows.length := i.isLt
  change rows.length ≤ (rows.eraseIdx i.val).length at count
  rw [List.length_eraseIdx_of_lt within] at count
  omega

private theorem bridge_row_in {F : Equations} {cut : Names} {e : Eqn}
    (he : e ∈ bridge F cut) : e ∈ F := by
  simpa only [List.mem_reverse] using (AffineRelativeBasis.select_sublist (background F cut) F).subset he

private theorem projected_models {F : Equations} {cut : Names} {h : Assignment}
    (bg : (background F cut).Holds h) :
    ∃ a b : Assignment, F.Holds a ∧ F.Holds b ∧ ∀ v ∈ XORSAT.labels F, merge cut b a v = h v := by
  obtain ⟨hl,hr⟩ := (AffineRelativeBasis.holds_append ..).mp bg
  obtain ⟨a,left,ha⟩ := (AffineRows.project_exact ..).mp hl
  obtain ⟨b,right,hb⟩ := (AffineRows.project_exact ..).mp hr
  refine ⟨a,b,ha,hb,fun v named => ?_⟩
  by_cases inside : v ∈ cut
  · have visible : v ∉ outsideNames F cut := by simp [outsideNames,inside]
    simp only [merge,inside,ite_true]
    exact left v visible
  · simp only [merge,inside,ite_false]
    exact right v inside

private theorem parity_merge_eq (cut : Names) (vs : Names) (a b : Assignment) :
    (vs.map (merge cut b a)).sum =
      ((vs.filter cut.contains).map a).sum + ((vs.filter fun v => !cut.contains v).map b).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases inside : v ∈ cut
    · simp [inside,merge,ih,add_assoc]
    · simp [inside,merge,ih]
      ac_rfl

private theorem same_merge (cut : Names) (a : Assignment) : merge cut a a = a := by
  funext v
  simp [merge]

private theorem add_cancel_right (x y z : Bool) : (x + z) + (y + z) = x + y := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem xor_ne (x y : Bool) (different : x ≠ y) : x + y = true := by
  cases x <;> cases y
  · exact (different rfl).elim
  · rfl
  · rfl
  · exact (different rfl).elim

private theorem xor_flip (x y : Bool) (different : x ≠ y) : x + true = y := by
  cases x <;> cases y
  · exact (different rfl).elim
  · rfl
  · rfl
  · exact (different rfl).elim

private theorem readWord_xor (cut : Names) (rows : Equations) (a b : Assignment) (i : Fin rows.length) :
    readWord cut rows (FlipNormalization.xor a b) i = readWord cut rows a i + readWord cut rows b i := by
  change (((leftVars cut rows[i.val]).map fun v => a v + b v).sum : Bool) = _
  exact List.sum_map_add

theorem bridge_unit_move {F : Equations} (cut : Names) (live : XORSAT.Satisfiable F)
    (i : Fin (bridge F cut).length) :
    ∃ d : Assignment, (∀ e ∈ F, ((e.vars.map d).sum : Bool) = false) ∧
      ∀ j, readWord cut (bridge F cut) d j = if j = i then true else false := by
  let rows := bridge F cut
  obtain ⟨h,bg,keep,missing⟩ := essential_bridge_row cut live i
  obtain ⟨a,b,ha,hb,agrees⟩ := projected_models bg
  refine ⟨FlipNormalization.xor a b,?_,fun j => ?_⟩
  · intro e he
    change ((e.vars.map fun v => a v + b v).sum : Bool) = false
    rw [List.sum_map_add,ha e he,hb e he]
    cases e.rhs <;> rfl
  · let e := rows[j.val]
    have inBoard : e ∈ F := bridge_row_in (List.getElem_mem j.isLt)
    have mapEq : e.vars.map h = e.vars.map (merge cut b a) :=
      List.map_congr_left fun v hv => (agrees v (XORSAT.mem_labels.mpr ⟨e,inBoard,hv⟩)).symm
    have hbEq : (e.vars.map (merge cut b b)).sum = e.rhs := by
      rw [same_merge]
      exact hb e inBoard
    rw [readWord_xor]
    have diff : readWord cut rows a j + readWord cut rows b j = (e.vars.map h).sum + e.rhs := by
      rw [mapEq,← hbEq,parity_merge_eq cut e.vars a b,parity_merge_eq cut e.vars b b,add_cancel_right]
      rfl
    rw [diff]
    by_cases same : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact xor_ne _ _ missing
    · have good : (e.vars.map h).sum = e.rhs := keep _ (other_row_mem same)
      rw [ite_eq_right same,good]
      cases e.rhs <;> rfl

theorem all_bridge_words {F : Equations} (cut : Names) (live : XORSAT.Satisfiable F) :
    ∀ word : Word (bridge F cut), ∃ a : Assignment, F.Holds a ∧ readWord cut (bridge F cut) a = word := by
  intro word
  let rows := bridge F cut
  obtain ⟨base,holds⟩ := live
  have extend (n : Nat) (hn : n ≤ rows.length) :
      ∃ a : Assignment, F.Holds a ∧ ∀ i : Fin rows.length, i.val < n → readWord cut rows a i = word i := by
    induction n with
    | zero => exact ⟨base,holds,fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ n ih =>
      let k : Fin rows.length := ⟨n,hn⟩
      obtain ⟨a,ha,earlier⟩ := ih (Nat.le_trans (Nat.le_succ n) hn)
      by_cases equal : readWord cut rows a k = word k
      · refine ⟨a,ha,fun i hi => ?_⟩
        by_cases old : i.val < n
        · exact earlier i old
        · have same : i = k := Fin.ext (by dsimp [k]; omega)
          simpa only [same] using equal
      · obtain ⟨d,zero,unit⟩ := bridge_unit_move cut ⟨base,holds⟩ k
        refine ⟨FlipNormalization.xor a d,AffineTriangularPivots.xor_board ha zero,fun i hi => ?_⟩
        rw [readWord_xor,unit]
        by_cases same : i = k
        · subst i
          rw [ite_eq_left rfl]
          exact xor_flip _ _ equal
        · have old : i.val < n := by
            have ne : i.val ≠ n := fun eq => same (Fin.ext eq)
            omega
          rw [ite_eq_right same,earlier i old]
          exact add_zero _
  obtain ⟨a,ha,read⟩ := extend rows.length (Nat.le_refl _)
  exact ⟨a,ha,funext fun i => read i i.isLt⟩

theorem list_signature_eq {cut : Names} {rows : Equations} {a b : Assignment} :
    signature cut rows a = signature cut rows b ↔ readWord cut rows a = readWord cut rows b := by
  constructor
  · intro same
    funext i
    have eq := congrArg (fun w : List Bool => w[i.val]?) same
    simpa [signature,readWord,List.getElem?_map,List.getElem?_eq_getElem i.isLt] using eq
  · intro same
    apply List.ext_getElem
    · simp [signature]
    · intro i hi hj
      have inRows : i < rows.length := by simpa [signature] using hi
      have eq := congrFun same ⟨i,inRows⟩
      simpa only [signature,List.getElem_map,readWord] using eq

theorem all_list_signatures {F : Equations} (cut : Names) (live : XORSAT.Satisfiable F)
    (word : List Bool) (width : word.length = (bridge F cut).length) :
    ∃ a : Assignment, F.Holds a ∧ signature cut (bridge F cut) a = word := by
  let target : Word (bridge F cut) := fun i => word[i.val]'(by simpa only [width] using i.isLt)
  obtain ⟨a,ha,reads⟩ := all_bridge_words cut live target
  refine ⟨a,ha,List.ext_getElem (by simpa only [signature,List.length_map] using width.symm) ?_⟩
  intro i hi _
  have within : i < (bridge F cut).length := by simpa only [signature,List.length_map] using hi
  simpa only [signature,List.getElem_map,readWord,target] using congrFun reads ⟨i,within⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator
