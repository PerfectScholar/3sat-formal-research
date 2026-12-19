import ResidualGuardedLayerBankBranchPortVetoPathBounds

/-! Even after one complete path has produced a binary consequence, an
interior row still rules out an exact binary replacement of the group. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths

open Cslib.Logic.PL
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 1750000

private theorem other_wire (s : Bool) (gap : Nat) (bit : Bool) {i : Nat} (positive : 0 < i) :
    witness (!s) gap bit (wire s i) = bit := by
  have nz : wire s i ≠ 0 := by simp only [wire]; omega
  have noAnchor : wire s i ≠ 1 := by simp only [wire]; omega
  have parity : wire s i % 2 ≠ rail (!s) := by cases s <;> simp [wire,rail]
  simp [witness,nz,noAnchor,parity]

private theorem member_of_sole {a : Assignment} {r c : Clause Nat} {l : Literal Nat} (sub : c ⊆ r)
    (sole : ∀ t ∈ r,a t.1 = t.2 → t = l) (model : c.eval a = true) : l ∈ c := by
  obtain ⟨t,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
  exact (sole t (sub used) yes) ▸ used

theorem one_path_still_nonbinary {n : Nat} {js : List Index} (size : 3 ≤ n) (valid : Valid n js)
    (s : Bool) (whole : HasPath n js s) {i : Nat} (inside : i < n) (gap : ((!s),i) ∉ js)
    (g : CNF Nat) (visible : Names) (short : Binary g) :
    ¬ ∀ a,Projects g visible a ↔ Model n js a := by
  intro repr
  have closed : BoundaryStates.MajorityClosed (Model n js) := by
    intro a b c ha hb hc
    exact (repr _).mp (BinaryCoreSummary.projected_majority g visible short _ _ _
      ((repr _).mpr ha) ((repr _).mpr hb) ((repr _).mpr hc))
  let x : Literal Nat := (0,true)
  let u : Literal Nat := (wire s 1,false)
  let v : Literal Nat := (wire s 2,true)
  have middle : row n (s,1) = [x,u,v] := by
    have one : 1 ≠ n := by omega
    have two : 2 ≠ n := by omega
    simp [row,node,one,two,x,u,v,opposite]
  have selected : [x,u,v] ∈ select n js := middle ▸ List.mem_map_of_mem (whole 1 (by omega))
  have yes (a : Assignment) (model : Model n js a) : Clause.eval a [x,u,v] = true :=
    (CNF.eval_eq_true_iff ..).mp model _ selected
  obtain ⟨c,candidate,consequence⟩ := short_consequence closed
    (show [x,u,v].length ≤ 3 from Nat.le_refl 3) yes
  obtain ⟨bounded,contained⟩ := (short_exact ..).mp candidate
  let a : Assignment := fun z => (z == 0) || (z == wire s 1)
  let b := witness (!s) i false
  let d := witness (!s) i true
  have wire2 : wire s 2 ≠ 0 := by simp only [wire]; omega
  have distinct : wire s 2 ≠ wire s 1 := by simp only [wire]; omega
  have a0 : Model n js a := gate_true n js (by simp [a])
  have b0 : Model n js b := model_at_gap valid inside gap false
  have d0 : Model n js d := model_at_gap valid inside gap true
  have xIn : x ∈ c := member_of_sole contained (fun t used h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · rfl
    · simp [u,a] at h
    · simp [v,a,wire2,distinct] at h) (consequence a a0)
  have uIn : u ∈ c := member_of_sole contained (fun t used h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · simp [x,b,witness] at h
    · rfl
    · simp [v,b,other_wire s i false (i := 2) (by decide)] at h) (consequence b b0)
  have vIn : v ∈ c := member_of_sole contained (fun t used h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · simp [x,d,witness] at h
    · simp [u,d,other_wire s i true (i := 1) (by decide)] at h
    · rfl) (consequence d d0)
  have uniqueMap : ([x,u,v].map Prod.fst).Nodup := by
    rw [← middle]
    exact row_distinct size (show 1 < n by omega)
  have unique : [x,u,v].Nodup := List.Nodup.of_map Prod.fst uniqueMap
  have three := unique.length_le_of_subset (show [x,u,v] ⊆ c from by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact xIn
    · exact uIn
    · exact vIn)
  simp only [List.length_cons,List.length_nil] at three
  omega

theorem proper_groups_nonbinary {n : Nat} {js : List Index} (size : 3 ≤ n) (valid : Valid n js)
    (nonempty : js ≠ []) (smaller : js.length < 2*n) (g : CNF Nat) (visible : Names) (short : Binary g) :
    ¬ ∀ a,Projects g visible a ↔ Model n js a := by
  by_cases left : HasPath n js false
  · have missing : ¬HasPath n js true := fun right => Nat.not_le_of_gt smaller (both_count left right)
    obtain ⟨i,inside,gap⟩ := has_gap missing
    exact one_path_still_nonbinary size valid false left inside gap g visible short
  · by_cases right : HasPath n js true
    · obtain ⟨i,inside,gap⟩ := has_gap left
      exact one_path_still_nonbinary size valid true right inside gap g visible short
    · obtain ⟨j,used⟩ := List.exists_mem_of_ne_nil js nonempty
      have holes (b : Bool) : ∃ i < n,(b,i) ∉ js := by
        cases b
        · exact has_gap left
        · exact has_gap right
      exact no_binary_group valid holes (List.mem_map_of_mem used) (Nat.le_of_eq (row_length n j))
        (row_distinct size (valid j used)) g visible short

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths
