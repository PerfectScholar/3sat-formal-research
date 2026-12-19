import ResidualGuardedLayerBankBranchPortVetoPaths

/-! Before either path is complete, all restrictions to two names still
extend. Completing one path forces a binary clause, both paths a unit. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths

open Cslib.Logic.PL
open GuardedCoreProjection (Projects)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1550000

theorem hasPath_count {n : Nat} {js : List Index} {s : Bool} (has : HasPath n js s) : n ≤ js.length := by
  have incl : path n s ⊆ js := by
    rintro ⟨b,i⟩ used
    obtain ⟨eq,inside⟩ := mem_path.mp used
    change b = s at eq
    subst b
    exact has i inside
  simpa [path_length] using (path_nodup n s).length_le_of_subset incl

theorem full_nodup (n : Nat) : (full n).Nodup := by
  apply (path_nodup n false).append (path_nodup n true)
  intro j left right
  exact Bool.false_ne_true ((mem_path.mp left).1.symm.trans (mem_path.mp right).1)

theorem both_count {n : Nat} {js : List Index} (lo : HasPath n js false) (hi : HasPath n js true) :
    2*n ≤ js.length := by
  have sub : full n ⊆ js := by
    rintro ⟨b,i⟩ used
    rcases List.mem_append.mp used with atL | atR
    · obtain ⟨eq,within⟩ := mem_path.mp atL
      change b = false at eq
      subst b
      exact lo i within
    · obtain ⟨eq,within⟩ := mem_path.mp atR
      change b = true at eq
      subst b
      exact hi i within
  simpa [full_length] using (full_nodup n).length_le_of_subset sub

theorem has_gap {n : Nat} {js : List Index} {s : Bool} (no : ¬HasPath n js s) :
    ∃ i < n,(s,i) ∉ js := by
  classical
  unfold HasPath at no
  push Not at no
  exact no

theorem gate_needs_all {n : Nat} {js : List Index} (positive : 0 < n) (valid : Valid n js)
    (short : js.length < 2*n) : ∃ a,Model n js a ∧ a 0 = false := by
  classical
  by_contra! no
  have holds (a : Assignment) (m : Model n js a) : a 0 = true := Bool.eq_true_of_not_eq_false (no a m)
  obtain ⟨lo,hi⟩ := (gate_threshold positive valid).mp holds
  have enough := both_count lo hi
  omega

theorem excludes_phase_needs_path {n : Nat} {js : List Index} (positive : 0 < n) (valid : Valid n js)
    (s : Bool) (h : ∀ a,Model n js a → (Clause.eval a [(0,true),(1,!s)]) = true) : n ≤ js.length := by
  apply hasPath_count (s := s)
  apply (side_threshold positive valid s).mp
  intro a m
  have row := h a m
  cases u : a 0 <;> cases v : a 1 <;> cases s <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v] at row ⊢

theorem one_path_gives_binary (n : Nat) (positive : 0 < n) (s : Bool) :
    (∀ a,Model n (path n s) a → (Clause.eval a [(0,true),(1,!s)]) = true) ∧
      (∃ a,Model n (path n s) a ∧ a 0 = false) := by
  have valid : Valid n (path n s) := fun _ used => (mem_path.mp used).2
  have complete : HasPath n (path n s) s := fun i h => mem_path.mpr ⟨rfl,h⟩
  constructor
  · intro a m
    have h := (side_threshold positive valid s).mpr complete a m
    cases u : a 0 <;> cases v : a 1 <;> cases s <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v] at h ⊢
  · apply gate_needs_all positive valid
    rw [path_length]
    omega

private theorem choose_one {n : Nat} {js : List Index} (valid : Valid n js)
    (openPath : ∀ s,∃ i < n,(s,i) ∉ js) (v : Nat) (target : Bool) (away : v ≠ 0) :
    ∃ a,Model n js a ∧ a 0 = false ∧ a v = target := by
  by_cases anchor : v = 1
  · subst v
    obtain ⟨i,inside,gap⟩ := openPath target
    exact ⟨witness target i false,model_at_gap valid inside gap false,by simp [witness],by simp [witness]⟩
  · by_cases even : v % 2 = 0
    · obtain ⟨i,inside,gap⟩ := openPath true
      refine ⟨witness true i target,model_at_gap valid inside gap target,by simp [witness],?_⟩
      simp [witness,rail,away,anchor,even]
    · obtain ⟨i,inside,gap⟩ := openPath false
      refine ⟨witness false i target,model_at_gap valid inside gap target,by simp [witness],?_⟩
      simp [witness,rail,away,anchor,even]

theorem any_two_values {n : Nat} {js : List Index} (valid : Valid n js)
    (openPath : ∀ s,∃ i < n,(s,i) ∉ js) (a : Assignment) (u v : Nat) :
    ∃ b,Model n js b ∧ b u = a u ∧ b v = a v := by
  by_cases gate : a 0 = true
  · exact ⟨a,gate_true n js gate,rfl,rfl⟩
  · have off : a 0 = false := Bool.eq_false_iff.mpr gate
    by_cases atU : u = 0
    · subst u
      by_cases atV : v = 0
      · subst v
        obtain ⟨i,inside,gap⟩ := openPath false
        exact ⟨witness false i false,model_at_gap valid inside gap false,by simp [witness,off],by simp [witness,off]⟩
      · obtain ⟨b,m,g,h⟩ := choose_one valid openPath v (a v) atV
        exact ⟨b,m,g.trans off.symm,h⟩
    · by_cases atV : v = 0
      · subst v
        obtain ⟨b,m,g,h⟩ := choose_one valid openPath u (a u) atU
        exact ⟨b,m,h,g.trans off.symm⟩
      · let b := patched a (0,true)
        exact ⟨b,gate_true n js (by simp [b,patched]),Function.update_of_ne atU ..,Function.update_of_ne atV ..⟩

theorem silent_binary {n : Nat} {js : List Index} (valid : Valid n js)
    (openPath : ∀ s,∃ i < n,(s,i) ∉ js) {r : Clause Nat} (width : r.length ≤ 2)
    (entailed : ∀ a,Model n js a → r.eval a = true) : ∀ a,r.eval a = true := by
  intro a
  rcases r with _ | ⟨l,_ | ⟨t,_ | ⟨k,ls⟩⟩⟩
  · exact entailed (patched a (0,true)) (gate_true n js (by simp [patched]))
  · obtain ⟨b,m,eq,_⟩ := any_two_values valid openPath a l.1 l.1
    simpa only [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,eq] using entailed b m
  · obtain ⟨b,m,eqL,eqR⟩ := any_two_values valid openPath a l.1 t.1
    simpa only [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,eqL,eqR] using entailed b m
  · simp at width

theorem below_path_silent {n : Nat} {js : List Index} (valid : Valid n js) (short : js.length < n)
    {r : Clause Nat} (width : r.length ≤ 2) (entailed : ∀ a,Model n js a → r.eval a = true) :
    ∀ a,r.eval a = true :=
  silent_binary valid (fun s => has_gap (fun all => Nat.not_le_of_gt short (hasPath_count (s := s) all))) width entailed

theorem no_binary_group {n : Nat} {js : List Index} (valid : Valid n js)
    (openPath : ∀ s,∃ i < n,(s,i) ∉ js)
    {r : Clause Nat} (used : r ∈ select n js) (width : r.length ≤ 3) (distinct : (r.map Prod.fst).Nodup)
    (g : CNF Nat) (visible : Names) (short : Binary g) :
    ¬ ∀ a,Projects g visible a ↔ Model n js a := by
  intro repr
  have closed : BoundaryStates.MajorityClosed (Model n js) := by
    intro a b c ha hb hc
    exact (repr _).mp (BinaryCoreSummary.projected_majority g visible short _ _ _
      ((repr _).mpr ha) ((repr _).mpr hb) ((repr _).mpr hc))
  have original (a : Assignment) (m : Model n js a) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp m r used
  obtain ⟨c,small,consequence⟩ := short_consequence closed width original
  obtain ⟨bounded,sub⟩ := (short_exact ..).mp small
  have all := silent_binary valid openPath bounded consequence (falsifier r)
  have bad : c.eval (falsifier r) = false := (Clause.eval_eq_false_iff ..).mpr (fun l used =>
    (Clause.eval_eq_false_iff ..).mp (falsifier_rejects distinct) l (sub used))
  exact Bool.false_ne_true (bad.symm.trans all)

theorem no_binary_below {n : Nat} {js : List Index} (size : 3 ≤ n) (valid : Valid n js)
    (nonempty : js ≠ []) (small : js.length < n) (g : CNF Nat) (visible : Names) (short : Binary g) :
    ¬ ∀ a,Projects g visible a ↔ Model n js a := by
  obtain ⟨j,used⟩ := List.exists_mem_of_ne_nil js nonempty
  have holes (s : Bool) := has_gap (fun all => Nat.not_le_of_gt small (hasPath_count (s := s) all))
  exact no_binary_group valid holes (List.mem_map_of_mem used) (Nat.le_of_eq (row_length n j))
    (row_distinct size (valid j used)) g visible short

theorem only_pairs_stall {n : Nat} {js : List Index} (size : 3 ≤ n) (valid : Valid n js) :
    batch (([],select n js) : State) = ([],select n js) := by
  have none : reports (build [],select n js) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro spec used
    obtain ⟨⟨r,s⟩,seenR,seenS,rfl,ready⟩ := mem_reports.mp used
    obtain ⟨i,inFirst,rfl⟩ := List.mem_map.mp seenR
    obtain ⟨j,inSecond,rfl⟩ := List.mem_map.mp seenS
    have localValid : Valid n [i,j] := by
      intro v present
      rcases List.mem_pair.mp present with rfl | rfl
      · exact valid v inFirst
      · exact valid v inSecond
    have width : Binary ([] : CNF Nat) := by simp [Binary]
    obtain ⟨g,vis,narrow,rep⟩ := (inspect_iff_projected width (row n i,row n j)
      ⟨Nat.le_of_eq (row_length n i),Nat.le_of_eq (row_length n j)⟩).mp ready
    have shorter : [i,j].length < n := by simp; omega
    apply no_binary_below size localValid (by simp) shorter g vis narrow
    intro a
    simpa [accepts,Model,select,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using rep a
  simp [batch,replace,none,covered]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths
