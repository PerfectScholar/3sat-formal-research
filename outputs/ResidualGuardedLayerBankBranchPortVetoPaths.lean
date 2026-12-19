import ResidualGuardedLayerBankBranchPortVetoFixed

/-! Two opposing implication paths share a gate and otherwise use disjoint
private names. Missing one edge admits a direct witness at its break. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1550000

abbrev Index := Bool × Nat

def rail (s : Bool) : Nat := if s then 1 else 0
def wire (s : Bool) (i : Nat) : Nat := 2*i + rail s
def node (n : Nat) (s : Bool) (i : Nat) : Literal Nat :=
  if i = 0 then (1,s) else if i = n then (1,!s) else (wire s i,true)

def row (n : Nat) (j : Index) : Clause Nat := [(0,true),opposite (node n j.1 j.2),node n j.1 (j.2+1)]
def select (n : Nat) (js : List Index) : CNF Nat := js.map (row n)
def path (n : Nat) (s : Bool) : List Index := (List.range n).map (fun i => (s,i))
def full (n : Nat) : List Index := path n false ++ path n true

def Valid (n : Nat) (js : List Index) : Prop := ∀ j ∈ js,j.2 < n
def HasPath (n : Nat) (js : List Index) (s : Bool) : Prop := ∀ i < n,(s,i) ∈ js
def Model (n : Nat) (js : List Index) (a : Assignment) : Prop := (select n js).eval a = true

def witness (s : Bool) (gap : Nat) (fill : Bool) (v : Nat) : Bool :=
  if v = 0 then false else if v = 1 then s else if v % 2 = rail s then decide (v/2 ≤ gap) else fill

theorem path_length (n : Nat) (s : Bool) : (path n s).length = n := by simp [path]

theorem mem_path {n : Nat} {s : Bool} {j : Index} : j ∈ path n s ↔ j.1 = s ∧ j.2 < n := by
  rcases j with ⟨b,i⟩
  simp [path,Prod.mk.injEq,eq_comm,and_comm]

theorem path_nodup (n : Nat) (s : Bool) : (path n s).Nodup := by
  exact List.nodup_range.map (fun _ _ h => (congrArg Prod.snd h))

theorem full_length (n : Nat) : (full n).length = 2*n := by
  simp [full,path_length,Nat.two_mul]

theorem full_valid (n : Nat) : Valid n (full n) := by
  intro j used
  exact (List.mem_append.mp used).elim (fun h => (mem_path.mp h).2) (fun h => (mem_path.mp h).2)

theorem full_has (n : Nat) (s : Bool) : HasPath n (full n) s := by
  intro i less
  cases s
  · exact List.mem_append_left _ (mem_path.mpr ⟨rfl,less⟩)
  · exact List.mem_append_right _ (mem_path.mpr ⟨rfl,less⟩)

theorem row_length (n : Nat) (j : Index) : (row n j).length = 3 := rfl

private theorem wire_div (s : Bool) (i : Nat) : wire s i / 2 = i := by
  cases s <;> simp [wire,rail]
  omega

private theorem wire_mod (s : Bool) (i : Nat) : wire s i % 2 = rail s := by
  cases s <;> simp [wire,rail]

private theorem wire_pos {s : Bool} {i : Nat} (pos : i ≠ 0) : 2 ≤ wire s i := by
  simp only [wire]
  omega

private theorem rails_apart (s : Bool) : rail (!s) ≠ rail s := by cases s <;> decide

private theorem negated_eval (a : Assignment) (l : Literal Nat) : (opposite l).eval a = !(l.eval a) := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h]

theorem row_eval (n : Nat) (j : Index) (a : Assignment) : (row n j).eval a = true ↔
    a 0 = true ∨ ((node n j.1 j.2).eval a = true → (node n j.1 (j.2+1)).eval a = true) := by
  have gate : (Literal.eval a (0,true)) = a 0 := by simp [Literal.eval]
  simp only [row,Clause.eval_cons,Clause.eval_nil,Bool.or_false,negated_eval,Bool.or_eq_true,
    gate,Bool.not_eq_true']
  cases (node n j.1 j.2).eval a <;> cases (node n j.1 (j.2+1)).eval a <;> simp

theorem gate_true (n : Nat) (js : List Index) {a : Assignment} (gate : a 0 = true) : Model n js a := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  exact (row_eval ..).mpr (.inl gate)

private theorem active_read {n gap i : Nat} (s fill : Bool) (breakIn : gap < n) (bounded : i ≤ n) :
    (node n s i).eval (witness s gap fill) = decide (i ≤ gap) := by
  by_cases start : i = 0
  · simp [node,start,witness,Literal.eval]
  · by_cases final : i = n
    · subst i
      have off : ¬n ≤ gap := by omega
      cases s <;> simp [node,start,witness,Literal.eval,off]
    · have p := wire_pos (s := s) start
      have away0 : wire s i ≠ 0 := by omega
      have away1 : wire s i ≠ 1 := by omega
      simp [node,start,final,witness,Literal.eval,away0,away1,wire_div,wire_mod]

private theorem inactive_read {n gap i : Nat} (s fill : Bool) :
    (node n (!s) i).eval (witness s gap fill) = (if i = 0 then false else if i = n then true else fill) := by
  by_cases start : i = 0
  · cases s <;> simp [node,start,witness,Literal.eval]
  · by_cases final : i = n
    · subst i
      cases s <;> simp [node,start,witness,Literal.eval]
    · have p := wire_pos (s := !s) start
      have away0 : wire (!s) i ≠ 0 := by omega
      have away1 : wire (!s) i ≠ 1 := by omega
      simp [node,start,final,witness,Literal.eval,away0,away1,wire_mod,rails_apart]

theorem model_at_gap {n gap : Nat} {js : List Index} (valid : Valid n js) {s : Bool} (inside : gap < n)
    (missing : (s,gap) ∉ js) (fill : Bool) : Model n js (witness s gap fill) := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨⟨b,i⟩,present,rfl⟩ := List.mem_map.mp used
  have hi : i < n := valid _ present
  apply (row_eval ..).mpr
  apply Or.inr
  change (node n b i).eval (witness s gap fill) = true →
    (node n b (i+1)).eval (witness s gap fill) = true
  by_cases same : b = s
  · subst b
    rw [active_read s fill inside (Nat.le_of_lt hi),active_read s fill inside hi]
    intro truth
    have atMost : i ≤ gap := of_decide_eq_true truth
    apply decide_eq_true
    by_contra! beyond
    have same : i = gap := by omega
    exact missing (same ▸ present)
  · have flip : b = !s := by cases b <;> cases s <;> simp_all
    rw [flip,inactive_read s fill,inactive_read s fill]
    have nonfinal : i ≠ n := by omega
    have nonzero : n ≠ 0 := by omega
    by_cases start : i = 0 <;> by_cases final : i+1 = n <;> simp [start,final,nonfinal,nonzero]

private theorem active_path_impossible {n : Nat} {js : List Index} {s : Bool} (positive : 0 < n)
    (all : HasPath n js s) {a : Assignment} (m : Model n js a) (gate : a 0 = false) (side : a 1 = s) : False := by
  have along : ∀ i ≤ n,(node n s i).eval a = true := by
    intro i le
    induction i with
    | zero => simp [node,Literal.eval,side]
    | succ i ih =>
      have hit : row n (s,i) ∈ select n js := List.mem_map_of_mem (all i le)
      have step := ((row_eval ..).mp ((CNF.eval_eq_true_iff ..).mp m _ hit)).resolve_left (by simp [gate])
      exact step (ih (Nat.le_of_succ_le le))
  have bad := along n le_rfl
  have nz := Nat.ne_of_gt positive
  cases s <;> simp [node,nz,Literal.eval,side] at bad

theorem side_threshold {n : Nat} {js : List Index} (positive : 0 < n) (valid : Valid n js) (s : Bool) :
    (∀ a,Model n js a → a 0 = true ∨ a 1 ≠ s) ↔ HasPath n js s := by
  constructor
  · intro consequence i inside
    by_contra gap
    have bad := consequence _ (model_at_gap valid inside gap false)
    simp [witness] at bad
  · intro all a m
    by_cases gate : a 0 = true
    · exact .inl gate
    · exact .inr (fun h => active_path_impossible positive all m (Bool.eq_false_iff.mpr gate) h)

theorem gate_threshold {n : Nat} {js : List Index} (positive : 0 < n) (valid : Valid n js) :
    (∀ a,Model n js a → a 0 = true) ↔ HasPath n js false ∧ HasPath n js true := by
  constructor
  · intro holds
    exact ⟨(side_threshold positive valid false).mp (fun a ha => .inl (holds a ha)),
      (side_threshold positive valid true).mp (fun a ha => .inl (holds a ha))⟩
  · rintro ⟨lo,hi⟩ a m
    cases h : a 1
    · exact ((side_threshold positive valid false).mpr lo a m).resolve_right (fun contra => contra h)
    · exact ((side_threshold positive valid true).mpr hi a m).resolve_right (fun contra => contra h)

theorem full_exact {n : Nat} (positive : 0 < n) (a : Assignment) :
    Model n (full n) a ↔ a 0 = true :=
  ⟨(gate_threshold positive (full_valid n)).mpr ⟨full_has n false,full_has n true⟩ a,gate_true n (full n)⟩

private theorem node_nonzero (n i : Nat) (s : Bool) : (node n s i).1 ≠ 0 := by
  by_cases start : i = 0
  · simp [node,start]
  · by_cases last : i = n
    · subst i
      simp [node,start]
    · have pos := wire_pos (s := s) start
      simp [node,start,last,show wire s i ≠ 0 from by omega]

private theorem adjacent_distinct {n i : Nat} (size : 3 ≤ n) (inside : i < n) (s : Bool) :
    (node n s i).1 ≠ (node n s (i+1)).1 := by
  have nonlast : i ≠ n := by omega
  by_cases start : i = 0
  · subst i
    have off : 1 ≠ n := by omega
    have pos := wire_pos (s := s) (i := 1) (by decide)
    simp [node,off,show 1 ≠ wire s 1 from by omega]
  · by_cases last : i+1 = n
    · have pos := wire_pos (s := s) start
      have nonzero : n ≠ 0 := by omega
      simp [node,start,nonlast,last,nonzero,show wire s i ≠ 1 from by omega]
    · simp [node,start,nonlast,last,wire]

theorem row_distinct {n : Nat} {j : Index} (size : 3 ≤ n) (inside : j.2 < n) :
    ((row n j).map Prod.fst).Nodup := by
  have a := (node_nonzero n j.2 j.1).symm
  have b := (node_nonzero n (j.2+1) j.1).symm
  have apart := adjacent_distinct size inside j.1
  simp [row,opposite,a,b,apart]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths
