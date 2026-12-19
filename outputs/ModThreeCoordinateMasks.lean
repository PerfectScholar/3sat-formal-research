import ModThreeSignatures

/-! A row supported on a single free coordinate forbids a single phase there.
Compatible rows can share the same three-element phase table. -/
namespace CanonicalResidual.ModThreeDense.CoordinateMasks

open Signatures

set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

inductive Rule where
  | constant (rhs : F)
  | coordinate (index : Nat) (coeff rhs : F)
  deriving DecidableEq

def active (cs : List F) (start : Nat) : List (F × Nat) :=
  (cs.zipIdx start).filter (fun p => p.1 != 0)

def describe (r : Row) : Option Rule :=
  match active r.coeffs 0 with
  | [] => some (.constant r.rhs)
  | [(c,j)] => some (.coordinate j c r.rhs)
  | _ => none

def Rule.value (r : Rule) (a : List F) : F :=
  match r with
  | .constant c => -c
  | .coordinate j c b => c * a.getD j 0 - b

private theorem dot_cons_left (x : F) (xs a : List F) :
    dot (x::xs) a = x * a.headD 0 + dot xs a.tail := by
  cases a with
  | nil => cases xs <;> simp [dot]
  | cons v vs => rfl

private theorem headD_drop (xs : List F) (n : Nat) :
    (xs.drop n).headD 0 = xs.getD n 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp

private theorem active_dot (cs a : List F) (n : Nat) :
    dot cs (a.drop n) = ((active cs n).map (fun p => p.1 * a.getD p.2 0)).sum := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [dot_cons_left,headD_drop,List.tail_drop,ih]
    by_cases z : c = 0
    · simp [active,List.zipIdx_cons,z]
    · simp [active,List.zipIdx_cons,z]


/-- Evaluate an affine form by reading only its nonzero coordinates. -/
theorem value_active (r : Row) (a : List F) :
    value r a = ((active r.coeffs 0).map (fun p => p.1 * a.getD p.2 0)).sum - r.rhs := by
  have dot_eq := active_dot r.coeffs a 0
  simpa only [value,List.drop_zero] using congrArg (fun x : F => x - r.rhs) dot_eq


theorem describe_value {r : Row} {rule : Rule} (got : describe r = some rule) (a : List F) :
    rule.value a = value r a := by
  have d := active_dot r.coeffs a 0
  rw [List.drop_zero] at d
  unfold describe at got
  generalize eq : active r.coeffs 0 = support at got
  cases support with
  | nil =>
    obtain rfl := (Option.some.inj got).symm
    simp [eq] at d
    simp [Rule.value,value,d]
  | cons p ps =>
    cases ps with
    | nil =>
      obtain ⟨c,j⟩ := p
      obtain rfl := (Option.some.inj got).symm
      simp [eq] at d
      simp [Rule.value,value,d]
    | cons q qs => simp at got

theorem coordinate_in_range {r : Row} {i : Nat} {c b : F}
    (got : describe r = some (.coordinate i c b)) : i < r.coeffs.length := by
  unfold describe at got
  split at got
  · simp at got
  · rename_i a j eq
    obtain ⟨same,idx,_⟩ := by simpa using Option.some.inj got
    subst j
    have mem : (a,i) ∈ active r.coeffs 0 := by rw [eq]; simp
    have zipped := (List.mem_filter.mp mem).1
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp zipped)).1
  · simp at got

def phases : List F := [0,1,2]

theorem mem_phases : ∀ d : F,d ∈ phases := by decide +kernel

def constantOK : Rule → Bool
  | .constant rhs => -rhs != 2
  | .coordinate .. => true

def permits (i : Nat) (x : F) : Rule → Bool
  | .constant _ => true
  | .coordinate j c b => if j = i then c*x-b != 2 else true

def allowed (rules : List Rule) (i : Nat) : List F :=
  phases.filter fun x => rules.all (permits i x)

def independent (n : Nat) (rules : List Rule) : Bool :=
  rules.all constantOK && (List.range n).all (fun i => !(allowed rules i).isEmpty)

theorem independent_exact {n : Nat} {rules : List Rule}
    (bounds : ∀ i c b,Rule.coordinate i c b ∈ rules → i < n) :
    independent n rules = true ↔ ∃ a : List F,a.length = n ∧ ∀ rule ∈ rules,rule.value a ≠ 2 := by
  constructor
  · intro yes
    obtain ⟨constants,table⟩ := Bool.and_eq_true_iff.mp yes
    let a := (List.range n).map (fun i => (allowed rules i).headD 0)
    have len : a.length = n := by simp [a]
    refine ⟨a,len,?_⟩
    intro r used
    cases r with
    | constant rhs => exact bne_iff_ne.mp (List.all_eq_true.mp constants _ used)
    | coordinate i c b =>
      have fits := bounds i c b used
      have nonempty := List.all_eq_true.mp table i (List.mem_range.mpr fits)
      have available : (allowed rules i).headD 0 ∈ allowed rules i := by
        cases row : allowed rules i with
        | nil => simp [row] at nonempty
        | cons p ps => simp
      have check := List.all_eq_true.mp (List.mem_filter.mp available).2 _ used
      have chosen : a.getD i 0 = (allowed rules i).headD 0 := by
        have index : i < a.length := len ▸ fits
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem index]
        simp [a,List.getElem_range]
      change c * a.getD i 0 - b ≠ 2
      rw [chosen]
      exact bne_iff_ne.mp (by simpa [permits] using check)
  · rintro ⟨a,len,works⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
    · intro r used
      cases r with
      | constant rhs => exact bne_iff_ne.mpr (works _ used)
      | coordinate i c b => rfl
    · intro i hi
      have avail : a.getD i 0 ∈ allowed rules i := by
        refine List.mem_filter.mpr ⟨mem_phases _,List.all_eq_true.mpr ?_⟩
        intro r used
        cases r with
        | constant rhs => rfl
        | coordinate j c b =>
          by_cases j_eq : j = i
          · subst j
            simpa [permits,Rule.value] using works _ used
          · simp [permits,j_eq]
      cases seen : allowed rules i with
      | nil => simp [seen] at avail
      | cons d ds => rfl

def run (n : Nat) (rows : System) : Option Bool :=
  if rows.all (fun r => (describe r).isSome) then some (independent n (rows.filterMap describe)) else none

theorem run_exact {n : Nat} {rows : System} (width : Width n rows) {b : Bool} (got : run n rows = some b) :
    b = true ↔ ∃ a : List F,a.length = n ∧ ∀ r ∈ rows,value r a ≠ 2 := by
  unfold run at got
  split at got
  · rename_i complete
    obtain rfl := (Option.some.inj got).symm
    rw [independent_exact (fun i c b h => ?_)]
    · apply exists_congr
      intro a
      apply and_congr_right
      intro _
      constructor
      · intro yes r hr
        have recognised := List.all_eq_true.mp complete r hr
        obtain ⟨rule,found⟩ := Option.isSome_iff_exists.mp recognised
        rw [← describe_value found a]
        exact yes rule (List.mem_filterMap.mpr ⟨r,hr,found⟩)
      · intro yes rule used
        obtain ⟨r,hr,found⟩ := List.mem_filterMap.mp used
        rw [describe_value found a]
        exact yes r hr
    · obtain ⟨r,hr,found⟩ := List.mem_filterMap.mp h
      exact (width r hr) ▸ coordinate_in_range found
  · simp at got

end CanonicalResidual.ModThreeDense.CoordinateMasks

