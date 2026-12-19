import ModThreePairMasksContractNative

/-! Send short Boolean clauses through the free coordinates of an affine
system without adding a new variable or a Gaussian pivot for a clause. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks

open Cslib.Logic.PL
open PairMasks (bit seed)
open Signatures
open CoordinateMasks (coordinates)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
  (basis basis_width basis_value)

set_option maxHeartbeats 7500000
set_option maxRecDepth 22000

abbrev Problem := Input × CNF Nat

def Eligible (n : Nat) (f : CNF Nat) : Prop :=
  ∀ c ∈ f,c.length ≤ 2 ∧ ∀ l ∈ c,l.1 < n

def checkSide (n : Nat) (f : CNF Nat) : Bool :=
  f.all fun c => Decidable.decide (c.length ≤ 2) && c.all (fun l => Decidable.decide (l.1 < n))

theorem checkSide_exact (n : Nat) (f : CNF Nat) :
    checkSide n f = true ↔ Eligible n f := by
  simp [checkSide,Eligible,List.all_eq_true,Bool.and_eq_true]

def Sat (q : Problem) : Prop :=
  ∃ a : Nat → Bool,Holds q.1.rows (seed q.1.width a) ∧ q.2.eval a = true

def zero (n : Nat) : Row := ⟨List.replicate n 0,0⟩

def add (r s : Row) : Row :=
  ⟨(r.coeffs.zip s.coeffs).map (fun p => p.1 + p.2),r.rhs+s.rhs⟩

def notRow (r : Row) : Row :=
  ⟨r.coeffs.map Neg.neg,-1-r.rhs⟩

def minusOne (r : Row) : Row := ⟨r.coeffs,r.rhs+1⟩

def literal (n : Nat) (base : System) (l : Literal Nat) : Row :=
  let r := base.getD l.1 (zero n)
  if l.2 then r else notRow r

def clause (n : Nat) (base : System) : Clause Nat → Row
  | [] => minusOne (zero n)
  | [l] => minusOne (literal n base l)
  | [l,r] => minusOne (add (literal n base l) (literal n base r))
  | _ => minusOne (zero n)

def forms (n : Nat) (ps : Trace) (f : CNF Nat) : System :=
  let base := coordinates n ps
  base ++ f.map (clause n base)

private theorem zero_value (n : Nat) (a : List F) : value (zero n) a = 0 := by
  have h : dot (List.replicate n 0) a = 0 := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => cases a <;> simp [List.replicate_succ,dot,ih]
  simpa [zero,value] using h

private theorem dot_add {xs ys : List F} (same : xs.length = ys.length) (a : List F) :
    dot ((xs.zip ys).map (fun p => p.1 + p.2)) a = dot xs a + dot ys a := by
  induction xs generalizing ys a with
  | nil => cases ys <;> simp_all [dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have size : xs.length = ys.length := by simpa using same
      cases a with
      | nil => simp [dot]
      | cons z zs =>
        simp only [List.zip_cons_cons,List.map_cons,dot,ih size]
        ring

private theorem add_value {r s : Row} (same : r.coeffs.length = s.coeffs.length) (a : List F) :
    value (add r s) a = value r a + value s a := by
  simp only [value,add,dot_add same]
  ring

private theorem not_value (r : Row) (a : List F) : value (notRow r) a = 1-value r a := by
  have h : dot (r.coeffs.map Neg.neg) a = -dot r.coeffs a := by
    suffices ∀ cs : List F,∀ zs : List F,dot (cs.map Neg.neg) zs = -dot cs zs from this _ _
    intro cs zs
    induction cs generalizing zs with
    | nil => simp [dot]
    | cons x xs ih => cases zs <;> simp [dot,ih,add_comm]
  simp only [notRow,value,h]
  ring

private theorem minus_value (r : Row) (a : List F) : value (minusOne r) a = value r a - 1 := by
  simp only [minusOne,value]
  ring

private theorem literal_length {n : Nat} {base : System} (w : Width n base) (l : Literal Nat) :
    (literal n base l).coeffs.length = n := by
  have read : (base.getD l.1 (zero n)).coeffs.length = n := by
    by_cases h : l.1 < base.length
    · rw [List.getD_eq_getElem _ _ h]
      exact w _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp [zero]
  rcases l with ⟨i,s⟩
  cases s with
  | false =>
    change (List.map Neg.neg (base.getD i (zero n)).coeffs).length = n
    rw [List.length_map]
    exact read
  | true => exact read

private theorem clause_length {n : Nat} {base : System} (w : Width n base) (c : Clause Nat) :
    (clause n base c).coeffs.length = n := by
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨t,ts⟩⟩⟩
  all_goals simp [clause,minusOne,zero,add,List.length_zip,literal_length w]

theorem forms_width (n : Nat) (sys : System) (f : CNF Nat) :
    Width n (forms n (trace n sys) f) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact PairMasks.coordinate_width n sys r h
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact clause_length (PairMasks.coordinate_width n sys) c

private def readBit (b : F) (s : Bool) : F := if s then b else 1-b

private theorem literal_value (n : Nat) (base : System) (a : List F) (l : Literal Nat) :
    value (literal n base l) a = readBit (value (base.getD l.1 (zero n)) a) l.2 := by
  rcases l with ⟨i,s⟩
  cases s with
  | false => exact not_value (base.getD i (zero n)) a
  | true => rfl

theorem clause_value {n : Nat} {base : System} (w : Width n base)
    (a : List F) {c : Clause Nat} (small : c.length ≤ 2) :
    value (clause n base c) a =
      (c.map (fun l => readBit (value (base.getD l.1 (zero n)) a) l.2)).sum - 1 := by
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨t,ts⟩⟩⟩
  · simp [clause,minus_value,zero_value]
  · simp [clause,minus_value,literal_value]
  · rw [show clause n base [l,r] = minusOne (add (literal n base l) (literal n base r)) from rfl]
    rw [minus_value,add_value ((literal_length w l).trans (literal_length w r).symm)]
    simp [literal_value]
  · simp at small

theorem signed_clause_value {n : Nat} {base : System} (w : Width n base)
    (a : List F) {c : Clause Nat} (small : c.length ≤ 2) :
    value (clause n base c) a = (c.map fun l => value (literal n base l) a).sum - 1 := by
  rw [clause_value w a small]
  simp only [literal_value]

theorem literal_width {n : Nat} {base : System} (w : Width n base) (l : Literal Nat) :
    (literal n base l).coeffs.length = n := literal_length w l

theorem normalized_not_value (r : Row) (a : List F) : value (notRow r) a = 1 - value r a :=
  not_value r a

theorem literal_boolean (n : Nat) (base : System) (a : List F) (l : Literal Nat)
    (guards : ∀ r ∈ base,value r a ≠ 2) : value (literal n base l) a ≠ 2 := by
  have obtained : value (base.getD l.1 (zero n)) a ≠ 2 := by
    by_cases fit : l.1 < base.length
    · rw [List.getD_eq_getElem _ _ fit]
      exact guards _ (List.getElem_mem fit)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt fit),Option.getD_none,zero_value]
      decide +kernel
  have bitValues : ∀ x : F,∀ b : Bool,x ≠ 2 → readBit x b ≠ 2 := by decide +kernel
  rw [literal_value]
  exact bitValues _ _ obtained

private theorem bit_read : ∀ b s : Bool,readBit (bit b) s = bit (b == s) := by decide +kernel

private theorem zero_or_one : ∀ b : Bool,bit b - 1 ≠ 2 ↔ b = true := by decide +kernel

private theorem two_or_one : ∀ b c : Bool,bit b + bit c - 1 ≠ 2 ↔ (b || c) = true := by
  decide +kernel

private theorem clause_truth (a : Nat → Bool) {c : Clause Nat} (small : c.length ≤ 2) :
    (c.map (fun l => bit (Literal.eval a l))).sum - 1 ≠ 2 ↔ c.eval a = true := by
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨t,ts⟩⟩⟩
  · change (0 : F) - 1 ≠ 2 ↔ false = true
    decide +kernel
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Clause.eval_cons,Clause.eval_nil,Bool.or_false] using zero_or_one (Literal.eval a l)
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Clause.eval_cons,Clause.eval_nil,Bool.or_false] using two_or_one (Literal.eval a l) (Literal.eval a r)
  · simp at small

private theorem coordinate_at (n : Nat) (ps : Trace) {i : Nat} (fit : i < n) :
    (coordinates n ps).getD i (zero n) = signature ps (basis n i) := by
  exact List.getD_map_range _ _ fit

private theorem coordinate_on_model {n : Nat} {sys : System} (w : Width n sys)
    {a : List F} (len : a.length = n) (model : Holds sys a) {i : Nat} (fit : i < n) :
    value ((coordinates n (trace n sys)).getD i (zero n)) a = a.getD i 0 := by
  have bound : i < a.length := len.symm ▸ fit
  rw [coordinate_at n (trace n sys) fit,signature_exact,normal_value w (basis_width ..) len model]
  rw [show basis n i = basis a.length i by rw [len],basis_value a i bound,List.getD_eq_getElem _ _ bound]

private theorem clause_on_model {n : Nat} {sys : System} (w : Width n sys)
    (a : Nat → Bool) (model : Holds sys (seed n a)) {c : Clause Nat}
    (small : c.length ≤ 2) (scope : ∀ l ∈ c,l.1 < n) :
    value (clause n (coordinates n (trace n sys)) c) (seed n a) ≠ 2 ↔ c.eval a = true := by
  rw [clause_value (PairMasks.coordinate_width n sys) _ small]
  have reads :
      (c.map fun l => readBit (value ((coordinates n (trace n sys)).getD l.1 (zero n)) (seed n a)) l.2) =
        c.map (fun l => bit (Literal.eval a l)) := by
    apply List.map_congr_left
    intro l hl
    rw [coordinate_on_model w (by simp [seed]) model (scope l hl),PairMasks.bit_at a (scope l hl)]
    exact bit_read (a l.1) l.2
  rw [reads]
  exact clause_truth a small

private theorem forms_transport {n : Nat} {sys : System} {a b : List F}
    (same : freeValues (trace n sys) a = freeValues (trace n sys) b)
    {f : CNF Nat} (side : Eligible n f) :
    ∀ r ∈ forms n (trace n sys) f,value r a = value r b := by
  intro r hr
  have sig (i : Nat) : value (signature (trace n sys) (basis n i)) a =
      value (signature (trace n sys) (basis n i)) b := by
    rw [signature_exact,normal_mask (trace n sys) (basis n i) a,same,← normal_mask]
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact sig i
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    obtain ⟨small,sized⟩ := side c hc
    rw [clause_value (PairMasks.coordinate_width n sys) a small,
      clause_value (PairMasks.coordinate_width n sys) b small]
    refine congrArg (fun x : F => x - 1) (congrArg List.sum (List.map_congr_left ?_))
    intro l hl
    rw [coordinate_at n (trace n sys) (sized l hl),sig l.1]

private theorem as_bit : ∀ x : F,x ≠ 2 → bit (x == 1) = x := by decide +kernel

private theorem restore_seed {a : List F} {n : Nat} (len : a.length = n)
    (ok : ∀ x ∈ a,x ≠ 2) : ∃ b : Nat → Bool,seed n b = a := by
  let b (i : Nat) := a.getD i 0 == 1
  refine ⟨b,List.ext_getElem (by simp [seed,len]) ?_⟩
  intro i hi hab
  rw [show (seed n b)[i] = bit (b i) by simp [seed,List.getElem_range]]
  simp only [b,List.getD_eq_getElem _ _ hab]
  exact as_bit _ (ok _ (List.getElem_mem hab))

theorem forms_exact {q : Problem} (width : Width q.1.width q.1.rows)
    (feasible : Satisfiable q.1.width q.1.rows) (side : Eligible q.1.width q.2) :
    (∃ a : Nat → Bool,∀ r ∈ forms q.1.width (trace q.1.width q.1.rows) q.2,
      value r (seed q.1.width a) ≠ 2) ↔ Sat q := by
  constructor
  · rintro ⟨b,valid⟩
    obtain ⟨a,len,model,free⟩ := choose_free width feasible (by simp [seed] : (seed q.1.width b).length = q.1.width)
    have holds (r : Row) (hr : r ∈ forms q.1.width (trace q.1.width q.1.rows) q.2) : value r a ≠ 2 := by
      rw [forms_transport free side r hr]
      exact valid r hr
    have bits (x : F) (used : x ∈ a) : x ≠ 2 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
      let j := signature (trace q.1.width q.1.rows) (basis q.1.width i)
      have found : j ∈ forms q.1.width (trace q.1.width q.1.rows) q.2 := by
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr (len ▸ hi),rfl⟩
      have test := holds j found
      dsimp [j] at test
      rwa [signature_exact,normal_value width (basis_width ..) len model,← len,basis_value a i hi] at test
    obtain ⟨assignment,read⟩ := restore_seed len bits
    refine ⟨assignment,read ▸ model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    have allowed := holds _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    obtain ⟨small,scope⟩ := side c hc
    exact (clause_on_model width assignment (read ▸ model) small scope).mp (read ▸ allowed)
  · rintro ⟨a,model,accepted⟩
    refine ⟨a,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have fit := List.mem_range.mp hi
      have read := coordinate_on_model width (by simp [seed]) model fit
      rw [coordinate_at q.1.width (trace q.1.width q.1.rows) fit,PairMasks.bit_at a fit] at read
      rw [read]
      cases a i <;> decide +kernel
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact (clause_on_model width a model (side c hc).1 (side c hc).2).mpr
        ((CNF.eval_eq_true_iff ..).mp accepted c hc)

def solve (q : Problem) : Option Bool :=
  if checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false)
      (fun ps => PairMasks.Contract.verdict q.1.width (forms q.1.width ps q.2))
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) :
    b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    obtain ⟨widthOk,sideOk⟩ := Bool.and_eq_true_iff.mp checked
    have side := (checkSide_exact _ _).mp sideOk
    have width : Width q.1.width q.1.rows := by
      simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using widthOk
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((decide_exact q.1).mp possible).2
      have actual : PairMasks.Contract.verdict q.1.width
          (forms q.1.width (trace q.1.width q.1.rows) q.2) = some b := by
        simpa [possible] using hit
      exact (PairMasks.Contract.verdict_exact (forms_width _ _ _) actual).trans
        (forms_exact width feasible side)
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks
