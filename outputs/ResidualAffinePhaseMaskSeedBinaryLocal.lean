import ResidualAffinePhaseMaskSeparatorSolver

/-! A surviving affine denial compiles to 2-CNF on the unchanged seed
coordinates exactly when it uses at most two of them. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)
open SameScopeTrim (value)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

def check (rows : Equations) (a : Assignment) : Bool :=
  rows.all fun e => (e.vars.map a).sum == e.rhs

theorem check_exact (rows : Equations) (a : Assignment) : check rows a = true ↔ rows.Holds a := by
  simp [check,AffineSystem.Holds,AffineEquation.Holds,List.all_eq_true]

def forbid (ns : Names) (word : List Bool) : Clause Nat := ns.map fun v => (v,!(value ns word v))

theorem forbid_false (ns : Names) (word : List Bool) (a : Assignment) :
    (forbid ns word).eval a = false ↔ ∀ v ∈ ns, a v = value ns word v := by
  have flip (x y : Bool) : x = !y ↔ x ≠ y := by cases x <;> cases y <;> decide
  rw [← Bool.not_eq_true,Clause.eval_eq_true_iff]
  constructor
  · intro no v hv
    by_contra ne
    exact no ⟨_,List.mem_map_of_mem (f := fun w => (w,!(value ns word w))) hv,
      (flip ..).mpr ne⟩
  · rintro same ⟨l,hl,yes⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact (flip ..).mp yes (same v hv)

def patterns (rows : Equations) (ns : Names) : List (List Bool) :=
  (assignments 2 ns).filter fun w => check rows (value ns w)

def encode (rows : Equations) : Option (CNF Nat) :=
  if !XORSAT.solve rows then some [] else
    if (XORSAT.labels rows).length ≤ 2 then
      some ((patterns rows (XORSAT.labels rows)).map (forbid (XORSAT.labels rows)))
    else none

theorem encode_exact {rows : Equations} {f : CNF Nat} (found : encode rows = some f)
    (a : Assignment) : f.eval a = true ↔ ¬ rows.Holds a := by
  unfold encode at found
  split at found
  · rename_i impossible
    obtain rfl := Option.some.inj found
    have no : XORSAT.solve rows = false := by cases eq : XORSAT.solve rows <;> simp_all
    simp only [CNF.eval_nil,true_iff]
    exact fun ha => Bool.false_ne_true (no.symm.trans ((XORSAT.solve_eq_true_iff rows).mpr ⟨a,ha⟩))
  · split at found
    · rename_i short
      obtain rfl := Option.some.inj found
      let ns := XORSAT.labels rows
      have changeAt (b : Assignment) (same : ∀ v ∈ ns, a v = b v) :
          rows.Holds a ↔ rows.Holds b := by
        have sameList (e : Eqn) (he : e ∈ rows) : e.vars.map a = e.vars.map b :=
          List.map_congr_left fun v hv => same v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
        exact ⟨fun h e he => by simpa only [AffineEquation.Holds,← sameList e he] using h e he,
          fun h e he => by simpa only [AffineEquation.Holds,sameList e he] using h e he⟩
      constructor
      · intro yes denied
        let w := ns.map a
        have same (v : Nat) (hv : v ∈ ns) : a v = value ns w v := by
          simp [value,w,List.idxOf_lt_length_iff.mpr hv]
        have listed : w ∈ patterns rows ns := by
          refine List.mem_filter.mpr ⟨?_,(check_exact ..).mpr ((changeAt _ same).mp denied)⟩
          rw [assignments_of_fits short,mem_bitWords,List.length_map]
        have no := (forbid_false ns w a).mpr same
        exact Bool.false_ne_true (no.symm.trans
          ((CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem listed)))
      · intro notDenied
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
        have denial := (check_exact ..).mp (List.mem_filter.mp hw).2
        cases answer : (forbid ns w).eval a with
        | true => rfl
        | false => exact (notDenied ((changeAt _ ((forbid_false ..).mp answer)).mpr denial)).elim
    · cases found

theorem encode_width {rows : Equations} {f : CNF Nat} (found : encode rows = some f) :
    ∀ r ∈ f, r.length ≤ 2 := by
  unfold encode at found
  split at found
  · obtain rfl := Option.some.inj found
    simp
  · split at found
    · rename_i short
      obtain rfl := Option.some.inj found
      intro r hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      simpa only [forbid,List.length_map] using short
    · cases found

theorem encode_count {rows : Equations} {f : CNF Nat} (found : encode rows = some f) : f.length ≤ 4 := by
  unfold encode at found
  split at found
  · obtain rfl := Option.some.inj found
    decide
  · split at found
    · rename_i small
      obtain rfl := Option.some.inj found
      rw [List.length_map]
      exact (List.length_filter_le ..).trans
        ((ClosedComponentSqueeze.assignments_count small).trans_le (Nat.pow_le_pow_right (by decide) small))
    · cases found

private theorem flip_parity {ns : Names} (unique : ns.Nodup) (a : Assignment) {v : Nat} (hit : v ∈ ns) :
    (ns.map (fun w => if w = v then !a w else a w)).sum = !((ns.map a).sum) := by
  induction ns with
  | nil => simp at hit
  | cons w ns ih =>
    have ⟨away,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hit with rfl | later
    · have same : ns.map (fun x => if x = v then !a x else a x) = ns.map a :=
        List.map_congr_left fun x hx => by simp [show x ≠ v from fun h => away (h ▸ hx)]
      simp only [List.map_cons,List.sum_cons,same]
      generalize a v = x
      generalize (List.map a ns).sum = y
      cases x <;> cases y <;> rfl
    · have different : w ≠ v := fun eq => away (eq.symm ▸ later)
      simp only [List.map_cons,List.sum_cons,ite_eq_right different,ih tail later]
      generalize a w = x
      generalize (List.map a ns).sum = y
      cases x <;> cases y <;> rfl

theorem any_binary_encoding_support {rows : Equations} (unique : ∀ e ∈ rows, e.vars.Nodup)
    (live : XORSAT.Satisfiable rows) {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (exactness : ∀ a : Assignment, f.eval a = true ↔ ¬ rows.Holds a) :
    (XORSAT.labels rows).length ≤ 2 := by
  classical
  obtain ⟨a,denied⟩ := live
  have no : f.eval a ≠ true := fun yes => (exactness _).mp yes denied
  have problem : ∃ r ∈ f, r.eval a ≠ true := by
    by_contra absent
    exact no ((CNF.eval_eq_true_iff ..).mpr fun r hr => by
      by_contra missing
      exact absent ⟨r,hr,missing⟩)
  obtain ⟨r,hr,bad⟩ := problem
  have within : XORSAT.labels rows ⊆ r.map Prod.fst := by
    intro v hv
    by_contra outside
    obtain ⟨e,he,inRow⟩ := XORSAT.mem_labels.mp hv
    let b : Assignment := fun w => if w = v then !a w else a w
    have keep : r.eval b = r.eval a := Clause.eval_congr fun l hl => by
      have away : l.1 ≠ v := fun eq => outside (eq ▸ List.mem_map_of_mem hl)
      simp [b,away]
    have changed : ¬ rows.Holds b := by
      intro both
      have flip := flip_parity (unique e he) a inRow
      change (e.vars.map b).sum = !((e.vars.map a).sum) at flip
      rw [both e he,denied e he] at flip
      cases rhs : e.rhs <;> simp [rhs] at flip
    exact bad (keep.symm.trans ((CNF.eval_eq_true_iff ..).mp ((exactness b).mpr changed) r hr))
  exact ((XORSAT.nodup_labels rows).length_le_of_subset within).trans
    (by simpa only [List.length_map] using width r hr)

theorem encode_complete {rows : Equations} (unique : ∀ e ∈ rows, e.vars.Nodup)
    {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (exactness : ∀ a : Assignment, f.eval a = true ↔ ¬ rows.Holds a) :
    ∃ out, encode rows = some out := by
  cases live : XORSAT.solve rows with
  | false => exact ⟨[],by simp [encode,live]⟩
  | true =>
    have small := any_binary_encoding_support unique ((XORSAT.solve_eq_true_iff _).mp live) width exactness
    exact ⟨(patterns rows (XORSAT.labels rows)).map (forbid (XORSAT.labels rows)),by simp [encode,live,small]⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary
