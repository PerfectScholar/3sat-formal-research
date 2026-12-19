import ResidualBinaryFrameRollingOrder
import ResidualBinaryFrameRollingExamples

/-! A connected binary frame admits a full cube after fixing one guard. -/
namespace CanonicalResidual.BinaryFrameMonomials.Rolling.Star

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

def frame (n : Nat) : CNF Nat :=
  (List.range (3*n)).map fun i => [(0,false),(i+1,false)]

def row (i : Nat) : Eqn := ⟨[3*i+1,3*i+2,3*i+3],true⟩

def board : Nat → XORSAT.System
  | 0 => []
  | n+1 => row n :: board n

theorem frame_width (n : Nat) : ∀ r ∈ frame n, r.length ≤ 2 := by
  intro r h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem guard_false (n : Nat) (a : Assignment) (off : a 0 = false) : (frame n).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp [Clause.eval_cons,Literal.eval,off]

theorem board_scope (n : Nat) (e : Eqn) (he : e ∈ board n) (v : Nat) (hv : v ∈ e.vars) :
    0 < v ∧ v ≤ 3*n := by
  induction n with
  | zero => simp [board] at he
  | succ n ih =>
    rcases List.mem_cons.mp he with rfl | rest
    · simp [row] at hv
      omega
    · have h := ih rest
      omega

private def expansion (base : List Nat) : Nat → Polynomial
  | 0 => [[]]
  | n+1 => multiply (linear base (row n)) (expansion base n)

private theorem factor_shape (base : List Nat) (i : Nat) {m : Monomial} (hm : m ∈ linear base (row i)) :
    m = [] ∨ ∃ v, 3*i < v ∧ v ≤ 3*i+3 ∧ m = [v] := by
  unfold linear at hm
  split at hm
  · simp [row] at hm
    rcases hm with rfl | rfl | rfl <;> exact Or.inr ⟨_,by omega,by omega,rfl⟩
  · simp [row] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals exact Or.inr ⟨_,by omega,by omega,rfl⟩

private theorem factor_nodup (base : List Nat) (i : Nat) : (linear base (row i)).Nodup := by
  unfold linear
  split <;> simp [row]

private theorem expansion_shape (base : List Nat) (n : Nat) {m : Monomial} (hm : m ∈ expansion base n) :
    m.Pairwise (fun x y => y < x) ∧ ∀ v ∈ m, 0 < v ∧ v ≤ 3*n := by
  induction n generalizing m with
  | zero =>
    have nil : m = [] := List.mem_singleton.mp hm
    simp [nil]
  | succ n ih =>
    obtain ⟨head,hHead,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨tail,hTail,rfl⟩ := List.mem_map.mp hs
    obtain ⟨desc,range⟩ := ih hTail
    rcases factor_shape _ _ hHead with rfl | ⟨v,large,small,rfl⟩
    · exact ⟨desc,fun v hv => by have h := range v hv; omega⟩
    · refine ⟨List.pairwise_cons.mpr ⟨fun w hw => by have h := range w hw; omega,desc⟩,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | left
      · omega
      · have h := range w left
        omega

private theorem cut_factor (base : List Nat) (n : Nat) {m : Monomial} (hm : m ∈ linear base (row n)) :
    m.filter (fun v => decide (3*n < v)) = m := by
  apply List.filter_eq_self.mpr
  rcases factor_shape _ _ hm with rfl | ⟨v,large,_,rfl⟩
  · simp
  · simp [large]

private theorem cut_old (base : List Nat) (n : Nat) {m : Monomial} (hm : m ∈ expansion base n) :
    m.filter (fun v => decide (3*n < v)) = [] :=
  List.filter_eq_nil_iff.mpr fun v hv => by
    have h := (expansion_shape base n hm).2 v hv
    simp [Nat.not_lt_of_ge h.2]

private theorem expansion_nodup (base : List Nat) (n : Nat) : (expansion base n).Nodup := by
  induction n with
  | zero => simp [expansion]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun head _ => ih.map (fun _ _ eq => List.append_cancel_left eq),?_⟩
    refine (List.pairwise_iff_getElem.mpr fun i j hi hj earlier => ?_)
    intro m fromLeft fromRight
    obtain ⟨ls,hls,left⟩ := List.mem_map.mp fromLeft
    obtain ⟨rs,hrs,right⟩ := List.mem_map.mp fromRight
    have same := congrArg (List.filter (fun v : Nat => decide (3*n < v))) (left.trans right.symm)
    rw [List.filter_append,List.filter_append,cut_factor _ _ (List.getElem_mem hi),cut_factor _ _ (List.getElem_mem hj),
      cut_old _ _ hls,cut_old _ _ hrs,List.append_nil,List.append_nil] at same
    have equal := (factor_nodup base n).getElem_inj_iff.mp same
    exact (Nat.ne_of_lt earlier) equal

private theorem expansion_exact (base : List Nat) (n : Nat) (a : Assignment) :
    eval (expansion base n) a = true ↔ (board n).Holds (flip base a) := by
  induction n with
  | zero => simp [expansion,board,eval,term,AffineSystem.Holds,Bool.zero_eq_false]
  | succ n ih =>
    have meet (b c : Bool) : b*c = true ↔ b = true ∧ c = true := by cases b <;> cases c <;> decide
    simp only [expansion,eval_multiply,meet,linear_exact,ih,board,AffineSystem.Holds,List.forall_mem_cons]

private theorem expansion_size (base : List Nat) (n : Nat) : 3^n ≤ (expansion base n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have three : 3 ≤ (linear base (row n)).length := by unfold linear; split <;> simp [row]
    rw [expansion,product_length,pow_succ,Nat.mul_comm (3^n) 3]
    exact Nat.mul_le_mul three ih

def FullProjection (f : CNF Nat) (n : Nat) : Prop :=
  ∀ a : Assignment, ∃ b : Assignment, f.eval b = true ∧ ∀ v, 0 < v → v ≤ 3*n → b v = a v

private theorem change_twice (base : List Nat) (a : Assignment) : flip base (flip base a) = a := by
  funext v
  change base.contains v + (base.contains v + a v) = a v
  cases base.contains v <;> cases a v <;> rfl

private theorem projected_model {f : CNF Nat} {n : Nat} (full : FullProjection f n)
    (base : List Nat) (m : Monomial) :
    ∃ a : Assignment, f.eval (flip base a) = true ∧ ∀ v, 0 < v → v ≤ 3*n → a v = m.contains v := by
  obtain ⟨b,live,same⟩ := full (flip base m.contains)
  refine ⟨flip base b,by rwa [change_twice],?_⟩
  intro v hv hSize
  have round := congrFun (change_twice base m.contains) v
  have agree := same v hv hSize
  simpa only [flip,agree] using round

private theorem closure_on_board {f : CNF Nat} {n : Nat} {base names : List Nat} {m : Monomial} {v : Nat}
    (width : ∀ r ∈ f, r.length ≤ 2) (full : FullProjection f n)
    (inScope : m ⊆ names) (range : ∀ w ∈ m, 0 < w ∧ w ≤ 3*n) (nv : 0 < v) (small : v ≤ 3*n) :
    v ∈ closure (ctx f base names) m ↔ v ∈ m := by
  rw [closure_mem width]
  constructor
  · rintro ⟨_,w,hw,forces⟩
    obtain ⟨a,live,agrees⟩ := projected_model full base m
    obtain ⟨wOn,wSmall⟩ := range w hw
    have set : a w = true := (agrees w wOn wSmall).trans (List.contains_iff_mem.mpr hw)
    exact List.contains_iff_mem.mp ((agrees v nv small).symm.trans (forces a live set))
  · intro hit
    exact ⟨inScope hit,v,hit,fun _ _ pin => pin⟩

private theorem key_is_closure {f : CNF Nat} {n : Nat} {base names : List Nat}
    (width : ∀ r ∈ f, r.length ≤ 2) (full : FullProjection f n) (baseModel : f.eval base.contains = true)
    (frameScope : f.vars ⊆ names) {m : Monomial} (range : ∀ w ∈ m, 0 < w ∧ w ≤ 3*n) :
    key (ctx f base names) m = some (closure (ctx f base names) m) := by
  obtain ⟨a,live,agrees⟩ := projected_model full base m
  have seed : term m a = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨positive,small⟩ := range v hv
    exact (agrees v positive small).trans (List.contains_iff_mem.mpr hv)
  have closed := closure_model width baseModel frameScope live seed
  simp only [key,closed,ite_true]

theorem full_size_of_cube {f : CNF Nat} {n : Nat} {base names : List Nat} {es : XORSAT.System}
    (width : ∀ r ∈ f, r.length ≤ 2) (full : FullProjection f n)
    (baseModel : f.eval base.contains = true) (frameScope : f.vars ⊆ names)
    (boardNames : ∀ v, 0 < v → v ≤ 3*n → v ∈ names) (esScope : ∀ e ∈ es, e.vars ⊆ names)
    (equiv : ∀ a, f.eval a = true → (es.Holds a ↔ (board n).Holds a)) :
    3^n ≤ (ideal (ctx f base names) es).length := by
  let c := ctx f base names
  let p := expansion base n
  have range (m : Monomial) (hm : m ∈ p) : ∀ v ∈ m, 0 < v ∧ v ≤ 3*n := (expansion_shape base n hm).2
  have inScope (m : Monomial) (hm : m ∈ p) : m ⊆ names := fun v hv =>
    let h := range m hm v hv
    boardNames v h.1 h.2
  have keyed : keys c p = p.map (closure c) := by
    unfold keys
    exact List.filterMap_eq_map_iff_forall_eq_some.mpr
      (fun m hm => key_is_closure width full baseModel frameScope (range m hm))
  have distinct : (keys c p).Nodup := by
    rw [keyed]
    apply (List.nodup_map_iff_inj_on (expansion_nodup base n)).mpr
    intro x hx y hy same
    obtain ⟨xOrd,_⟩ := expansion_shape base n hx
    obtain ⟨yOrd,_⟩ := expansion_shape base n hy
    have perm : x.Perm y := (List.perm_ext_iff_of_nodup
      (xOrd.imp fun h => (Nat.ne_of_lt h).symm) (yOrd.imp fun h => (Nat.ne_of_lt h).symm)).mpr (fun v => by
        by_cases valid : 0 < v ∧ v ≤ 3*n
        · rw [← closure_on_board (base := base) width full (inScope x hx) (range x hx) valid.1 valid.2,
            ← closure_on_board (base := base) width full (inScope y hy) (range y hy) valid.1 valid.2]
          exact Iff.of_eq (congrArg (fun m => v ∈ m) same)
        · exact ⟨fun h => (valid (range x hx v h)).elim,fun h => (valid (range y hy v h)).elim⟩)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ both reverse => (Nat.lt_asymm both reverse).elim) xOrd yOrd perm
  have equal : (ideal c es).Perm (normalize (keys c p)) := by
    apply closed_keys_perm (ideal_closed baseModel es) (normalized_keys_closed _ _ _ _)
    intro a live
    rw [normalize_exact,keys_exact width baseModel frameScope p inScope live]
    apply Bool.eq_iff_iff.mpr
    exact (ideal_exact width baseModel frameScope esScope live).trans
      ((equiv (flip base a) live).trans (expansion_exact base n a).symm)
  rw [equal.length_eq,normalize_of_nodup distinct,keyed,List.length_map]
  exact expansion_size base n

theorem frame_full (n : Nat) : FullProjection (frame n) n := by
  intro a
  let b (v : Nat) := if v = 0 then false else a v
  exact ⟨b,guard_false n b rfl,fun v hv _ => ite_eq_right hv.ne'⟩

theorem full_size {n : Nat} {base names : List Nat} {es : XORSAT.System}
    (baseModel : (frame n).eval base.contains = true) (frameScope : (frame n).vars ⊆ names)
    (boardNames : ∀ v, 0 < v → v ≤ 3*n → v ∈ names) (esScope : ∀ e ∈ es, e.vars ⊆ names)
    (equiv : ∀ a, (frame n).eval a = true → (es.Holds a ↔ (board n).Holds a)) :
    3^n ≤ (ideal (ctx (frame n) base names) es).length :=
  full_size_of_cube (frame_width n) (frame_full n) baseModel frameScope boardNames esScope equiv

theorem frame_names (n v : Nat) (positive : 0 < v) (bound : v ≤ 3*n) : v ∈ (frame n).vars := by
  have left : v-1 < 3*n := by omega
  have rowIn : [(0,false),(v,false)] ∈ frame n := by
    apply List.mem_map.mpr
    exact ⟨v-1,List.mem_range.mpr left,by simp [Nat.sub_add_cancel positive]⟩
  exact CNF.mem_vars.mpr ⟨_,rowIn,false,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem solve_declines {n limit : Nat} {es : XORSAT.System} (small : limit+1 < 3^n)
    (equiv : ∀ a, (frame n).eval a = true → (es.Holds a ↔ (board n).Holds a)) :
    solve limit (es,frame n) = none := by
  let s : AffineAbsorption.State := (es,frame n)
  let base := center s.2
  have frameLive : s.2.Satisfiable := ⟨fun _ => false,guard_false n _ rfl⟩
  have baseModel : s.2.eval base.contains = true := by
    rw [center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable (frame_width n) frameLive
  have width : s.2.all AffineBinaryAbsorption.binary = true := List.all_eq_true.mpr fun r hr =>
    decide_eq_true (frame_width n r hr)
  have large := full_size baseModel (frame_covered s)
    (fun v hp hb => frame_covered s (frame_names n v hp hb))
    (fun _ hr => equation_covered s hr) equiv
  have refused := run_none_of_full_size (Nat.lt_of_lt_of_le small large)
  change solve limit s = none
  rw [solve,ite_eq_left width,solveWith,ite_eq_left baseModel,refused]
  rfl

theorem no_order_fits {n limit : Nat} {es : XORSAT.System} (small : limit+1 < 3^n)
    (reordered : (board n).Perm es) : solve limit (es,frame n) = none :=
  solve_declines small fun _ _ =>
    ⟨fun model e he => model e (reordered.mem_iff.mp he),
      fun model e he => model e (reordered.mem_iff.mpr he)⟩

end CanonicalResidual.BinaryFrameMonomials.Rolling.Star
