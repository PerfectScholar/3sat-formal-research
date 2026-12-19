import ResidualScopeGuardStarTriangleFree
import ResidualNAEFiniteAverage
import Mathlib.Data.ZMod.Basic

/-! A finite linear triangle-free incidence board that can be signed to be unsatisfiable. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Witness

open Cslib.Logic.PL
open DistinctSupports (support support_triple support_mem)
open CanonicalResidual.NAE.FiniteAverage
open scoped BigOperators

local notation "eventScore" => CanonicalResidual.NAE.FiniteAverage.indicator
set_option maxRecDepth 4096

private abbrev Point := Fin 4 → ZMod 3
private abbrev Direction := Fin 4 → Bool
private abbrev RowIndex := Point × Direction
private abbrev Site := Fin 3 × Point
private abbrev Sign := Bool × Bool × Bool

private def scalar (p : Fin 3) (x : ZMod 3) (b : Bool) : ZMod 3 :=
  x + (p.val : ZMod 3) * (if b then 1 else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem scalar_pair :
    ∀ (p q : Fin 3) (x y : ZMod 3) (a b : Bool),
      p ≠ q → scalar p x a = scalar p y b → scalar q x a = scalar q y b → x = y ∧ a = b := by
  decide +kernel

private abbrev Curve := ZMod 3 × Bool

private def localTriangle (parts : Fin 3 × Fin 3 × Fin 3) (lines : Curve × Curve × Curve) : Prop :=
  let (p,q,r) := parts
  let ((x,a),(y,b),(z,c)) := lines
  p ≠ q → q ≠ r → r ≠ p → scalar p x a = scalar p y b → scalar q y b = scalar q z c →
    scalar r z c = scalar r x a → x = y ∧ a = b

private instance (parts : Fin 3 × Fin 3 × Fin 3) (lines : Curve × Curve × Curve) :
    Decidable (localTriangle parts lines) := by
  obtain ⟨p,q,r⟩ := parts
  obtain ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩⟩ := lines
  unfold localTriangle
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_triangle : ∀ parts lines, localTriangle parts lines := by
  decide +kernel

private theorem scalar_triangle (p q r : Fin 3) (x y z : ZMod 3) (a b c : Bool) :
    p ≠ q → q ≠ r → r ≠ p → scalar p x a = scalar p y b → scalar q y b = scalar q z c →
      scalar r z c = scalar r x a → x = y ∧ a = b :=
  check_triangle (p,q,r) ((x,a),(y,b),(z,c))

private def vertex (j : RowIndex) (p : Fin 3) : Site :=
  (p,fun k => scalar p (j.1 k) (j.2 k))

private noncomputable def number : Site ↪ Nat where
  toFun v := (Fintype.equivFin Site v).val
  inj' := fun _ _ eq => (Fintype.equivFin Site).injective (Fin.ext eq)

private noncomputable def row (j : RowIndex) (s : Sign) : Clause Nat :=
  [(number (vertex j 0),s.1),(number (vertex j 1),s.2.1),(number (vertex j 2),s.2.2)]

private noncomputable def formula (s : RowIndex → Sign) : CNF Nat :=
  (Finset.univ : Finset RowIndex).toList.map (fun j => row j (s j))

private theorem row_mem (s : RowIndex → Sign) (j : RowIndex) : row j (s j) ∈ formula s :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ j))

private theorem support_row {j : RowIndex} {s : Sign} {v : Nat} :
    v ∈ support (row j s) ↔ ∃ p : Fin 3, v = number (vertex j p) := by
  simp only [row,support_triple,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨p,h⟩
    fin_cases p <;> tauto

private theorem coordinate {j k : RowIndex} {p q : Fin 3}
    (eq : number (vertex j p) = number (vertex k q)) : p = q :=
  congrArg Prod.fst (number.injective eq)

private theorem intersects {j k : RowIndex} {p : Fin 3}
    (eq : number (vertex j p) = number (vertex k p)) (i : Fin 4) :
    scalar p (j.1 i) (j.2 i) = scalar p (k.1 i) (k.2 i) :=
  congrFun (congrArg Prod.snd (number.injective eq)) i

private theorem matching_points {j k : RowIndex} {p q : Fin 3} (apart : p ≠ q)
    (one : number (vertex j p) = number (vertex k p)) (two : number (vertex j q) = number (vertex k q)) :
    j = k := by
  apply Prod.ext <;> funext i
  · exact (scalar_pair p q _ _ _ _ apart (intersects one i) (intersects two i)).1
  · exact (scalar_pair p q _ _ _ _ apart (intersects one i) (intersects two i)).2

private theorem coords_triangle {j k m : RowIndex} {p q r : Fin 3}
    (pq : p ≠ q) (qr : q ≠ r) (rp : r ≠ p)
    (one : number (vertex j p) = number (vertex k p))
    (two : number (vertex k q) = number (vertex m q))
    (three : number (vertex m r) = number (vertex j r)) : j = k := by
  apply Prod.ext <;> funext i
  · exact (scalar_triangle p q r _ _ _ _ _ _ pq qr rp
      (intersects one i) (intersects two i) (intersects three i)).1
  · exact (scalar_triangle p q r _ _ _ _ _ _ pq qr rp
      (intersects one i) (intersects two i) (intersects three i)).2

theorem board_linear (s : RowIndex → Sign) : HornPair.LinearThree (formula s) := by
  constructor
  · intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    refine ⟨rfl,?_⟩
    have apart (p q : Fin 3) (diff : p ≠ q) : number (vertex j p) ≠ number (vertex j q) :=
      fun same => diff (coordinate same)
    simp [row,support_triple,Finset.card_insert_of_notMem,
      apart 0 1 (by decide),apart 0 2 (by decide),apart 1 2 (by decide)]
  · intro c hc d hd different
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hd
    by_contra! many
    obtain ⟨x,hx,y,hy,distinct⟩ := Finset.one_lt_card.mp many
    obtain ⟨p,px⟩ := support_row.mp (Finset.mem_inter.mp hx).1
    obtain ⟨p',px'⟩ := support_row.mp (Finset.mem_inter.mp hx).2
    obtain ⟨q,qy⟩ := support_row.mp (Finset.mem_inter.mp hy).1
    obtain ⟨q',qy'⟩ := support_row.mp (Finset.mem_inter.mp hy).2
    have hp := coordinate (px.symm.trans px')
    have hq := coordinate (qy.symm.trans qy')
    subst p'
    subst q'
    have sep : p ≠ q := fun eq => distinct (px.trans (eq.symm ▸ qy.symm))
    have same := matching_points sep (px.symm.trans px') (qy.symm.trans qy')
    exact different (congrArg (fun j => row j (s j)) same)

theorem board_no_triangle (s : RowIndex → Sign) : NoTriangle (formula s) := by
  intro c hc d hd e he cd de ec x hx y hy z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hd
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,px⟩ := support_row.mp (Finset.mem_inter.mp hx).1
  obtain ⟨p',px'⟩ := support_row.mp (Finset.mem_inter.mp hx).2
  obtain ⟨q,qy⟩ := support_row.mp (Finset.mem_inter.mp hy).1
  obtain ⟨q',qy'⟩ := support_row.mp (Finset.mem_inter.mp hy).2
  obtain ⟨r,rz⟩ := support_row.mp (Finset.mem_inter.mp hz).1
  obtain ⟨r',rz'⟩ := support_row.mp (Finset.mem_inter.mp hz).2
  have hp := coordinate (px.symm.trans px')
  have hq := coordinate (qy.symm.trans qy')
  have hr := coordinate (rz.symm.trans rz')
  subst p'
  subst q'
  subst r'
  by_contra! all
  have pq : p ≠ q := fun eq => all.1 (px'.trans (eq.symm ▸ qy.symm))
  have qr : q ≠ r := fun eq => all.2.1 (qy'.trans (eq.symm ▸ rz.symm))
  have rp : r ≠ p := fun eq => all.2.2 (rz'.trans (eq.symm ▸ px.symm))
  have same := coords_triangle pq qr rp (px.symm.trans px') (qy.symm.trans qy') (rz.symm.trans rz')
  exact cd (congrArg (fun j => row j (s j)) same)

private def rejects (a : Site → Bool) (j : RowIndex) : Sign :=
  (!(a (vertex j 0)),!(a (vertex j 1)),!(a (vertex j 2)))

private theorem sign_iff (s : Sign) (a b c : Bool) :
    (a = s.1 ∨ b = s.2.1 ∨ c = s.2.2) ↔ s ≠ (!a,!b,!c) := by
  obtain ⟨u,v,w⟩ := s
  cases u <;> cases v <;> cases w <;> cases a <;> cases b <;> cases c <;> decide

private theorem eval_row (s : Sign) (a : Nat → Bool) (j : RowIndex) :
    (row j s).eval a = true ↔ s ≠ rejects (a ∘ number) j := by
  simpa [row,rejects,Literal.eval,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true] using
    sign_iff s (a (number (vertex j 0))) (a (number (vertex j 1))) (a (number (vertex j 2)))

private noncomputable def models (s : RowIndex → Sign) : ℚ :=
  ∑ a : Site → Bool, eventScore (∀ j, s j ≠ rejects a j)

private theorem avg_keeps (b : Sign) :
    avg (fun s : Sign => eventScore (s ≠ b)) = 7/8 := by
  classical
  rw [avg_card_filter,show (Finset.univ.filter (· ≠ b) : Finset Sign) = Finset.univ.erase b by
    ext r; simp]
  rw [Finset.card_erase_of_mem (Finset.mem_univ b)]
  norm_num [Fintype.card_prod]

private theorem avg_for_model (a : Site → Bool) :
    avg (fun s : RowIndex → Sign => eventScore (∀ j, s j ≠ rejects a j)) =
      (7/8 : ℚ)^(Fintype.card RowIndex) := by
  classical
  have eq (s : RowIndex → Sign) :
      eventScore (∀ j, s j ≠ rejects a j) = ∏ j, eventScore (s j ≠ rejects a j) := by
    by_cases all : ∀ j, s j ≠ rejects a j
    · simp [CanonicalResidual.NAE.FiniteAverage.indicator,all]
    · push Not at all
      obtain ⟨j,hj⟩ := all
      have no : ¬ ∀ k, s k ≠ rejects a k := fun agree => agree j hj
      rw [show eventScore (∀ j, s j ≠ rejects a j) = 0 by
        exact ite_eq_right no]
      exact (Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [CanonicalResidual.NAE.FiniteAverage.indicator,hj])).symm
  simp_rw [eq]
  rw [avg_product (fun j s => eventScore (s ≠ rejects a j))]
  simp only [avg_keeps,Finset.prod_const,Finset.card_univ]

private theorem avg_models_lt_one : avg models < 1 := by
  classical
  unfold models
  rw [avg_sum]
  simp only [avg_for_model,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat]
  change (2 : ℚ)^(3*81) * (7/8 : ℚ)^(81*16) < 1
  rw [Nat.mul_comm 81 16,pow_mul (2 : ℚ),pow_mul (7/8 : ℚ),← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by decide)

private theorem signs_without_models : ∃ s : RowIndex → Sign, ¬ (formula s).Satisfiable := by
  obtain ⟨s,small⟩ := exists_below avg_models_lt_one
  refine ⟨s,?_⟩
  rintro ⟨a,yes⟩
  have fit (j : RowIndex) : s j ≠ rejects (a ∘ number) j :=
    (eval_row ..).mp ((CNF.eval_eq_true_iff ..).mp yes _ (row_mem s j))
  have one := Finset.single_le_sum (f := fun a : Site → Bool => eventScore (∀ j, s j ≠ rejects a j))
    (fun _ _ => indicator_nonneg _) (Finset.mem_univ (a ∘ number))
  have hit : eventScore (∀ j, s j ≠ rejects (a ∘ number) j) = 1 := ite_eq_left fit
  have ge : 1 ≤ models s := by simpa only [hit,models] using one
  exact (not_le_of_gt small) ge

theorem paired_same_support :
    ∃ f g : CNF Nat, f.map support = g.map support ∧ ¬ f.Satisfiable ∧ g.Satisfiable ∧
      f.length = 1296 ∧ g.length = 1296 ∧ solve f = none ∧ solve g = none := by
  obtain ⟨s,no⟩ := signs_without_models
  let yes : RowIndex → Sign := fun _ => (true,true,true)
  have count (u : RowIndex → Sign) : (formula u).length = 1296 := by
    norm_num [formula,Fintype.card_prod,Fintype.card_fun,ZMod.card]
  have sound : (formula yes).Satisfiable := by
    refine ⟨fun _ => true,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    simp [yes,row,Clause.eval_cons,Literal.eval]
  have same : (formula s).map support = (formula yes).map support := by
    simp [formula,row,List.map_map,Function.comp_def,support_triple]
  have stays (u : RowIndex → Sign) : solve (formula u) = none :=
    solve_declines (board_linear u) (board_no_triangle u) (by intro h; have := count u; simp [h] at this)
  exact ⟨formula s,formula yes,same,no,sound,count s,count yes,stays s,stays yes⟩

theorem exists_unsat : ∃ f : CNF Nat, HornPair.LinearThree f ∧ NoTriangle f ∧ ¬ f.Satisfiable := by
  obtain ⟨s,absent⟩ := signs_without_models
  exact ⟨formula s,board_linear s,board_no_triangle s,absent⟩

private def neutralSign (j : RowIndex) : Sign := (j.2 0,!(j.2 0),j.2 0)

noncomputable def neutralBoard : CNF Nat := formula neutralSign

noncomputable def neutralPort : Nat := number (0,fun _ => 0)

theorem neutral_shape : HornPair.LinearThree neutralBoard ∧ NoTriangle neutralBoard :=
  ⟨board_linear _,board_no_triangle _⟩

theorem neutral_uniform (b : Bool) : neutralBoard.eval (fun _ => b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  cases q : j.2 0 <;> cases b <;>
    simp [row,neutralSign,q,Clause.eval_cons,Literal.eval]

private theorem number_bound (v : Site) : number v < 243 := by
  have card : Fintype.card Site = 243 := by simp [Site,Point]
  exact card ▸ (Fintype.equivFin Site v).isLt

theorem neutral_names_bound {v : Nat} (live : v ∈ neutralBoard.vars) : v < 243 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp live
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,rfl⟩ := support_row.mp (support_mem.mpr ⟨(v,b),lit,rfl⟩)
  exact number_bound _

theorem neutral_port_bound : neutralPort < 243 := number_bound _

private def oneDirection (first : Bool) (slot : Fin 3) (i : Fin 4) : Bool :=
  if i = 0 then first else i == slot.succ

private def through (p : Fin 3) (point : Point) (b : Bool) (s : Fin 3) : RowIndex :=
  let dir := oneDirection (if p = 1 then !b else b) s
  (fun i => point i - (p.val : ZMod 3) * (if dir i then 1 else 0),dir)

private theorem through_vertex (p : Fin 3) (point : Point) (b : Bool) (s : Fin 3) :
    vertex (through p point b s) p = (p,point) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [vertex,scalar,through]
  exact sub_add_cancel _ _

private theorem through_signed (p : Fin 3) (point : Point) (b : Bool) (s : Fin 3) :
    (number (p,point),b) ∈ row (through p point b s) (neutralSign (through p point b s)) := by
  have h := congrArg number (through_vertex p point b s)
  fin_cases p <;> cases b <;> simp [row,neutralSign,through,oneDirection] at h ⊢
  all_goals first | exact h.symm | exact Or.inl h.symm | exact Or.inr h.symm

private theorem through_injective (p : Fin 3) (point : Point) (b : Bool) :
    Function.Injective (through p point b) := by
  intro s t eq
  have same := congrFun (congrArg Prod.snd eq) s.succ
  have different : s.succ ≠ 0 := Fin.succ_ne_zero _
  simp only [through,oneDirection,different,ite_false,beq_self_eq_true] at same
  exact Fin.succ_injective _ (beq_iff_eq.mp same.symm)

private theorem row_injective (s : RowIndex → Sign) :
    Function.Injective (fun j => row j (s j)) := by
  intro j k eq
  apply matching_points (p := 0) (q := 1) (by decide)
  · have h := congrArg (fun (r : Clause Nat) => (r[0]?).map Prod.fst) eq
    simpa only [row,List.getElem?_cons_zero,Option.map_some,Option.some.injEq] using h
  · have h := congrArg (fun (r : Clause Nat) => (r[1]?).map Prod.fst) eq
    simpa [row] using h

theorem neutral_port_live : neutralPort ∈ neutralBoard.vars := by
  let i := through 0 (fun _ => 0) true 0
  exact CNF.mem_vars.mpr ⟨row i (neutralSign i),row_mem _ i,true,through_signed 0 (fun _ => 0) true 0⟩

theorem neutral_three_rows {v : Nat} (live : v ∈ neutralBoard.vars) (b : Bool) :
    ∃ a ∈ neutralBoard,∃ c ∈ neutralBoard,∃ d ∈ neutralBoard,
      a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ (v,b) ∈ a ∧ (v,b) ∈ c ∧ (v,b) ∈ d := by
  obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp live
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,rfl⟩ := support_row.mp (support_mem.mpr ⟨(v,s),lit,rfl⟩)
  let z := (vertex j p).2
  have coords : (p,z) = vertex j p := rfl
  let line (n : Fin 3) := through p z b n
  let signed (n : Fin 3) := row (line n) (neutralSign (line n))
  have unique : Function.Injective signed := (row_injective neutralSign).comp (through_injective p z b)
  have has (n : Fin 3) : (number (vertex j p),b) ∈ signed n :=
    coords ▸ through_signed p z b n
  refine ⟨signed 0,row_mem _ _,signed 1,row_mem _ _,signed 2,row_mem _ _,?_,?_,?_,has 0,has 1,has 2⟩
  · exact fun eq => (by decide : (0 : Fin 3) ≠ 1) (unique eq)
  · exact fun eq => (by decide : (0 : Fin 3) ≠ 2) (unique eq)
  · exact fun eq => (by decide : (1 : Fin 3) ≠ 2) (unique eq)

theorem neutral_unsat_mate :
    ∃ f : CNF Nat,HornPair.LinearThree f ∧ NoTriangle f ∧
      f.map (List.map Prod.fst) = neutralBoard.map (List.map Prod.fst) ∧ ¬ f.Satisfiable := by
  obtain ⟨s,no⟩ := signs_without_models
  refine ⟨formula s,board_linear s,board_no_triangle s,?_,no⟩
  simp [neutralBoard,formula,row,List.map_map,Function.comp_def]

#print axioms neutral_unsat_mate
#print axioms neutral_shape
#print axioms neutral_uniform
#print axioms neutral_names_bound
#print axioms neutral_port_bound
#print axioms neutral_port_live
#print axioms neutral_three_rows

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Witness
