import ResidualChainMatchingLayoutNative
import ResidualFourChoiceFeedbackRoundAffineNative

/-! Read four complementary rows as one unconditional unit before emitting
    binary intermediates. Smaller witnessing clauses are admissible too. -/
namespace CanonicalResidual.CompanionSquare

open Cslib.Logic.PL Cslib.Complexity
open BoundedInputResolution (without)

set_option maxHeartbeats 950000
set_option maxRecDepth 18000

abbrev Query := Literal Nat × (Nat × Nat)

def proposal (r : Clause Nat) (keep : Literal Nat) : Query :=
  let rest := without keep r
  let x := (rest.getD 0 (0,false)).1
  let y := (rest.getD 1 (0,false)).1
  (keep,min x y,max x y)

def trials (f : CNF Nat) : List Query :=
  ((f.filter fun r => r.length == 3).flatMap fun r => r.map (proposal r)).dedup

def corner (q : Query) (x y : Bool) : Clause Nat := [q.1,(q.2.1,x),(q.2.2,y)]

def corners (q : Query) : CNF Nat :=
  [corner q false false,corner q false true,corner q true false,corner q true true]

def witnessed (f : CNF Nat) (goalRow : Clause Nat) : Bool :=
  f.any fun s => s.all goalRow.contains

def forces (f : CNF Nat) (q : Query) : Bool := (corners q).all (witnessed f)

def additions (f : CNF Nat) : CNF Nat :=
  (((trials f).filter (forces f)).map fun q => [q.1]).dedup.filter fun c => !f.contains c

def contract (f : CNF Nat) : CNF Nat := ChainMatching.Layout.clean (f ++ additions f)

theorem witnessed_exact (f : CNF Nat) (r : Clause Nat) :
    witnessed f r = true ↔ ∃ c ∈ f,c ⊆ r := by
  simp [witnessed,List.any_eq_true,List.all_eq_true,List.subset_def]

theorem forces_exact (f : CNF Nat) (q : Query) :
    forces f q = true ↔ ∀ x y : Bool,∃ c ∈ f,c ⊆ corner q x y := by
  simp only [forces,List.all_eq_true]
  constructor
  · intro passed x y
    exact (witnessed_exact ..).mp (passed _ (by cases x <;> cases y <;> simp [corners]))
  · intro covered r used
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact (witnessed_exact ..).mpr (covered _ _)

theorem forces_sound {f : CNF Nat} {q : Query} (hit : forces f q = true)
    {a : Nat → Bool} (model : f.eval a = true) : q.1.eval a = true := by
  obtain ⟨c,used,sub⟩ := (forces_exact f q).mp hit (!(a q.2.1)) (!(a q.2.2))
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c used)
  have onCorner : (corner q (!(a q.2.1)) (!(a q.2.2))).eval a = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,on⟩
  simpa [corner,Clause.eval_cons,Literal.eval] using onCorner

theorem additions_member {f : CNF Nat} {c : Clause Nat} :
    c ∈ additions f ↔ c ∉ f ∧ ∃ q ∈ trials f,forces f q = true ∧ c = [q.1] := by
  simp only [additions,List.mem_filter,List.mem_dedup,List.mem_map,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨q,⟨seen,check⟩,rfl⟩,absent⟩
    exact ⟨fun h => absent (List.contains_iff_mem.mpr h),q,seen,check,rfl⟩
  · rintro ⟨absent,q,seen,check,rfl⟩
    exact ⟨⟨q,⟨seen,check⟩,rfl⟩,fun h => absent (List.contains_iff_mem.mp h)⟩

theorem contract_exact (f : CNF Nat) (a : Nat → Bool) : (contract f).eval a = true ↔ f.eval a = true := by
  rw [contract,ChainMatching.Layout.clean_exact,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro c used
  obtain ⟨_,q,_,hit,rfl⟩ := additions_member.mp used
  simpa [Clause.eval_cons] using forces_sound hit model

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (contract_exact f)

theorem reachable_unit {f : CNF Nat} {q : Query}
    (seen : q ∈ trials f) (hit : forces f q = true) : [q.1] ∈ contract f := by
  have source : [q.1] ∈ f ++ additions f := by
    by_cases old : [q.1] ∈ f
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (additions_member.mpr ⟨old,q,seen,hit,rfl⟩)
  exact List.mem_filter.mpr ⟨source,by simp [ChainMatching.Layout.keep]⟩

theorem removes_witnessed_wide_rows (f : CNF Nat) {q : Query}
    (seen : q ∈ trials f) (hit : forces f q = true) {c : Clause Nat} (wide : 1 < c.length)
    (contains : q.1 ∈ c) : c ∉ contract f := by
  intro kept
  have chosen : q.1 ∈ ChainMatching.Layout.units (f ++ additions f) := by
    have unit := (List.mem_filter.mp (reachable_unit seen hit)).1
    exact ChainMatching.Layout.units_exact.mpr unit
  have checks := (List.mem_filter.mp kept).2
  have witnessed := List.any_eq_true.mpr ⟨q.1,contains,List.contains_iff_mem.mpr chosen⟩
  simp [ChainMatching.Layout.keep,Nat.not_le.mpr wide,witnessed] at checks

private theorem two_orders {A : Type} {r : List A} {x y : A} (perm : r.Perm [x,y]) :
    r = [x,y] ∨ r = [y,x] := by
  have len := perm.length_eq
  match r, len with
  | [first,last],_ =>
    have start := perm.mem_iff.mp (show first ∈ [first,last] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at start
    rcases start with rfl | rfl
    · exact .inl (by rw [List.perm_singleton.mp (List.Perm.cons_inv perm)])
    · have swapped := perm.trans (List.Perm.swap ..)
      exact .inr (by rw [List.perm_singleton.mp (List.Perm.cons_inv swapped)])

theorem proposal_of_corner {r : Clause Nat} {q : Query} {a b : Bool}
    (distinct : q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2) (sorted : q.2.1 ≤ q.2.2)
    (perm : r.Perm (corner q a b)) : proposal r q.1 = q := by
  have noL : (q.2.1,a) ≠ q.1 := fun same => distinct.1 (congrArg Prod.fst same).symm
  have noR : (q.2.2,b) ≠ q.1 := fun same => distinct.2 (congrArg Prod.fst same).symm
  have tail : (without q.1 r).Perm [(q.2.1,a),(q.2.2,b)] := by
    simpa [without,corner,noL,noR] using perm.filter (fun l => l != q.1)
  rcases two_orders tail with left | right
  · simp [proposal,left,Nat.min_eq_left sorted,Nat.max_eq_right sorted]
  · simp [proposal,right,Nat.min_eq_right sorted,Nat.max_eq_left sorted]

theorem any_square_keeps_unit {f : CNF Nat} (q : Query)
    (distinct : q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2) (sorted : q.2.1 ≤ q.2.2)
    (listed : ∀ x y : Bool,∃ r ∈ f,r.Perm (corner q x y)) : [q.1] ∈ contract f := by
  obtain ⟨r,used,order⟩ := listed false false
  have len : r.length = 3 := order.length_eq
  have face : q.1 ∈ r := order.mem_iff.mpr (by simp [corner])
  have trial : q ∈ trials f := List.mem_dedup.mpr (List.mem_flatMap.mpr
    ⟨r,List.mem_filter.mpr ⟨used,beq_iff_eq.mpr len⟩,
      List.mem_map.mpr ⟨q.1,face,proposal_of_corner distinct sorted order⟩⟩)
  apply reachable_unit trial ((forces_exact f q).mpr ?_)
  intro x y
  obtain ⟨c,seen,order⟩ := listed x y
  exact ⟨c,seen,fun _ h => order.mem_iff.mp h⟩

theorem trials_bound (f : CNF Nat) : (trials f).length ≤ 3 * f.length := by
  let rows := f.filter fun r => r.length == 3
  have exactLength : ∀ r ∈ rows,r.length = 3 := fun r used => beq_iff_eq.mp (List.mem_filter.mp used).2
  have total (xs : CNF Nat) (sized : ∀ r ∈ xs,r.length = 3) :
      (xs.flatMap fun r => r.map (proposal r)).length = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      rw [sized _ List.mem_cons_self,ih (fun r h => sized r (List.mem_cons_of_mem _ h))]
      omega
  have bound := (List.dedup_sublist (rows.flatMap fun r => r.map (proposal r))).length_le
  exact bound.trans (by rw [total rows exactLength]; exact Nat.mul_le_mul_left 3 (List.length_filter_le _ _))

/-- Keep only the compressed candidates before reading the global chain. -/
def collapseForMatching (f : CNF Nat) : CNF Nat :=
  let inner := OrientedLinkBatch.reduce (CompanionCollapse.collapse f)
  let compressed := CompanionCollapse.collapse (contract inner)
  ChainMatching.Layout.layout (ChainMatching.Layout.clean compressed)

theorem collapseForMatching_sat (f : CNF Nat) : (collapseForMatching f).Satisfiable ↔ f.Satisfiable := by
  unfold collapseForMatching
  dsimp only
  exact (exists_congr (fun a => by rw [ChainMatching.Layout.layout_exact])).trans
    ((exists_congr (fun a => ChainMatching.Layout.clean_exact _ a)).trans
      ((CompanionCollapse.collapse_sat _).trans ((contract_sat _).trans
        ((OrientedLinkBatch.reduce_sat _).trans (CompanionCollapse.collapse_sat _)))))

end CanonicalResidual.CompanionSquare
