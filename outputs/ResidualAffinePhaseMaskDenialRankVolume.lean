import ResidualAffinePhaseMaskPairHalf

/-! The denial rank measures exactly how much of an affine board a clause can exclude. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits extend worlds mem_worlds Covered restrict_world nonempty_worlds deny deny_exact bad Apart)
open AffineRelativeBasis (holds_append)
open PairHalf (holds_cons affine_half)

local notation "rejectedWorlds" => AffineClauseVolume.rejected

theorem covered_append {s : Finset Nat} {F G : Equations} (f : Covered s F) (g : Covered s G) : Covered s (F ++ G) := by
  intro e he
  exact (List.mem_append.mp he).elim (f e) (g e)

theorem covered_prepend {s : Finset Nat} {F : Equations} {e : Eqn}
    (f : Covered s F) (names : ∀ v ∈ e.vars, v ∈ s) : Covered s (e::F) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | later
  · exact names
  · exact f r later

theorem read_world {s : Finset Nat} {F : Equations} (covered : Covered s F) (a : Assignment) :
    (fun v : ↥s => a v) ∈ worlds s F ↔ F.Holds a := by
  constructor
  · intro h e he
    have read : e.vars.map (extend s (fun v : ↥s => a v)) = e.vars.map a :=
      List.map_congr_left fun v hv => by simp [extend,covered e he v hv]
    simpa only [AffineEquation.Holds,read] using (mem_worlds.mp h) e he
  · exact restrict_world covered

private theorem fold_volume {s : Finset Nat} {F : Equations} (scope : Covered s F) (todo kept : Equations)
    (todoScope : Covered s todo) (keptScope : Covered s kept) (live : XORSAT.Satisfiable (todo ++ kept ++ F)) :
    let chosen := todo.foldl (AffineRelativeBasis.step F) kept
    2 ^ chosen.length * (worlds s (chosen ++ F)).card = 2 ^ kept.length * (worlds s (kept ++ F)).card := by
  induction todo generalizing kept with
  | nil => rfl
  | cons e rest ih =>
    have seen : Covered s rest := fun r hr => todoScope r (List.mem_cons_of_mem _ hr)
    have head := todoScope e List.mem_cons_self
    obtain ⟨a,ha⟩ := live
    obtain ⟨⟨tasks,prior⟩,base⟩ := (holds_append ..).mp ha |>.imp (holds_append ..).mp id
    obtain ⟨key,later⟩ := (holds_cons e rest a).mp tasks
    have old := (holds_append ..).mpr (And.intro prior base)
    by_cases known : AffineWidthTwo.implies (kept ++ F,e) = true
    · have narrowed : XORSAT.Satisfiable (rest ++ kept ++ F) :=
        ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨later,prior⟩,base⟩⟩
      simpa only [List.foldl_cons,AffineRelativeBasis.step,known,ite_true] using ih kept seen keptScope narrowed
    · have narrowed : XORSAT.Satisfiable (rest ++ (e::kept) ++ F) :=
        ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨later,(holds_cons ..).mpr ⟨key,prior⟩⟩,base⟩⟩
      have good : XORSAT.Satisfiable (e::(kept ++ F)) := ⟨a,(holds_cons ..).mpr ⟨key,old⟩⟩
      have badSide : XORSAT.Satisfiable (AffineWidthTwo.negate e::(kept ++ F)) := by
        apply (XORSAT.solve_eq_true_iff _).mp
        simpa [AffineWidthTwo.implies] using known
      have half := affine_half (covered_append keptScope scope) head good badSide
      have next := ih (e::kept) seen (covered_prepend keptScope head) narrowed
      simp only [List.foldl_cons,AffineRelativeBasis.step,known,Bool.false_eq_true,ite_false]
      rw [next,List.length_cons,pow_succ,List.cons_append,Nat.mul_assoc,half]

theorem rank_volume {s : Finset Nat} {F D : Equations} (scope : Covered s F) (seen : Covered s D)
    (live : XORSAT.Satisfiable (D ++ F)) :
    2 ^ (AffineRelativeBasis.select F D).length * (worlds s (D ++ F)).card = (worlds s F).card := by
  have same : worlds s (AffineRelativeBasis.select F D ++ F) = worlds s (D ++ F) := by
    ext a
    simp only [mem_worlds,holds_append]
    constructor
    · exact fun ⟨d,f⟩ => ⟨(AffineRelativeBasis.select_exact F D _ f).mp d,f⟩
    · exact fun ⟨d,f⟩ => ⟨(AffineRelativeBasis.select_exact F D _ f).mpr d,f⟩
  have eq := fold_volume scope D [] seen (by simp [Covered]) (by simpa using live)
  change 2 ^ (AffineRelativeBasis.select F D).length * (worlds s (AffineRelativeBasis.select F D ++ F)).card =
    2 ^ ([] : Equations).length * (worlds s ([] ++ F)).card at eq
  simpa only [same,List.nil_append,List.length_nil,pow_zero,one_mul] using eq

theorem bad_eq_worlds (s : Finset Nat) (F : Equations) (c : Row) :
    bad s F c = worlds s (deny c ++ F) := by
  classical
  ext a
  simp [bad,mem_worlds,holds_append,deny_exact,and_comm]

def RankAtLeast (F : Equations) (c : Row) (depth : Nat) : Prop :=
  XORSAT.Satisfiable (deny c ++ F) → depth ≤ (AffineRelativeBasis.select F (deny c)).length

theorem bad_bound {s : Finset Nat} {F : Equations} {c : Row} {k : Nat} (scope : Covered s F)
    (names : Covered s (deny c)) (rank : RankAtLeast F c k) : 2^k * (bad s F c).card ≤ (worlds s F).card := by
  rw [bad_eq_worlds]
  by_cases live : XORSAT.Satisfiable (deny c ++ F)
  · rw [← rank_volume scope names live]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (rank live))
  · have zero : (worlds s (deny c ++ F)).card = 0 := Finset.card_eq_zero.mpr (by
      ext a
      exact ⟨fun h => (live ⟨_,mem_worlds.mp h⟩).elim,fun h => (Finset.notMem_empty _ h).elim⟩)
    simp [zero]

theorem rejected_cons (s : Finset Nat) (F : Equations) (c : Row) (cs : CNF Nat) :
    rejectedWorlds s F (c::cs) = bad s F c ∪ rejectedWorlds s F cs := by
  classical
  ext a
  simp only [AffineClauseVolume.rejected,bad,Finset.mem_union,Finset.mem_filter,CNF.eval_cons,Bool.and_eq_false_iff]
  tauto

private theorem union_capacity {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat}
    (budget : ∀ c ∈ f, m * (bad s F c).card ≤ (worlds s F).card) :
    m * (rejectedWorlds s F f).card ≤ f.length * (worlds s F).card := by
  classical
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    have top := budget c List.mem_cons_self
    have tail := ih (fun d hd => budget d (List.mem_cons_of_mem _ hd))
    rw [rejected_cons,List.length_cons,Nat.succ_mul]
    calc
      _ ≤ m * ((bad s F c).card + (rejectedWorlds s F cs).card) := Nat.mul_le_mul_left _ (Finset.card_union_le ..)
      _ ≤ cs.length * (worlds s F).card + (worlds s F).card := by rw [Nat.mul_add]; omega

private theorem failure_in_tail {s : Finset Nat} {F : Equations} {f : CNF Nat} {c : Row}
    (listed : c ∈ f) : bad s F c ⊆ rejectedWorlds s F f := by
  intro a ha
  obtain ⟨board,fails⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨board,Bool.eq_false_iff.mpr (fun yes => ?_)⟩
  exact Bool.false_ne_true (fails.symm.trans ((CNF.eval_eq_true_iff ..).mp yes c listed))

private theorem capacity_equality {s : Finset Nat} {F : Equations} {f : CNF Nat} {m : Nat} (pos : 0 < m)
    (budget : ∀ c ∈ f, m * (bad s F c).card ≤ (worlds s F).card)
    (tight : m * (rejectedWorlds s F f).card = f.length * (worlds s F).card) :
    (∀ c ∈ f, m * (bad s F c).card = (worlds s F).card) ∧
    f.Pairwise (fun c d => Disjoint (bad s F c) (bad s F d)) := by
  classical
  induction f with
  | nil => simp
  | cons c cs ih =>
    have head := budget c List.mem_cons_self
    have tailBudget (d : Row) (hd : d ∈ cs) := budget d (List.mem_cons_of_mem _ hd)
    have tail := union_capacity tailBudget
    have boundUnion := Nat.mul_le_mul_left m (Finset.card_union_le (bad s F c) (rejectedWorlds s F cs))
    rw [Nat.mul_add] at boundUnion
    rw [rejected_cons,List.length_cons,Nat.succ_mul] at tight
    have headEq : m * (bad s F c).card = (worlds s F).card := by omega
    have tailEq : m * (rejectedWorlds s F cs).card = cs.length * (worlds s F).card := by omega
    obtain ⟨full,known⟩ := ih tailBudget tailEq
    refine ⟨fun d hd => (List.mem_cons.mp hd).elim (fun same => same.symm ▸ headEq) (full d),
      List.pairwise_cons.mpr ⟨?_,known⟩⟩
    have overlap := congrArg (m * ·) (Finset.card_union_add_card_inter (bad s F c) (rejectedWorlds s F cs))
    rw [Nat.mul_add,Nat.mul_add,tight,headEq,tailEq] at overlap
    have absent : (bad s F c ∩ rejectedWorlds s F cs).card = 0 := by
      have gone : m * (bad s F c ∩ rejectedWorlds s F cs).card = 0 := by omega
      exact (Nat.mul_eq_zero.mp gone).resolve_left pos.ne'
    have disjoint := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp absent)
    exact fun d hd => disjoint.mono_right (failure_in_tail hd)

def Entails (F : Equations) (f : CNF Nat) (e : Eqn) : Prop :=
  ∀ a : Assignment, F.Holds a → f.eval a = true → e.Holds a

theorem scope (F : Equations) (f : CNF Nat) (e : Eqn) :
    let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
    Covered s F ∧ (∀ v ∈ e.vars, v ∈ s) ∧ (∀ c ∈ f, Covered s (deny c)) := by
  dsimp only
  have see (r : Eqn) (hr : r ∈ e :: F ++ f.flatMap deny) (v : Nat) (hv : v ∈ r.vars) :
      v ∈ (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset := List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨r,hr,hv⟩)
  exact ⟨fun r hr => see r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)),see e List.mem_cons_self,
    fun c hc r hr => see r (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hr⟩)))⟩

private theorem outside_in_rejected {s : Finset Nat} {F : Equations} {f : CNF Nat} {e : Eqn}
    (entails : Entails F f e) : worlds s (AffineWidthTwo.negate e::F) ⊆ rejectedWorlds s F f := by
  intro a ha
  obtain ⟨no,base⟩ := (holds_cons ..).mp (mem_worlds.mp ha)
  refine Finset.mem_filter.mpr ⟨mem_worlds.mpr base,Bool.eq_false_iff.mpr fun yes => ?_⟩
  exact (AffineWidthTwo.negate_exact ..).mp no (entails _ base yes)

/-- A nonconstant affine consequence of clauses of relative denial rank at least `k+1`
requires at least `2^k` clauses, counting even syntactically present dead clauses. -/
theorem clause_lower {F : Equations} {f : CNF Nat} {e : Eqn} (k : Nat)
    (inside : XORSAT.Satisfiable (e::F)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::F))
    (rank : ∀ c ∈ f, RankAtLeast F c (k+1)) (entails : Entails F f e) : 2^k ≤ f.length := by
  let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
  obtain ⟨board,vars,used⟩ := scope F f e
  let away := worlds s (AffineWidthTwo.negate e::F)
  have both : XORSAT.Satisfiable (AffineWidthTwo.negate (AffineWidthTwo.negate e)::F) := by
    cases e with | mk vs b => cases b <;> exact inside
  have half : 2 * away.card = (worlds s F).card := affine_half board vars outside both
  have positive : 0 < away.card := Finset.card_pos.mpr
    ((nonempty_worlds (covered_prepend (e := AffineWidthTwo.negate e) board vars)).mpr outside)
  have cap := union_capacity (fun c hc => bad_bound board (used c hc) (rank c hc))
  have covers : away.card ≤ (rejectedWorlds s F f).card := Finset.card_le_card (outside_in_rejected entails)
  have le := (Nat.mul_le_mul_left (2^(k+1)) covers).trans cap
  change 2^(k+1) * away.card ≤ f.length * (worlds s F).card at le
  have scaled : (2^k * 2) * away.card ≤ (f.length * 2) * away.card := by
    simpa only [pow_succ,← half,Nat.mul_assoc] using le
  have canceled := Nat.le_of_mul_le_mul_right scaled positive
  omega

theorem tight_cover {F : Equations} {f : CNF Nat} {e : Eqn} (k : Nat)
    (inside : XORSAT.Satisfiable (e::F)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::F))
    (rank : ∀ c ∈ f, RankAtLeast F c (k+1)) (entails : Entails F f e) (count : f.length = 2^k) :
    (∀ a : Assignment, F.Holds a → (e.Holds a ↔ f.eval a = true)) ∧ f.Pairwise (Apart F) := by
  let s := (XORSAT.labels (e :: F ++ f.flatMap deny)).toFinset
  obtain ⟨board,vars,used⟩ := scope F f e
  let away := worlds s (AffineWidthTwo.negate e::F)
  have both : XORSAT.Satisfiable (AffineWidthTwo.negate (AffineWidthTwo.negate e)::F) := by
    cases e with | mk vs b => cases b <;> exact inside
  have half : 2 * away.card = (worlds s F).card := affine_half board vars outside both
  have budget (c : Row) (hc : c ∈ f) := bad_bound board (used c hc) (rank c hc)
  have cap := union_capacity budget
  have subset : away ⊆ rejectedWorlds s F f := outside_in_rejected entails
  have scale : f.length * (worlds s F).card = 2^(k+1) * away.card := by rw [count,← half,pow_succ,Nat.mul_assoc]
  have back : (rejectedWorlds s F f).card ≤ away.card := by
    rw [scale] at cap
    exact Nat.le_of_mul_le_mul_left cap (by positivity)
  have equal := Finset.eq_of_subset_of_card_le subset back
  have exactCount : 2^(k+1) * (rejectedWorlds s F f).card = f.length * (worlds s F).card := by rw [scale,← equal]
  obtain ⟨_,apart⟩ := capacity_equality (by positivity) budget exactCount
  have offIff (a : Assignment) (base : F.Holds a) :
      (fun v : ↥s => a v) ∈ rejectedWorlds s F f ↔ f.eval a = false := by
    have read (c : Row) (hc : c ∈ f) (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ s :=
      used c hc _ (List.mem_map_of_mem hl) l.1 (by simp [AffineClauseLearning.pin,AffineClauseVolume.opposite])
    have agree : f.eval (extend s (fun v : ↥s => a v)) = f.eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
      simp [extend,read c hc (v,b) hl]
    have inWorld : (fun v : ↥s => a v) ∈ worlds s F := (read_world (s := s) board a).mpr base
    simp only [AffineClauseVolume.rejected,Finset.mem_filter,agree,inWorld,true_and]
  refine ⟨fun a base => ⟨fun on => ?_,entails a base⟩,?_⟩
  · by_contra! fails
    have inAway : (fun v : ↥s => a v) ∈ away := equal.symm ▸ (offIff a base).mpr (Bool.eq_false_iff.mpr fails)
    have badSide := (holds_cons ..).mp ((read_world (covered_prepend (e := AffineWidthTwo.negate e) board vars) a).mp inAway)
    exact (AffineWidthTwo.negate_exact ..).mp badSide.1 on
  · apply List.Pairwise.imp_of_mem (l := f) ?_ apart
    intro c d hc hd separate a base rejectsC rejectsD
    have left : (fun v : ↥s => a v) ∈ bad s F c := by
      rw [bad_eq_worlds,read_world (covered_append (used c hc) board),holds_append,deny_exact]
      exact ⟨rejectsC,base⟩
    have right : (fun v : ↥s => a v) ∈ bad s F d := by
      rw [bad_eq_worlds,read_world (covered_append (used d hd) board),holds_append,deny_exact]
      exact ⟨rejectsD,base⟩
    exact Finset.disjoint_left.mp separate left right

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
