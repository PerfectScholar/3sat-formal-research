import ResidualAffineClauseVolume

/-! A disjoint family of excluded affine regions admits an exact global coverage test. -/
namespace CanonicalResidual.PhaseJoin.AffineClauseVolume

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)

def deny (c : Clause Nat) : Equations := c.map fun l => pin (opposite l)

theorem literal_false (l : Literal Nat) (a : Assignment) : Literal.eval a l = false ↔ a l.1 = !l.2 := by
  cases h : a l.1 <;> cases b : l.2 <;> simp [Literal.eval,h,b]

theorem deny_exact (c : Clause Nat) (a : Assignment) : (deny c).Holds a ↔ c.eval a = false := by
  induction c with
  | nil => simp [deny,AffineSystem.Holds]
  | cons l rest ih =>
    rw [Clause.eval_cons,Bool.or_eq_false_iff,← ih,literal_false]
    change AffineSystem.Holds (pin (opposite l)::deny rest) a ↔ _
    rw [cons_holds]
    rfl

def compatibleDenials (p : Equations × (Clause Nat × Clause Nat)) : Bool :=
  XORSAT.solve (deny p.2.1 ++ deny p.2.2 ++ p.1)

def Apart (F : Equations) (c d : Clause Nat) : Prop :=
  ∀ a : Assignment, F.Holds a → c.eval a = false → d.eval a = false → False

theorem compatible_false (F : Equations) (c d : Clause Nat) :
    (!compatibleDenials (F,(c,d))) = true ↔ Apart F c d := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  have spec : compatibleDenials (F,(c,d)) = true ↔
      ∃ a : Assignment, (c.eval a = false ∧ d.eval a = false) ∧ F.Holds a := by
    simp only [compatibleDenials,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,
      List.forall_mem_append,← deny_exact]
  exact ⟨fun hn a m hc hd => hn (spec.mpr ⟨a,⟨hc,hd⟩,m⟩),fun ha yes =>
    let ⟨a,⟨hc,hd⟩,m⟩ := spec.mp yes; ha a m hc hd⟩

def againstTail (p : Query × (Clause Nat × Nat)) : Bool :=
  (p.1.2.drop (p.2.2+1)).all fun d => !compatibleDenials (p.1.1,(p.2.1,d))

def partitioned (q : Query) : Bool := q.2.zipIdx.all fun i => againstTail (q,i)

private theorem partitioned_cons (F : Equations) (c : Clause Nat) (cs : CNF Nat) :
    partitioned (F,c::cs) = ((cs.all fun d => !compatibleDenials (F,(c,d))) && partitioned (F,cs)) := by
  simp only [partitioned,List.zipIdx_cons',List.all_cons,List.all_map,againstTail,
    List.drop_succ_cons,List.drop_zero]
  congr 1

theorem partitioned_exact (q : Query) : partitioned q = true ↔ q.2.Pairwise (Apart q.1) := by
  obtain ⟨F,f⟩ := q
  induction f with
  | nil => simp [partitioned]
  | cons c cs ih =>
    rw [partitioned_cons,Bool.and_eq_true,ih,List.pairwise_cons]
    simp only [List.all_eq_true,compatible_false]

def totalWeight (q : Query) : Nat := (q.2.map (weight 3 q.1)).sum

noncomputable def rejected (s : Finset Nat) (F : Equations) (f : CNF Nat) : Finset (Bits s) :=
  (worlds s F).filter fun a => f.eval (extend s a) = false

theorem total_exact {s : Finset Nat} {F : Equations} {f : CNF Nat} (scope : Covered s F)
    (uses : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ s) (small : ∀ c ∈ f, c.length ≤ 3) (apart : f.Pairwise (Apart F)) :
    totalWeight (F,f) * (worlds s F).card = 8 * (rejected s F f).card := by
  classical
  induction f with
  | nil => simp [totalWeight,rejected]
  | cons c cs ih =>
    obtain ⟨edges,tail⟩ := List.pairwise_cons.mp apart
    have H : Disjoint (bad s F c) (rejected s F cs) := by
      apply Finset.disjoint_left.mpr
      intro a x y
      have ⟨inWorld,mc⟩ := Finset.mem_filter.mp x
      have falseHere := (Finset.mem_filter.mp y).2
      obtain ⟨d,hd,md⟩ : ∃ d ∈ cs, d.eval (extend s a) = false := by
        have fail : ¬ CNF.eval (extend s a) cs = true := by simp [falseHere]
        rw [CNF.eval_eq_true_iff] at fail
        by_contra absent
        apply fail
        intro d hd
        by_contra h
        exact absent ⟨d,hd,Bool.eq_false_iff.mpr h⟩
      exact edges d hd (extend s a) (mem_worlds.mp inWorld) mc md
    have pieces : rejected s F (c::cs) = bad s F c ∪ rejected s F cs := by
      ext a
      simp only [rejected,bad,Finset.mem_union,Finset.mem_filter,CNF.eval_cons,Bool.and_eq_false_iff]
      tauto
    have this := weight_exact s 3 F c scope (uses c List.mem_cons_self) (small c List.mem_cons_self)
    have rest := ih (fun d hd => uses d (List.mem_cons_of_mem _ hd)) (fun d hd => small d (List.mem_cons_of_mem _ hd)) tail
    change weight 3 F c * (worlds s F).card = 8 * (bad s F c).card at this
    change ((weight 3 F c) + totalWeight (F,cs)) * (worlds s F).card = _
    rw [pieces,Finset.card_union_of_disjoint H,Nat.add_mul,this,rest,Nat.mul_add]

def scopeOf (q : Query) : Finset Nat := (XORSAT.labels q.1 ++ q.2.vars).toFinset

theorem eqnsScope (q : Query) : Covered (scopeOf q) q.1 := by
  intro e he v hv
  exact List.mem_toFinset.mpr (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))

theorem cnfScope (q : Query) (c : Clause Nat) (hc : c ∈ q.2) (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ scopeOf q := by
  exact List.mem_toFinset.mpr (List.mem_append_right _ (CNF.mem_vars.mpr ⟨c,hc,l.2,by simpa only [Prod.eta] using hl⟩))

def Satisfiable (q : Query) : Prop := ∃ a : Assignment, q.1.Holds a ∧ q.2.eval a = true

theorem rejected_lt_worlds (q : Query) :
    (rejected (scopeOf q) q.1 q.2).card < (worlds (scopeOf q) q.1).card ↔ Satisfiable q := by
  classical
  let s := scopeOf q
  let good := (worlds s q.1).filter fun b => q.2.eval (extend s b) = true
  have cardinal : (rejected s q.1 q.2).card + good.card = (worlds s q.1).card := by
    simpa only [rejected,good,Bool.not_eq_false] using
      (worlds s q.1).card_filter_add_card_filter_not (fun a => q.2.eval (extend s a) = false)
  have has : good.Nonempty ↔ Satisfiable q := by
    constructor
    · rintro ⟨a,ha⟩
      have parts := Finset.mem_filter.mp ha
      exact ⟨extend s a,mem_worlds.mp parts.1,parts.2⟩
    · rintro ⟨a,model,yes⟩
      refine ⟨fun v : ↥s => a v,Finset.mem_filter.mpr ⟨restrict_world (eqnsScope q) model,?_⟩⟩
      have equal : q.2.eval (extend s (fun v : ↥s => a v)) = q.2.eval a := by
        apply CNF.eval_congr
        intro v hv
        have hv' : v ∈ s := List.mem_toFinset.mpr (List.mem_append_right _ hv)
        simp [extend,hv']
      exact equal.trans yes
  rw [← has,← Finset.card_pos]
  dsimp only [s] at cardinal
  omega

theorem total_decides (q : Query) (live : XORSAT.Satisfiable q.1)
    (small : ∀ c ∈ q.2, c.length ≤ 3) (apart : q.2.Pairwise (Apart q.1)) :
    totalWeight q < 8 ↔ Satisfiable q := by
  classical
  let s := scopeOf q
  rw [← rejected_lt_worlds]
  change _ ↔ (rejected s q.1 q.2).card < (worlds s q.1).card
  have eqTotal := total_exact (eqnsScope q) (cnfScope q) small apart
  have positive : 0 < (worlds s q.1).card := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr live)
  change totalWeight q * (worlds s q.1).card = 8 * (rejected s q.1 q.2).card at eqTotal
  constructor
  · intro low
    have less := Nat.mul_lt_mul_of_pos_right low positive
    rw [eqTotal] at less
    omega
  · intro someGood
    have less : 8 * (rejected s q.1 q.2).card < 8 * (worlds s q.1).card := by omega
    rw [← eqTotal] at less
    exact Nat.lt_of_mul_lt_mul_right less

theorem nonempty_denials_le (q : Query) (live : XORSAT.Satisfiable q.1)
    (small : ∀ c ∈ q.2, c.length ≤ 3) (apart : q.2.Pairwise (Apart q.1)) :
    (q.2.filter fun c => weight 3 q.1 c != 0).length ≤ 8 := by
  classical
  have eqTotal := total_exact (eqnsScope q) (cnfScope q) small apart
  have positive := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr live)
  have subset : rejected (scopeOf q) q.1 q.2 ⊆ worlds (scopeOf q) q.1 := Finset.filter_subset _ _
  have le := Nat.mul_le_mul_left 8 (Finset.card_le_card subset)
  rw [← eqTotal] at le
  have total := Nat.le_of_mul_le_mul_right le positive
  have charge (f : CNF Nat) : (f.filter fun c => weight 3 q.1 c != 0).length ≤ (f.map (weight 3 q.1)).sum := by
    induction f with
    | nil => simp
    | cons c cs ih =>
      by_cases zero : weight 3 q.1 c = 0
      · simpa [zero] using ih
      · simp [zero]
        omega
  exact (charge q.2).trans total

def fits (q : Query) : Bool := q.2.all fun c => decide (c.length ≤ 3)

def solve (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if fits q && partitioned q then some (decide (totalWeight q < 8)) else none
  else some false

theorem solve_exact {q : Query} {b : Bool} (has : solve q = some b) : b = true ↔ Satisfiable q := by
  unfold solve at has
  split at has
  · rename_i live
    split at has
    · rename_i guard
      obtain ⟨width, apart⟩ := Bool.and_eq_true_iff.mp guard
      have widthHere : ∀ c ∈ q.2, c.length ≤ 3 := by simpa [fits,List.all_eq_true] using width
      have bb := (Option.some.inj has).symm
      rw [bb,decide_eq_true_eq]
      exact total_decides q ((XORSAT.solve_eq_true_iff _).mp live) widthHere ((partitioned_exact q).mp apart)
    · cases has
  · rename_i no
    obtain rfl := (Option.some.inj has).symm
    constructor
    · intro h; cases h
    · rintro ⟨a,model,_⟩
      exact (no ((XORSAT.solve_eq_true_iff _).mpr ⟨a,model⟩)).elim

end CanonicalResidual.PhaseJoin.AffineClauseVolume

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.total_decides
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.nonempty_denials_le
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.solve_exact
