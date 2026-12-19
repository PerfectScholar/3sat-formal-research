import ResidualAffineDisjointCover

/-! Exact second-order counting when no affine assignment falsifies three clause occurrences. -/
namespace CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)

abbrev Row := Clause Nat
abbrev Tail := Row × CNF Nat
abbrev Pair := Row × Row

def tails (f : CNF Nat) : List Tail :=
  f.zipIdx.map fun (c,i) => (c,f.drop (i+1))

@[simp] theorem tails_cons (c : Row) (cs : CNF Nat) : tails (c::cs) = (c,cs)::tails cs := by
  simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,
    List.drop_succ_cons,List.drop_zero]
  rfl

def fromHead (p : Tail) : List Pair := p.2.map (p.1, ·)

def pairs (f : CNF Nat) : List Pair := (tails f).flatMap fromHead

@[simp] theorem pairs_cons (c : Row) (cs : CNF Nat) :
    pairs (c::cs) = fromHead (c,cs) ++ pairs cs := by simp [pairs]

def NoTriple (F : Equations) (c d e : Row) : Prop :=
  ∀ a : Assignment, F.Holds a → c.eval a = false → d.eval a = false → e.eval a = false → False

def AtMostTwo (F : Equations) : CNF Nat → Prop
  | [] => True
  | c::cs => cs.Pairwise (NoTriple F c) ∧ AtMostTwo F cs

def clashes (p : Equations × (Row × Pair)) : Bool :=
  XORSAT.solve (deny (p.2.1 ++ p.2.2.1 ++ p.2.2.2) ++ p.1)

private theorem eval_append (a : Assignment) (c d : Row) :
    (c ++ d).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => rfl
  | cons l c ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

theorem clashes_false (F : Equations) (c d e : Row) :
    (!clashes (F,(c,d,e))) = true ↔ NoTriple F c d e := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  have spec : clashes (F,(c,d,e)) = true ↔
      ∃ a : Assignment, (((c.eval a = false ∧ d.eval a = false) ∧ e.eval a = false) ∧ F.Holds a) := by
    rw [clashes,XORSAT.solve_eq_true_iff]
    apply exists_congr
    intro a
    have append : AffineSystem.Holds (deny (c ++ d ++ e) ++ F) a ↔
        (deny (c ++ d ++ e)).Holds a ∧ F.Holds a := by
      simp only [AffineSystem.Holds,List.forall_mem_append]
    rw [append,deny_exact,eval_append,eval_append,Bool.or_eq_false_iff,Bool.or_eq_false_iff]
  exact ⟨fun no a h hc hd he => no (spec.mpr ⟨a,⟨⟨hc,hd⟩,he⟩,h⟩),
    fun no yes => let ⟨a,⟨⟨hc,hd⟩,he⟩,h⟩ := spec.mp yes; no a h hc hd he⟩

theorem pairs_all {R : Row → Row → Prop} (f : CNF Nat) :
    (∀ p ∈ pairs f, R p.1 p.2) ↔ f.Pairwise R := by
  induction f with
  | nil => simp [pairs,tails]
  | cons c cs ih =>
    rw [pairs_cons,List.pairwise_cons,← ih,List.forall_mem_append]
    simp [fromHead]

def free (p : Equations × Tail) : Bool :=
  (pairs p.2.2).all fun de => !clashes (p.1,(p.2.1,de))

def shallow (q : Query) : Bool := (tails q.2).all fun tail => free (q.1,tail)

theorem free_exact (F : Equations) (c : Row) (cs : CNF Nat) :
    free (F,(c,cs)) = true ↔ cs.Pairwise (NoTriple F c) := by
  rw [← pairs_all]
  rw [free,List.all_eq_true]
  constructor
  · rintro h ⟨d,e⟩ mem
    exact (clashes_false F c d e).mp (h (d,e) mem)
  · rintro h ⟨d,e⟩ mem
    exact (clashes_false F c d e).mpr (h (d,e) mem)

theorem shallow_exact (q : Query) : shallow q = true ↔ AtMostTwo q.1 q.2 := by
  obtain ⟨F,f⟩ := q
  induction f with
  | nil => simp [shallow,tails,AtMostTwo]
  | cons c cs ih =>
    simpa only [shallow,tails_cons,List.all_cons,Bool.and_eq_true,AtMostTwo,free_exact] using
      and_congr_right (a := cs.Pairwise (NoTriple F c)) (fun _ => ih)

def singleWeight (q : Query) : Nat := (q.2.map (weight 6 q.1)).sum

def pairWeight (p : Equations × Pair) : Nat := weight 6 p.1 (p.2.1 ++ p.2.2)

def doubleWeight (q : Query) : Nat :=
  ((pairs q.2).map fun de => pairWeight (q.1,de)).sum

private theorem rejected_cons (s : Finset Nat) (F : Equations) (c : Row) (cs : CNF Nat) :
    rejected s F (c::cs) = bad s F c ∪ rejected s F cs := by
  classical
  ext a
  simp only [rejected,bad,Finset.mem_union,Finset.mem_filter,CNF.eval_cons,Bool.and_eq_false_iff]
  tauto

private theorem bad_append (s : Finset Nat) (F : Equations) (c d : Row) :
    bad s F (c ++ d) = bad s F c ∩ bad s F d := by
  classical
  ext a
  simp only [bad,Finset.mem_inter,Finset.mem_filter,eval_append,Bool.or_eq_false_iff]
  tauto

private theorem rejected_member {s : Finset Nat} {F : Equations} {a : Bits s} {cs : CNF Nat} :
    a ∈ rejected s F cs ↔ a ∈ worlds s F ∧ ∃ d ∈ cs, d.eval (extend s a) = false := by
  classical
  induction cs with
  | nil => simp [rejected]
  | cons c cs ih =>
    simp only [rejected_cons,Finset.mem_union,bad,Finset.mem_filter,ih,List.mem_cons]
    constructor
    · rintro (⟨wa,hc⟩ | ⟨wa,d,hd,fail⟩)
      · exact ⟨wa,c,Or.inl rfl,hc⟩
      · exact ⟨wa,d,Or.inr hd,fail⟩
    · rintro ⟨wa,d,hd,fail⟩
      rcases hd with rfl | hd
      · exact Or.inl ⟨wa,fail⟩
      · exact Or.inr ⟨wa,d,hd,fail⟩

private theorem head_exact {s : Finset Nat} {F : Equations} {c : Row} {cs : CNF Nat}
    (scope : Covered s F) (cSeen : ∀ l ∈ c, l.1 ∈ s) (cSmall : c.length ≤ 3)
    (uses : ∀ d ∈ cs, ∀ l ∈ d, l.1 ∈ s) (small : ∀ d ∈ cs, d.length ≤ 3)
    (apart : cs.Pairwise (NoTriple F c)) :
    ((fromHead (c,cs)).map fun de => pairWeight (F,de)).sum * (worlds s F).card =
      64 * (bad s F c ∩ rejected s F cs).card := by
  classical
  induction cs with
  | nil => simp [fromHead,rejected]
  | cons d ds ih =>
    obtain ⟨edges,tail⟩ := List.pairwise_cons.mp apart
    have here := weight_exact s 6 F (c ++ d) scope
      (by intro l hl; exact (List.mem_append.mp hl).elim (cSeen l) (uses d List.mem_cons_self l))
      (by rw [List.length_append]; have := small d List.mem_cons_self; omega)
    have rest := ih (fun e he => uses e (List.mem_cons_of_mem _ he))
      (fun e he => small e (List.mem_cons_of_mem _ he)) tail
    have apartParts : Disjoint (bad s F c ∩ bad s F d) (bad s F c ∩ rejected s F ds) := by
      apply Finset.disjoint_left.mpr
      intro a hab har
      obtain ⟨wc,hc⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hab).1
      have hd := (Finset.mem_filter.mp (Finset.mem_inter.mp hab).2).2
      obtain ⟨_,e,he,fail⟩ := rejected_member.mp (Finset.mem_inter.mp har).2
      exact edges e he (extend s a) (mem_worlds.mp wc) hc hd fail
    change (weight 6 F (c ++ d) + ((fromHead (c,ds)).map fun de => pairWeight (F,de)).sum) *
      (worlds s F).card = _
    change weight 6 F (c ++ d) * (worlds s F).card = 64 * (bad s F (c ++ d)).card at here
    rw [Nat.add_mul,here,rest,bad_append,rejected_cons,Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint apartParts,Nat.mul_add]

theorem coverage_exact {s : Finset Nat} {F : Equations} {f : CNF Nat}
    (scope : Covered s F) (uses : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ s)
    (small : ∀ c ∈ f, c.length ≤ 3) (sh : AtMostTwo F f) :
    singleWeight (F,f) * (worlds s F).card =
      doubleWeight (F,f) * (worlds s F).card + 64 * (rejected s F f).card := by
  classical
  induction f with
  | nil => simp [singleWeight,doubleWeight,pairs,tails,rejected]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := sh
    have keep (d) (hd : d ∈ cs) := uses d (List.mem_cons_of_mem _ hd)
    have short (d) (hd : d ∈ cs) := small d (List.mem_cons_of_mem _ hd)
    have here := weight_exact s 6 F c scope (uses c List.mem_cons_self) (by have := small c List.mem_cons_self; omega)
    have overlap := head_exact scope (uses c List.mem_cons_self) (small c List.mem_cons_self) keep short head
    have rest := ih keep short tail
    have cards := Finset.card_union_add_card_inter (bad s F c) (rejected s F cs)
    change weight 6 F c * (worlds s F).card = 64 * (bad s F c).card at here
    change (weight 6 F c + singleWeight (F,cs)) * (worlds s F).card = _
    have split : doubleWeight (F,c::cs) =
        ((fromHead (c,cs)).map fun de => pairWeight (F,de)).sum + doubleWeight (F,cs) := by
      simp [doubleWeight,List.map_append,List.sum_append]
    rw [split,Nat.add_mul,Nat.add_mul,here,rest,overlap,rejected_cons]
    omega

theorem coverage_decides (q : Query) (live : XORSAT.Satisfiable q.1)
    (small : ∀ c ∈ q.2, c.length ≤ 3) (sh : AtMostTwo q.1 q.2) :
    singleWeight q < 64 + doubleWeight q ↔ AffineClauseVolume.Satisfiable q := by
  let w := (worlds (scopeOf q) q.1).card
  have positive : 0 < w := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr live)
  have covered := coverage_exact (eqnsScope q) (cnfScope q) small sh
  change singleWeight q * w = doubleWeight q * w + 64 * (rejected (scopeOf q) q.1 q.2).card at covered
  rw [← rejected_lt_worlds]
  constructor
  · intro lt
    have h := Nat.mul_lt_mul_of_pos_right lt positive
    rw [covered,Nat.add_mul] at h
    change (rejected (scopeOf q) q.1 q.2).card < w
    omega
  · intro lt
    have h : singleWeight q * w < (64 + doubleWeight q) * w := by
      rw [covered,Nat.add_mul]
      change (rejected (scopeOf q) q.1 q.2).card < w at lt
      omega
    exact Nat.lt_of_mul_lt_mul_right h

private theorem one_hit {F : Equations} {c : Row} {cs : CNF Nat} {a : Assignment}
    (model : F.Holds a) (hc : c.eval a = false) (sh : cs.Pairwise (NoTriple F c)) :
    (cs.filter fun d => !d.eval a).length ≤ 1 := by
  induction cs with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨edges,tail⟩ := List.pairwise_cons.mp sh
    cases hd : d.eval a
    · have empty : (ds.filter fun e => !e.eval a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he no
        rw [Bool.not_eq_true'] at no
        exact edges e he a model hc hd no
      simp [hd,empty]
    · simpa [hd] using ih tail

theorem hit_bound {F : Equations} {f : CNF Nat} {a : Assignment}
    (model : F.Holds a) (sh : AtMostTwo F f) : (f.filter fun c => !c.eval a).length ≤ 2 := by
  induction f with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := sh
    cases hc : c.eval a
    · have := one_hit model hc head
      simp [hc]
      omega
    · simpa [hc] using ih tail

private theorem incidence_exact {s : Finset Nat} {F : Equations} {f : CNF Nat}
    (scope : Covered s F) (uses : ∀ c ∈ f, ∀ l ∈ c, l.1 ∈ s) (small : ∀ c ∈ f, c.length ≤ 3) :
    totalWeight (F,f) * (worlds s F).card =
      8 * ∑ a ∈ worlds s F, (f.filter fun c => !c.eval (extend s a)).length := by
  classical
  induction f with
  | nil => simp [totalWeight]
  | cons c cs ih =>
    have here := weight_exact s 3 F c scope (uses c List.mem_cons_self) (small c List.mem_cons_self)
    have rest := ih (fun d hd => uses d (List.mem_cons_of_mem _ hd)) (fun d hd => small d (List.mem_cons_of_mem _ hd))
    have head : (bad s F c).card = ∑ a ∈ worlds s F, (if c.eval (extend s a) = false then 1 else 0) := by
      rw [bad,Finset.card_eq_sum_ones,Finset.sum_filter]
    change weight 3 F c * (worlds s F).card = 8 * (bad s F c).card at here
    change (weight 3 F c + totalWeight (F,cs)) * (worlds s F).card = _
    rw [Nat.add_mul,here,rest,head,← Nat.mul_add,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    cases h : c.eval (extend s a) <;> simp [h,Nat.add_comm]

theorem two_hit_mass_le (q : Query) (live : XORSAT.Satisfiable q.1)
    (small : ∀ c ∈ q.2, c.length ≤ 3) (sh : AtMostTwo q.1 q.2) : totalWeight q ≤ 16 := by
  classical
  let s := scopeOf q
  let w := worlds s q.1
  have incidence := incidence_exact (eqnsScope q) (cnfScope q) small
  change totalWeight q * w.card = 8 * ∑ a ∈ w, (q.2.filter fun c => !c.eval (extend s a)).length at incidence
  have pointwise : (∑ a ∈ w, (q.2.filter fun c => !c.eval (extend s a)).length) ≤ 2 * w.card := by
    have h : (∑ a ∈ w, (q.2.filter fun c => !c.eval (extend s a)).length) ≤ ∑ _a ∈ w, 2 :=
      Finset.sum_le_sum fun a ha => hit_bound (mem_worlds.mp ha) sh
    simpa [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm] using h
  have scaled : totalWeight q * w.card ≤ 16 * w.card := by
    rw [incidence]
    omega
  have positive : 0 < w.card := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr live)
  exact Nat.le_of_mul_le_mul_right scaled positive

theorem nonempty_denials_le (q : Query) (live : XORSAT.Satisfiable q.1)
    (small : ∀ c ∈ q.2, c.length ≤ 3) (sh : AtMostTwo q.1 q.2) :
    (q.2.filter fun c => weight 3 q.1 c != 0).length ≤ 16 := by
  have total := two_hit_mass_le q live small sh
  have charge (f : CNF Nat) :
      (f.filter fun c => weight 3 q.1 c != 0).length ≤ (f.map (weight 3 q.1)).sum := by
    induction f with
    | nil => simp
    | cons c cs ih =>
      by_cases zero : weight 3 q.1 c = 0
      · simpa [zero] using ih
      · simp [zero]
        omega
  exact (charge q.2).trans total

def solve (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if fits q && shallow q then some (decide (singleWeight q < 64 + doubleWeight q)) else none
  else some false

theorem solve_exact {q : Query} {b : Bool} (has : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  unfold solve at has
  split at has
  · rename_i live
    split at has
    · rename_i guard
      obtain ⟨width,sh⟩ := Bool.and_eq_true_iff.mp guard
      rw [← Option.some.inj has,decide_eq_true_eq]
      exact coverage_decides q ((XORSAT.solve_eq_true_iff _).mp live)
        (by simpa [fits,List.all_eq_true] using width) ((shallow_exact q).mp sh)
    · cases has
  · rename_i dead
    obtain rfl := (Option.some.inj has).symm
    simp only [Bool.false_eq_true, false_iff]
    exact fun ⟨a,model,_⟩ => dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,model⟩)

end CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.coverage_exact
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.solve_exact
#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.BoundedOverlap.nonempty_denials_le
