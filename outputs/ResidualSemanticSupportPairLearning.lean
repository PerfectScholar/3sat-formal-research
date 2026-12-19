import ResidualSemanticSupportBinaryQuotient
import ResidualPhaseBinaryAffine

/-! Learn the binary consequences of two clauses in one shared binary background. -/
namespace CanonicalResidual.SemanticSupport.PairLearning

open Cslib.Logic.PL SignedSaturation ProjectionWidth
open BinaryAffine (Lit binaryCore boundary summary blocked setup pins_miss binaryCore_width)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open Unate (flip)

def pairTest (table : CNF Nat) (p q r : Clause Nat) : Bool :=
  p.all fun l => q.all fun m => blocked table (l :: m :: r.map flip)

theorem pairTest_exact {base : CNF Nat} (width : ∀ row ∈ base, row.length ≤ 2)
    {names : List Lit} {p q r : Clause Nat} (hp : ∀ l ∈ p, flip l ∈ names)
    (hq : ∀ m ∈ q, flip m ∈ names) (hr : r ⊆ names) :
    pairTest (summary base names) p q r = true ↔
      ∀ a : Nat → Bool, base.eval a = true → p.eval a = true → q.eval a = true → r.eval a = true := by
  have character (l : Lit) (hl : l ∈ p) (m : Lit) (hm : m ∈ q) :=
    BinaryAffine.summary_blocks_iff width (names := names) (pins := l :: m :: r.map flip) (by
      intro k seen
      rcases List.mem_cons.mp seen with rfl | later
      · exact hp _ hl
      rcases List.mem_cons.mp later with rfl | target
      · exact hq _ hm
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp target
      rw [BinaryAffine.flip_involutive]
      exact hr ht)
  rw [pairTest,List.all_eq_true]
  simp only [List.all_eq_true]
  constructor
  · intro check a core pa qa
    cases value : r.eval a with
    | true => rfl
    | false =>
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp pa
      obtain ⟨m,hm,also⟩ := (Clause.eval_eq_true_iff ..).mp qa
      exact ((character l hl m hm).mp (check l hl m hm) ⟨a,core,fun k hk =>
        (List.mem_cons.mp hk).elim (fun eq => eq.symm ▸ yes) (fun later =>
          (List.mem_cons.mp later).elim (fun eq => eq.symm ▸ also) ((pins_miss r a).mpr value k))⟩).elim
  · intro valid l hl m hm
    apply (character l hl m hm).mpr
    rintro ⟨a,core,fit⟩
    have pa := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,fit _ List.mem_cons_self⟩
    have qa := (Clause.eval_eq_true_iff ..).mpr
      ⟨m,hm,fit _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have no := (pins_miss r a).mp (fun k hk => fit k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)))
    exact Bool.false_ne_true (no.symm.trans (valid a core pa qa))

def useful (ctx : CNF Nat × CNF Nat) (r : Clause Nat) : Bool :=
  !blocked ctx.2 (r.map flip) && ctx.1.any fun p => ctx.1.any fun q => pairTest ctx.2 p q r

def fresh (f : CNF Nat) : CNF Nat := (shortWords (boundary f) 2).dedup.filter (useful (setup f))

theorem fresh_exact {f : CNF Nat} {r : Clause Nat} : r ∈ fresh f ↔
    r.length ≤ 2 ∧ r ⊆ boundary f ∧
    (∃ a, (binaryCore f).eval a = true ∧ r.eval a = false) ∧
    ∃ p ∈ f, ∃ q ∈ f, ∀ a : Nat → Bool,
      (binaryCore f).eval a = true → p.eval a = true → q.eval a = true → r.eval a = true := by
  have scope (p : Clause Nat) (hp : p ∈ f) (l : Lit) (hl : l ∈ p) : flip l ∈ boundary f := by
    apply signedNames_mem.mpr
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨p,hp,l.2,hl⟩)
  have novelty (target : r ⊆ boundary f) : (!blocked (summary (binaryCore f) (boundary f)) (r.map flip)) = true ↔
      ∃ a, (binaryCore f).eval a = true ∧ r.eval a = false := by
    have located (l : Lit) (hl : l ∈ r.map flip) : flip l ∈ boundary f := by
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      rw [BinaryAffine.flip_involutive]
      exact target hm
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr (BinaryAffine.summary_blocks_iff (binaryCore_width f) located)).trans
      (not_not.trans (exists_congr fun a => and_congr_right' (pins_miss r a)))
  simp only [fresh,List.mem_filter,List.mem_dedup,mem_shortWords,useful,setup,Bool.and_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨⟨small,target⟩,novel,p,hp,q,hq,check⟩
    exact ⟨small,target,(novelty target).mp novel,p,hp,q,hq,
      (pairTest_exact (binaryCore_width f) (scope p hp) (scope q hq) target).mp check⟩
  · rintro ⟨small,target,novel,p,hp,q,hq,valid⟩
    exact ⟨⟨small,target⟩,(novelty target).mpr novel,p,hp,q,hq,
      (pairTest_exact (binaryCore_width f) (scope p hp) (scope q hq) target).mpr valid⟩

theorem append_exact (f : CNF Nat) (a : Nat → Bool) :
    (f ++ fresh f : CNF Nat).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun holds => ⟨holds,(CNF.eval_eq_true_iff ..).mpr fun r used => ?_⟩⟩
  have each := (CNF.eval_eq_true_iff ..).mp holds
  have core : (binaryCore f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun row hr => each row (List.mem_filter.mp hr).1)
  obtain ⟨_,_,_,p,hp,q,hq,valid⟩ := fresh_exact.mp used
  exact valid a core (each p hp) (each q hq)

private theorem fresh_disjoint {f : CNF Nat} {r : Clause Nat} (freshRow : r ∈ fresh f) : r ∉ f := by
  intro old
  obtain ⟨small,_,⟨a,core,miss⟩,_⟩ := fresh_exact.mp freshRow
  have inCore : r ∈ binaryCore f := List.mem_filter.mpr ⟨old,decide_eq_true small⟩
  exact Bool.false_ne_true (miss.symm.trans ((CNF.eval_eq_true_iff ..).mp core r inCore))

private theorem append_names (f : CNF Nat) : (f ++ fresh f : CNF Nat).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,hl⟩
  · have listed := (fresh_exact.mp new).2.1 hl
    exact CNF.mem_distinctVars.mp (signedNames_mem.mp listed)

private theorem append_width {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ f ++ fresh f, r.length ≤ w := fun r hr =>
  (List.mem_append.mp hr).elim (width r) (fun h => (fresh_exact.mp h).1.trans two)

theorem append_short_bound {f g extra : CNF Nat} (h : StateBound f g ∧ g.Nodup)
    (inScope : (g ++ extra : CNF Nat).vars ⊆ g.vars) (narrow : ∀ r ∈ extra, r.length ≤ 2)
    (freshRows : ∀ r ∈ extra, r ∉ g) (distinct : extra.Nodup) :
    StateBound f (g ++ extra) ∧ (g ++ extra : CNF Nat).Nodup := by
  have names : (g ++ extra : CNF Nat).vars ⊆ f.vars := fun _ seen => h.1.names (inScope seen)
  have wideEq : wideRows (g ++ extra) = wideRows g := by
    have nil : wideRows extra = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r hr => by
      obtain ⟨new,wide⟩ := List.mem_filter.mp hr
      exact (Nat.not_lt_of_ge (narrow r new)) (of_decide_eq_true wide))
    have split : wideRows (g ++ extra) = wideRows g ++ wideRows extra := List.filter_append _ _
    rw [split,nil,List.append_nil]
  have wide := (congrArg List.length wideEq).le.trans h.1.wide
  have unique : (g ++ extra : CNF Nat).Nodup := by
    refine List.nodup_append.mpr ⟨h.2,distinct,?_⟩
    intro r old s new equal
    subst s
    exact freshRows r new old
  refine ⟨⟨names,wide,canonical_rows names wide unique,?_⟩,unique⟩
  intro r hr
  exact (List.mem_append.mp hr).elim (h.1.width r) (fun new => (narrow r new).trans (by omega))

private theorem append_bound {f g : CNF Nat} (h : StateBound f g ∧ g.Nodup) :
    StateBound f (g ++ fresh g) ∧ (g ++ fresh g : CNF Nat).Nodup :=
  append_short_bound h (append_names g) (fun _ hr => (fresh_exact.mp hr).1)
    (fun _ hr => fresh_disjoint hr) ((List.nodup_dedup _).filter _)

theorem append_short_rank {B : Nat} {f extra : CNF Nat} (inScope : (f ++ extra : CNF Nat).vars ⊆ f.vars)
    (budget : (f ++ extra).length ≤ B) (changed : f ++ extra ≠ f) :
    SignedLearning.rank B (f ++ extra) < SignedLearning.rank B f := by
  have larger : f.length < (f ++ extra).length := by
    rw [List.length_append]
    have nonempty : extra ≠ [] := fun eq => changed (by simp [eq])
    have := List.length_pos_iff.mpr nonempty
    omega
  have count := Nat.mul_le_mul_left (B+1) (vars_bound inScope)
  unfold SignedLearning.rank
  omega

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  let old := BinaryQuotient.advance k f
  if old == f then f ++ fresh f else old

theorem advance_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g ∧ g.Nodup) :
    StateBound f (advance k g) ∧ (advance k g).Nodup := by
  unfold advance
  dsimp only
  split
  · exact append_bound h
  · exact BinaryQuotient.advance_bound k h

theorem advance_rank {k B : Nat} {f : CNF Nat} (inside : (advance k f).length ≤ B)
    (changed : advance k f ≠ f) : SignedLearning.rank B (advance k f) < SignedLearning.rank B f := by
  by_cases idle : BinaryQuotient.advance k f = f
  · simp only [advance,beq_iff_eq,idle,ite_true] at inside changed ⊢
    exact append_short_rank (append_names f) inside changed
  · simp only [advance,beq_iff_eq,idle,ite_false] at inside changed ⊢
    exact BinaryQuotient.advance_rank inside changed

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · exact exists_congr (append_exact f)
  · exact BinaryQuotient.advance_sat k f

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ advance k f, r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact append_width two width
  · exact BinaryQuotient.advance_width k two width

theorem fixed_characterization (k : Nat) (f : CNF Nat) :
    advance k f = f ↔ BinaryQuotient.advance k f = f ∧ fresh f = [] := by
  by_cases idle : BinaryQuotient.advance k f = f
  · simp only [advance,beq_iff_eq,idle,ite_true,true_and]
    refine ⟨fun same => List.length_eq_zero_iff.mp ?_,fun eq => by simp [eq]⟩
    have length := congrArg List.length same
    rw [List.length_append] at length
    omega
  · simp [advance,idle]

theorem binary_core_sat {f : CNF Nat} (has : f.Satisfiable) : (binaryCore f).Satisfiable := by
  obtain ⟨a,model⟩ := has
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)⟩

theorem sat_of_at_most_two_wide {f : CNF Nat} (done : fresh f = []) (count : (wideRows f).length ≤ 2) :
    (binaryCore f).Satisfiable ↔ f.Satisfiable := by
  refine ⟨fun core => ?_,binary_core_sat⟩
  have inF {r : Clause Nat} (hr : r ∈ wideRows f) : r ∈ f := (List.mem_filter.mp hr).1
  have wide {r : Clause Nat} (hr : r ∈ f) (large : ¬ r.length ≤ 2) : r ∈ wideRows f :=
    List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge large)⟩
  have pair (p q : Clause Nat) (hp : p ∈ f) (hq : q ∈ f)
      (covered : ∀ r ∈ wideRows f, r = p ∨ r = q) : f.Satisfiable := by
    by_contra unsat
    obtain ⟨a,model⟩ := core
    have impossible (x : Nat → Bool) (back : (binaryCore f).eval x = true)
        (left : p.eval x = true) (right : q.eval x = true) : Clause.eval x ([] : Clause Nat) = true := by
      apply (unsat ⟨x,?_⟩).elim
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      by_cases short : r.length ≤ 2
      · exact (CNF.eval_eq_true_iff ..).mp back r (List.mem_filter.mpr ⟨hr,decide_eq_true short⟩)
      · exact (covered r (wide hr short)).elim (fun eq => eq ▸ left) (fun eq => eq ▸ right)
    have cut : ([] : Clause Nat) ∈ fresh f := fresh_exact.mpr
      ⟨by simp,List.nil_subset _,⟨a,model,rfl⟩,p,hp,q,hq,impossible⟩
    rw [done] at cut
    exact List.not_mem_nil cut
  cases rows : wideRows f with
  | nil =>
    obtain ⟨a,model⟩ := core
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    have narrow : r.length ≤ 2 := by
      by_contra large
      have occurs := wide hr large
      rw [rows] at occurs
      exact List.not_mem_nil occurs
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨hr,decide_eq_true narrow⟩)
  | cons p rest =>
    have hp : p ∈ f := inF (rows.symm ▸ List.mem_cons_self)
    cases rest with
    | nil => exact pair p p hp hp (fun r hr => Or.inl (List.mem_singleton.mp (rows ▸ hr)))
    | cons q tail =>
      have only : tail = [] := by
        rw [rows] at count
        simp only [List.length_cons] at count
        exact List.length_eq_zero_iff.mp (by omega)
      subst tail
      have hq : q ∈ f := inF (rows.symm ▸ (by simp : q ∈ [p,q]))
      exact pair p q hp hq (fun r hr => by simpa using (rows ▸ hr : r ∈ [p,q]))

def saturate (k : Nat) (f : CNF Nat) : CNF Nat :=
  (advance k)^[SignedLearning.fuel f] (SignedLearning.initial k f)

theorem iterate_bound (k n : Nat) (f : CNF Nat) :
    let g := (advance k)^[n] (SignedLearning.initial k f)
    StateBound f g ∧ g.Nodup := by
  induction n with
  | zero => exact SignedLearning.initial_bound k f
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using advance_bound k ih

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f :=
  SignedLearning.stable_with (advance k) (fun h => advance_bound k h) (fun h => advance_rank h)
    (SignedLearning.fuel f) (SignedLearning.initial_bound k f) (SignedLearning.initial_rank k f)

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero => exact (PairComponents.Barrier.dedup_sat _).trans ((FloodClosure.saturate_sat k _).trans
      (PairComponents.Barrier.dedup_sat f))
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero =>
    exact fun r hr => FloodClosure.saturate_width k
      (fun q hq => width q (List.mem_dedup.mp hq)) r (List.mem_dedup.mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k two ih

end CanonicalResidual.SemanticSupport.PairLearning
