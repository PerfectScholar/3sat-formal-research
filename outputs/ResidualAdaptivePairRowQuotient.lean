import ResidualTwoPortPinnedBinaryCoverNative
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000
attribute [local irreducible] Peel.code

def key (l : Literal Nat) : Nat := 2*l.1 + l.2.toNat

def ordered (x y : Literal Nat) : Bool := decide (key x ≤ key y)

def sorted (r : Clause') : Clause' := r.insertionSort fun a b => key a ≤ key b

def flip (r : Clause') : Clause' := r.map fun l => l.negate

def vote (p : Literal Nat × Literal Nat) : Option Bool :=
  if key p.1 = key p.2 then none else some (decide (key p.1 < key p.2))

def rank (r s : Clause') : Option Bool := (r.zip s).findSome? vote

def choose (r s : Clause') : Clause' := if (rank r s).getD true then r else s

def canonical (r : Clause') : Clause' := choose (sorted r) (sorted (flip r))

def quotient (f : Rows) : Rows := (f.map canonical).dedup

theorem key_injective : Function.Injective key := by
  rintro ⟨x,b⟩ ⟨y,c⟩ same
  cases b <;> cases c <;> simp [key] at same ⊢ <;> omega

theorem ordered_trans (a b c : Literal Nat) (x : ordered a b) (y : ordered b c) :
    ordered a c :=
  decide_eq_true_eq.mpr (Nat.le_trans (decide_eq_true_eq.mp x) (decide_eq_true_eq.mp y))

theorem ordered_total (a b : Literal Nat) : ordered a b || ordered b a := by
  rcases Nat.le_total (key a) (key b) with h | h <;> simp [ordered,h]

theorem sorted_perm (r : Clause') : (sorted r).Perm r := List.perm_insertionSort ..

theorem sorted_order (r : Clause') : (sorted r).Pairwise (fun x y => ordered x y) := by
  change (r.insertionSort (fun a b => key a ≤ key b)).Pairwise (fun x y => ordered x y)
  rw [← List.mergeSort_decide_eq_insertionSort (fun a b => key a ≤ key b)
    (fun _ _ _ h k => Nat.le_trans h k) (fun a b => Nat.le_total (key a) (key b)) r]
  exact List.pairwise_mergeSort ordered_trans ordered_total r

theorem sorted_congr {r s : Clause'} (h : r.Perm s) : sorted r = sorted s := by
  apply List.Perm.eq_of_pairwise (le := fun x y => ordered x y) _ (sorted_order r) (sorted_order s)
    ((sorted_perm r).trans (h.trans (sorted_perm s).symm))
  intro a b _ _ x y
  exact key_injective (Nat.le_antisymm (decide_eq_true_eq.mp x) (decide_eq_true_eq.mp y))

private theorem rank_cons (x y : Literal Nat) (xs ys : Clause') :
    rank (x :: xs) (y :: ys) = (vote (x,y)).orElse (fun _ => rank xs ys) := by
  rw [rank,List.zip_cons_cons,List.findSome?_cons]
  cases vote (x,y) <;> rfl

theorem rank_swap (r s : Clause') : rank s r = (rank r s).map (! ·) := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | nil => rfl
    | cons y ys =>
      rw [rank_cons,rank_cons]
      by_cases same : key x = key y
      · simpa only [vote,ite_eq_left same,ite_eq_left same.symm,Option.orElse_none] using ih ys
      · have diff : decide (key y < key x) = !decide (key x < key y) := by
          by_cases lt : key x < key y
          · have notBack : ¬ key y < key x := by omega
            simp [lt,notBack]
          · have back : key y < key x := by omega
            simp [lt,back]
        simp only [vote,ite_eq_right same,ite_eq_right (Ne.symm same),Option.orElse_some,Option.map_some,diff]

theorem rank_none_eq {r s : Clause'} (len : r.length = s.length) (no : rank r s = none) : r = s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all
  | cons x xs ih =>
    cases s with
    | nil => cases len
    | cons y ys =>
      rw [rank_cons] at no
      by_cases same : key x = key y
      · have tail : rank xs ys = none := by simpa only [vote,ite_eq_left same,Option.orElse_none] using no
        exact congrArg₂ List.cons (key_injective same) (ih (Nat.succ.inj len) tail)
      · simp only [vote,ite_eq_right same,Option.orElse_some] at no
        cases no

theorem choose_swap {r s : Clause'} (len : r.length = s.length) : choose r s = choose s r := by
  unfold choose
  rw [rank_swap r s]
  cases h : rank r s with
  | none => simp [rank_none_eq len h]
  | some b => cases b <;> rfl

theorem flip_flip (r : Clause') : flip (flip r) = r := by
  induction r with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨v,b⟩ := l
    cases b <;> simp [flip,Std.Sat.Literal.negate] at ih ⊢ <;> exact ih

theorem canonical_flip (r : Clause') : canonical (flip r) = canonical r := by
  rw [canonical,canonical,flip_flip]
  apply choose_swap
  rw [(sorted_perm _).length_eq,(sorted_perm _).length_eq]
  exact List.length_map ..

theorem canonical_congr {r s : Clause'} (h : r.Perm s) : canonical r = canonical s := by
  unfold canonical
  have flipPerm : (flip r).Perm (flip s) := h.map _
  rw [sorted_congr h,sorted_congr flipPerm]

theorem choose_source (r s : Clause') : choose r s = r ∨ choose r s = s := by
  by_cases take : (rank r s).getD true = true
  · exact Or.inl (ite_eq_left take)
  · exact Or.inr (ite_eq_right take)

theorem canonical_source (r : Clause') : (canonical r).Perm r ∨ (canonical r).Perm (flip r) := by
  rcases choose_source (sorted r) (sorted (flip r)) with h | h
  · exact .inl (by simpa only [canonical,h] using (sorted_perm r))
  · exact .inr (by simpa only [canonical,h] using (sorted_perm (flip r)))

theorem canonical_idem (r : Clause') : canonical (canonical r) = canonical r :=
  (canonical_source r).elim canonical_congr (fun h => (canonical_congr h).trans (canonical_flip r))

theorem quotient_idem (f : Rows) : quotient (quotient f) = quotient f := by
  have unchanged : (quotient f).map canonical = quotient f := by
    calc
      (quotient f).map canonical = (quotient f).map id := by
        apply List.map_congr_left
        intro s hs
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
        exact canonical_idem r
      _ = quotient f := List.map_id _
  change ((quotient f).map canonical).dedup = quotient f
  rw [unchanged]
  exact List.dedup_eq_self.mpr (List.nodup_dedup _)

theorem quotient_width {f : Rows} (width : f.IsExactThreeDistinct) : (quotient f).IsExactThreeDistinct := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  have original := width r hr
  have flipped : (flip r).IsExactThreeDistinct := by
    have vars : (flip r).map Prod.fst = r.map Prod.fst := by
      simp [flip,List.map_map,Function.comp_def,Std.Sat.Literal.negate]
    exact ⟨by simpa only [flip,List.length_map] using original.1,vars.symm ▸ original.2⟩
  have fromPerm {x y : Clause'} (p : x.Perm y) (h : y.IsExactThreeDistinct) : x.IsExactThreeDistinct :=
    ⟨p.length_eq.trans h.1,(p.map Prod.fst).nodup_iff.mpr h.2⟩
  exact (canonical_source r).elim (fun h => fromPerm h original) (fun h => fromPerm h flipped)

private theorem clause_perm_eval {r s : Clause'} (h : r.Perm s) (a : Nat → Bool) :
    r.eval a = s.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,h.mem_iff]

private theorem lit_flip (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval a l.negate = Literal.eval (fun v => !a v) l := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,h]

theorem flip_eval (r : Clause') (a : Nat → Bool) : (flip r).eval a = r.eval (fun v => !a v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,flip,List.mem_map]
  constructor
  · rintro ⟨l,⟨origin,hr,rfl⟩,good⟩
    have eval : Literal.eval a origin.negate = true := beq_iff_eq.mpr good
    exact ⟨origin,hr,beq_iff_eq.mp ((lit_flip a origin).symm.trans eval)⟩
  · rintro ⟨l,hr,good⟩
    have eval : Literal.eval (fun v => !a v) l = true := beq_iff_eq.mpr good
    exact ⟨l.negate,⟨l,hr,rfl⟩,beq_iff_eq.mp ((lit_flip a l).trans eval)⟩

def RowNAE (a : Nat → Bool) (r : Clause') : Prop :=
  r.eval a = true ∧ r.eval (fun v => !a v) = true

theorem canonical_nae (a : Nat → Bool) (r : Clause') :
    RowNAE a (canonical r) ↔ RowNAE a r := by
  rcases canonical_source r with keep | complement
  · simp only [RowNAE,clause_perm_eval keep]
  · simp only [RowNAE,clause_perm_eval complement,flip_eval,Bool.not_not]
    exact and_comm

theorem quotient_nae (f : Rows) (a : Nat → Bool) :
    (quotient f).evalNAE a = true ↔ f.evalNAE a = true := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
  constructor
  · intro h
    have prior (r : Clause') (hr : r ∈ f) : RowNAE a r := by
      have hit : canonical r ∈ quotient f := List.mem_dedup.mpr (List.mem_map_of_mem hr)
      exact (canonical_nae a r).mp ⟨h.1 _ hit,h.2 _ hit⟩
    exact ⟨fun r h => (prior r h).1,fun r h => (prior r h).2⟩
  · intro h
    have after (r : Clause') (hr : r ∈ quotient f) : RowNAE a r := by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
      exact (canonical_nae a s).mpr ⟨h.1 s hs,h.2 s hs⟩
    exact ⟨fun r h => (after r h).1,fun r h => (after r h).2⟩

def Adaptive (a : Nat → Bool) (f : Rows) : Prop :=
  ∀ r ∈ f, ∃ l ∈ r, ∃ k ∈ r, (Peel.pairRows l k).eval a = true

private theorem pair_truth (a : Nat → Bool) (l k : Literal Nat) :
    (Peel.pairRows l k).eval a = true ↔ Literal.eval a l ≠ Literal.eval a k := by
  obtain ⟨u,x⟩ := l
  obtain ⟨v,y⟩ := k
  cases x <;> cases y <;> cases h : a u <;> cases k : a v <;>
    simp [Peel.pairRows,Std.Sat.Literal.negate,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,h,k]

theorem adaptive_exact (f : Rows) (a : Nat → Bool) : Adaptive a f ↔ f.evalNAE a = true := by
  rw [CNF.evalNAE,Bool.and_eq_true]
  constructor
  · intro chosen
    have allows (r : Clause') (hr : r ∈ f) : RowNAE a r := by
      obtain ⟨l,hl,k,hk,code⟩ := chosen r hr
      have different := (pair_truth a l k).mp code
      have trueIn (l : Literal Nat) (hl : l ∈ r) (on : Literal.eval a l = true) : r.eval a = true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,beq_iff_eq.mp on⟩
      have falseIn (l : Literal Nat) (hl : l ∈ r) (off : Literal.eval a l = false) :
          r.eval (fun v => !a v) = true := by
        have good : Literal.eval (fun v => !a v) l = true := by simp [off]
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,beq_iff_eq.mp good⟩
      cases h : Literal.eval a l <;> cases g : Literal.eval a k
      · exact (different (h.trans g.symm)).elim
      · exact ⟨trueIn k hk g,falseIn l hl h⟩
      · exact ⟨trueIn l hl h,falseIn k hk g⟩
      · exact (different (h.trans g.symm)).elim
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r h => (allows r h).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r h => (allows r h).2)⟩
  · rintro ⟨on,off⟩ r hr
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp on r hr)
    obtain ⟨k,hk,no⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp off r hr)
    have litOn : Literal.eval a l = true := beq_iff_eq.mpr yes
    have litOff : Literal.eval a k = false := by
      have good : Literal.eval (fun v => !a v) k = true := beq_iff_eq.mpr no
      simpa only [Literal.eval_complement,Bool.not_eq_true'] using good
    exact ⟨l,hl,k,hk,(pair_truth a l k).mpr (by rw [litOn,litOff]; decide)⟩

theorem shared_adaptive_exact (f : Rows) (a : Nat → Bool) : Adaptive a (quotient f) ↔ Adaptive a f :=
  (adaptive_exact _ _).trans ((quotient_nae _ _).trans (adaptive_exact _ _).symm)

def AdaptiveThree : Set Rows := {f | f.IsExactThreeDistinct ∧ ∃ a, Adaptive a (quotient f)}

theorem AdaptiveThree_npComplete : NPComplete encCNF AdaptiveThree := by
  have same : AdaptiveThree = NAEEUThreeSAT := by
    ext f
    change (f.IsExactThreeDistinct ∧ ∃ a, Adaptive a (quotient f)) ↔
      (f.IsExactThreeDistinct ∧ ∃ a, f.evalNAE a = true)
    simp only [adaptive_exact,quotient_nae]
  rw [same]
  exact NAEEUThreeSAT_npComplete

#print axioms canonical_flip
#print axioms canonical_congr
#print axioms quotient_idem
#print axioms quotient_width
#print axioms shared_adaptive_exact
#print axioms AdaptiveThree_npComplete

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
