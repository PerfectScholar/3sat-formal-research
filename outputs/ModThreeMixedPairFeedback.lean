import ModThreeMixedPairHull

/-! When single-clause feedback stalls, test pairs on the same board before
materializing their wider masks. An accepted pair stays in the binary store. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs

open Cslib.Logic.PL Cslib.Complexity
open BinaryBankHull (Banks names)
open Relative.Feedback (State Setup setup absorb)
open PairMasks (seed)
open CoordinateMasks (coordinates)
open Signatures (Trace trace prepare prepare_exact)
open PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)

abbrev Card := Clause Nat × Banks
abbrev Ticket := Clause Nat × Clause Nat × CNF Nat

def cards (base : System) (f : CNF Nat) : List Card :=
  (f.filter (Split.ready base)).map fun c => (c,Split.banks base c)

def pairs (xs : List Card) : List (Card × Card) := xs.flatMap fun a => xs.map fun b => (a,b)

def candidate (o : Oracle) (a b : Card) : Option Ticket :=
  if a.1 == b.1 then none else (PairHull.plan o a.2 b.2).map fun out => (a.1,b.1,out)

def context (p : Setup) (s : State) : CNF Nat := p.2.2 ++ s.1

def select (p : Setup) (s : State) : Option Ticket :=
  let o := GuardImplicationTable.build (context p s)
  (pairs (cards p.2.1 s.2)).findSome? fun q => candidate o q.1 q.2

def discard (c d : Clause Nat) (f : CNF Nat) : CNF Nat :=
  f.filter fun r => !(r == c || r == d)

def install (p : Setup) (s : State) (t : Ticket) : State :=
  (absorb p.1 s.1 t.2.2,discard t.1 t.2.1 s.2)

def pairStep (p : Setup) (s : State) : State := (select p s).elim s (install p s)

def step (p : Setup) (s : State) : State :=
  let next := Relative.Feedback.step p s
  if next.2.length < s.2.length then next else pairStep p s

def close (p : Setup) (f : CNF Nat) : State := (step p)^[f.length] ([],f)

theorem mem_card {base : System} {f : CNF Nat} {c : Clause Nat} {b : Banks} :
    (c,b) ∈ cards base f ↔ c ∈ f ∧ Split.ready base c = true ∧ b = Split.banks base c := by
  constructor
  · intro h
    obtain ⟨d,hd,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(List.mem_filter.mp hd).1,(List.mem_filter.mp hd).2,rfl⟩
  · rintro ⟨hc,ready,rfl⟩
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,ready⟩,rfl⟩

theorem mem_pairs {xs : List Card} {a b : Card} : (a,b) ∈ pairs xs ↔ a ∈ xs ∧ b ∈ xs := by
  constructor
  · intro h
    obtain ⟨c,hc,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hc,hd⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem select_spec {p : Setup} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (hit : select p s = some (c,d,g)) : c ∈ s.2 ∧ d ∈ s.2 ∧ c ≠ d ∧
      Split.ready p.2.1 c = true ∧ Split.ready p.2.1 d = true ∧
      PairHull.plan (GuardImplicationTable.build (context p s))
        (Split.banks p.2.1 c) (Split.banks p.2.1 d) = some g := by
  unfold select at hit
  obtain ⟨_,⟨⟨a,ba⟩,⟨b,bb⟩⟩,_,eq,pick,_⟩ := List.findSome?_eq_some_iff.mp hit
  have appears : ((a,ba),(b,bb)) ∈ pairs (cards p.2.1 s.2) := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨la,lb⟩ := mem_pairs.mp appears
  obtain ⟨ha,ra,rfl⟩ := mem_card.mp la
  obtain ⟨hb,rb,rfl⟩ := mem_card.mp lb
  change candidate (GuardImplicationTable.build (context p s)) (a,Split.banks p.2.1 a)
    (b,Split.banks p.2.1 b) = some (c,d,g) at pick
  unfold candidate at pick
  split at pick
  · contradiction
  · rename_i different
    obtain ⟨out,found,eq⟩ := Option.map_eq_some_iff.mp pick
    cases eq
    exact ⟨ha,hb,fun h => different (beq_iff_eq.mpr h),ra,rb,found⟩

theorem select_finds {p : Setup} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (hc : c ∈ s.2) (hd : d ∈ s.2) (ne : c ≠ d)
    (rc : Split.ready p.2.1 c = true) (rd : Split.ready p.2.1 d = true)
    (hit : PairHull.plan (GuardImplicationTable.build (context p s))
      (Split.banks p.2.1 c) (Split.banks p.2.1 d) = some g) : (select p s).isSome = true := by
  unfold select
  dsimp only
  apply List.findSome?_isSome_iff.mpr
  refine ⟨_,mem_pairs.mpr ⟨mem_card.mpr ⟨hc,rc,rfl⟩,mem_card.mpr ⟨hd,rd,rfl⟩⟩,?_⟩
  simp [candidate,ne,hit]

theorem discard_mem {c d r : Clause Nat} {f : CNF Nat} : r ∈ discard c d f ↔ r ∈ f ∧ r ≠ c ∧ r ≠ d := by
  simp [discard,List.mem_filter]

theorem install_pending (p : Setup) (s : State) (t : Ticket) : (install p s t).2.Sublist s.2 :=
  List.filter_sublist

theorem install_store (p : Setup) (s : State) (t : Ticket) : (install p s t).1.Sublist p.1 :=
  List.filter_sublist

theorem install_shorter {p : Setup} {s : State} {t : Ticket} (hit : select p s = some t) :
    (install p s t).2.length < s.2.length := by
  rcases t with ⟨c,d,g⟩
  have hc := (select_spec hit).1
  change (discard c d s.2).length < s.2.length
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨c,hc,by simp⟩

theorem step_pending (p : Setup) (s : State) : (step p s).2.Sublist s.2 := by
  unfold step
  dsimp only
  split
  · exact Relative.Feedback.step_pending p s
  · unfold pairStep
    cases h : select p s with
    | none => exact List.Sublist.refl _
    | some t => exact install_pending p s t

theorem step_store {p : Setup} {s : State} (old : s.1.Sublist p.1) : (step p s).1.Sublist p.1 := by
  unfold step
  dsimp only
  split
  · exact Relative.Feedback.step_store old
  · unfold pairStep
    cases h : select p s with
    | none => exact old
    | some t => exact install_store p s t

theorem round_shape (p : Setup) (f : CNF Nat) (k : Nat) :
    ((step p)^[k] ([],f)).1.Sublist p.1 ∧ ((step p)^[k] ([],f)).2.Sublist f := by
  induction k with
  | zero => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_store ih.1,(step_pending ..).trans ih.2⟩

private theorem prior_fixed {p : Setup} {s : State}
    (no : ¬(Relative.Feedback.step p s).2.length < s.2.length) : Relative.Feedback.step p s = s := by
  by_cases tick : (Relative.Feedback.pending (Relative.Feedback.report p s)).length < s.2.length
  · exact (no (by simp only [Relative.Feedback.step,tick,ite_true])).elim
  · simp only [Relative.Feedback.step,tick,ite_false]

theorem strict_or_fixed (p : Setup) (s : State) : (step p s).2.length < s.2.length ∨ step p s = s := by
  unfold step
  dsimp only
  split
  · exact Or.inl (by assumption)
  · unfold pairStep
    cases found : select p s with
    | none => exact Or.inr rfl
    | some t => exact Or.inl (install_shorter found)

theorem fixed_of_enough (p : Setup) (s : State) (k : Nat) (h : s.2.length ≤ k) :
    step p ((step p)^[k] s) = (step p)^[k] s := by
  induction k generalizing s with
  | zero =>
    rcases strict_or_fixed p s with smaller | equal
    · omega
    · exact equal
  | succ k ih =>
    rcases strict_or_fixed p s with smaller | equal
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)
    · rw [Function.iterate_fixed equal]
      exact equal

theorem stuck {p : Setup} {s : State} (same : step p s = s) :
    Relative.Feedback.step p s = s ∧ select p s = none := by
  have notShort : ¬(Relative.Feedback.step p s).2.length < s.2.length := by
    intro h
    have eq : Relative.Feedback.step p s = s := by simpa only [step,h,ite_true] using same
    exact (Nat.ne_of_lt h) (congrArg (fun s : State => s.2.length) eq)
  refine ⟨prior_fixed notShort,?_⟩
  cases found : select p s with
  | none => rfl
  | some t =>
    have eq : install p s t = s := by simpa only [step,notShort,ite_false,pairStep,found,Option.elim_some] using same
    exact ((Nat.ne_of_lt (install_shorter found)) (congrArg (fun s : State => s.2.length) eq)).elim

theorem close_stuck (p : Setup) (f : CNF Nat) :
    Relative.Feedback.step p (close p f) = close p f ∧ select p (close p f) = none :=
  stuck (fixed_of_enough p ([],f) f.length le_rfl)

theorem bins_small {base : System} {c : Clause Nat} (ok : Split.ready base c = true) :
    (Split.banks base c).length ≤ 2 := by
  have h : c.length ≤ 2 := of_decide_eq_true ((Bool.and_eq_true_iff.mp ok).1)
  simpa only [Split.banks,List.length_map] using h

private theorem plan_size {base : System} {c d : Clause Nat} (hc : Split.ready base c = true)
    (hd : Split.ready base d = true) : (Split.banks base c).length * (Split.banks base d).length ≤ 4 :=
  Nat.mul_le_mul (bins_small hc) (bins_small hd)

private theorem store_width {n : Nat} {base : System} {s : State} (sh : s.1.Sublist (setup n base).1) :
    ∀ r ∈ s.1,r.length ≤ 2 := fun _ hr => ((BinaryCoreSummary.catalog_spec _ _).mp (sh.subset hr)).1

theorem context_width {n : Nat} {base : System} {s : State} (sh : s.1.Sublist (setup n base).1) :
    ∀ r ∈ context (setup n base) s,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | learned
  · exact PairMasks.Contract.core_width base r old
  · exact store_width sh r learned

theorem selected_exact {n : Nat} {base : System} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (w : Width n base) (stored : s.1.Sublist (setup n base).1) (a : Nat → Bool)
    (guard : ∀ r ∈ base,value r (seed n a) ≠ 2)
    (given : s.1.eval a = true) (hit : select (setup n base) s = some (c,d,g)) :
    g.eval a = true ↔ value (clause n base c) (seed n a) ≠ 2 ∧ value (clause n base d) (seed n a) ≠ 2 := by
  obtain ⟨_,_,_,hc,hd,pick⟩ := select_spec hit
  let pool := meet (Split.banks base c) (Split.banks base d)
  have exactPlan := PairHull.plan_exact (context_width stored) (plan_size hc hd)
    (Split.banks_width base c) (Split.banks_width base d) pick a
  have satCtx : (context (setup n base) s).eval a = true := by
    change CNF.eval a (PairMasks.Contract.core base ++ s.1) = true
    simp only [CNF.eval_append,PairMasks.Contract.core_model w guard,given,Bool.and_self]
  have onCtx : RelativeModels (context (setup n base) s) pool a ↔ BinaryBankHull.Models pool a := by
    constructor
    · rintro ⟨b,_,h,same⟩
      exact (BinaryBankHull.agrees_on_names same).mp h
    · intro h
      exact ⟨a,satCtx,h,fun _ _ => rfl⟩
  refine exactPlan.trans (onCtx.trans ?_)
  exact (meet_models ..).trans (and_congr (Split.banks_exact w hc a guard) (Split.banks_exact w hd a guard))

theorem selected_scope {n : Nat} {base : System} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (w : Width n base) (hit : select (setup n base) s = some (c,d,g)) : g ⊆ (setup n base).1 := by
  obtain ⟨_,_,_,hc,hd,pick⟩ := select_spec hit
  intro r hr
  have know := PairHull.plan_scope pick r hr
  apply (BinaryCoreSummary.catalog_spec _ _).mpr
  refine ⟨know.1,fun l hl => List.mem_range.mpr ?_⟩
  exact (meet_names (know.2 l hl)).elim (fun h => Split.banks_names w hc h) (fun h => Split.banks_names w hd h)

theorem installation_exact {n : Nat} {base : System} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (w : Width n base) (stored : s.1.Sublist (setup n base).1) (a : Nat → Bool)
    (guard : ∀ r ∈ base,value r (seed n a) ≠ 2) (hit : select (setup n base) s = some (c,d,g)) :
    Relative.Feedback.Models n base (install (setup n base) s (c,d,g)) a ↔
      Relative.Feedback.Models n base s a := by
  have scope := selected_scope w hit
  obtain ⟨hc,hd,_,_,_,_⟩ := select_spec hit
  have learned {r : Clause Nat} : r ∈ absorb (setup n base).1 s.1 g ↔ r ∈ s.1 ∨ r ∈ g := by
    simp only [absorb,List.mem_filter,List.contains_iff_mem,Bool.or_eq_true]
    exact ⟨And.right,fun h => ⟨h.elim (fun old => stored.subset old) (fun new => scope new),h⟩⟩
  constructor
  · rintro ⟨yes,todo⟩
    have old := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (learned.mpr (Or.inl hr))
    have gained := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (learned.mpr (Or.inr hr))
    have both := (selected_exact w stored a guard old hit).mp gained
    refine ⟨old,fun r hr => ?_⟩
    by_cases first : r = c
    · exact first.symm ▸ both.1
    · by_cases second : r = d
      · exact second.symm ▸ both.2
      · exact todo r (discard_mem.mpr ⟨hr,first,second⟩)
  · rintro ⟨old,allRows⟩
    have gained := (selected_exact w stored a guard old hit).mpr ⟨allRows c hc,allRows d hd⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun r hr => allRows r (discard_mem.mp hr).1⟩
    intro r hr
    exact (learned.mp hr).elim ((CNF.eval_eq_true_iff ..).mp old r) ((CNF.eval_eq_true_iff ..).mp gained r)

theorem step_exact {n : Nat} {base : System} {s : State} (w : Width n base)
    (stored : s.1.Sublist (setup n base).1) (a : Nat → Bool) (guard : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    Relative.Feedback.Models n base (step (setup n base) s) a ↔ Relative.Feedback.Models n base s a := by
  unfold step
  dsimp only
  split
  · exact Relative.Feedback.step_exact w stored a guard
  · unfold pairStep
    cases h : select (setup n base) s with
    | none => rfl
    | some t =>
      rcases t with ⟨c,d,g⟩
      exact installation_exact w stored a guard h

theorem round_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (k : Nat)
    (a : Nat → Bool) (guard : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    Relative.Feedback.Models n base ((step (setup n base))^[k] ([],f)) a ↔
      ∀ c ∈ f,value (clause n base c) (seed n a) ≠ 2 := by
  induction k with
  | zero => simp [Relative.Feedback.Models,CNF.eval_nil]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact w (round_shape _ _ k).1 a guard).trans ih

theorem close_pair_refusal {n : Nat} {base : System} {f : CNF Nat} {c d : Clause Nat}
    (hc : c ∈ (close (setup n base) f).2) (hd : d ∈ (close (setup n base) f).2) (ne : c ≠ d)
    (rc : Split.ready base c = true) (rd : Split.ready base d = true) :
    ¬ ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
      Projects q (names (meet (Split.banks base c) (Split.banks base d))) a ↔
        RelativeModels (context (setup n base) (close (setup n base) f))
          (meet (Split.banks base c) (Split.banks base d)) a := by
  intro yes
  have shape := (round_shape (setup n base) f f.length).1
  obtain ⟨out,hit⟩ := (PairHull.plan_iff_aux (context_width shape) (plan_size rc rd)
    (Split.banks_width base c) (Split.banks_width base d)).mpr yes
  have chosen := select_finds hc hd ne rc rd hit
  rw [(close_stuck (setup n base) f).2] at chosen
  contradiction

private theorem finish_exact {n : Nat} {base : System} {s : State} {b : Bool} (w : Width n base)
    (stored : s.1.Sublist (setup n base).1) (pendingWidth : ∀ c ∈ s.2,(clause n base c).coeffs.length = n)
    (hit : Relative.Feedback.finish n base s = some b) :
    b = true ↔ ∃ a : Nat → Bool,(∀ r ∈ base,value r (seed n a) ≠ 2) ∧ Relative.Feedback.Models n base s a := by
  have fits (d : Clause Nat) (hd : d ∈ s.1) : d.length ≤ 2 ∧ ∀ l ∈ d,l.1 < n := by
    have fact := (BinaryCoreSummary.catalog_spec _ _).mp (stored.subset hd)
    exact ⟨fact.1,fun l hl => List.mem_range.mp (fact.2 l hl)⟩
  unfold Relative.Feedback.finish at hit
  split at hit
  · rename_i eligible
    obtain ⟨isEmpty,thin⟩ := Bool.and_eq_true_iff.mp eligible
    have absent : s.2 = [] := List.isEmpty_iff.mp isEmpty
    have ans := Option.some.inj hit
    have narrow : ∀ c ∈ PairMasks.Contract.core base ++ s.1,c.length ≤ 2 := context_width stored
    rw [← ans,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]
    apply exists_congr
    intro a
    have core : (PairMasks.Contract.core base).eval a = true ↔ ∀ r ∈ base,value r (seed n a) ≠ 2 := by
      rw [PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff]
      exact forall₂_congr fun r hr => PairMasks.rowsFor_eval (w r hr) (List.all_eq_true.mp thin r hr) a
    have vacuous : ∀ c ∈ s.2,value (clause n base c) (seed n a) ≠ 2 := by simp [absent]
    simp only [CNF.eval_append,Bool.and_eq_true,core,Relative.Feedback.Models,and_iff_left vacuous]
  · have fullWidth : Width n (Relative.Feedback.emit n base s) := by
      intro r hr
      rcases List.mem_append.mp hr with rest | tail
      · rcases List.mem_append.mp rest with original | learned
        · exact w r original
        · obtain ⟨d,_,rfl⟩ := List.mem_map.mp learned
          exact PairMasks.Bucket.Sweep.row_width n d
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
        exact pendingWidth c hc
    apply (PairMasks.Contract.verdict_exact fullWidth hit).trans
    apply exists_congr
    intro a
    have rowwise : (∀ d ∈ s.1,value (PairMasks.Bucket.Sweep.row n d) (seed n a) ≠ 2) ↔ s.1.eval a = true := by
      rw [CNF.eval_eq_true_iff]
      exact forall₂_congr fun d hd => PairMasks.Bucket.Sweep.row_exact (fits d hd).2 (fits d hd).1 a
    simp only [Relative.Feedback.emit,List.append_assoc,List.forall_mem_append,List.forall_mem_map,
      rowwise,Relative.Feedback.Models]

def firstPass (n : Nat) (base : System) (f : CNF Nat) : Option Bool :=
  let side := AliasResolution.rewriteSide n base f
  Relative.Feedback.finish n base (close (setup n base) side)

theorem firstPass_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : firstPass n (coordinates n (trace n sys)) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  let base := coordinates n (trace n sys)
  let side := AliasResolution.rewriteSide n base f
  let state := close (setup n base) side
  have shape := round_shape (setup n base) side side.length
  have w := PairMasks.coordinate_width n sys
  have pendingWidth (c : Clause Nat) (hc : c ∈ state.2) : (clause n base c).coeffs.length = n :=
    ModThreeDense.MixedMasks.forms_width n sys side _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,shape.2.subset hc,rfl⟩))
  apply (finish_exact w shape.1 pendingWidth hit).trans
  apply exists_congr
  intro a
  simp only [ModThreeDense.MixedMasks.forms,List.forall_mem_append,List.forall_mem_map]
  apply and_congr_right
  intro guard
  exact (round_exact w side side.length a guard).trans (AliasResolution.rewrite_exact w f (seed n a) guard)

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (firstPass n (coordinates n ps) f).orElse fun _ => AliasResolution.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases fresh : firstPass n (coordinates n (trace n sys)) f with
  | none => exact AliasResolution.verdict_exact (by simpa only [fresh,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [fresh,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact firstPass_exact fresh

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs
