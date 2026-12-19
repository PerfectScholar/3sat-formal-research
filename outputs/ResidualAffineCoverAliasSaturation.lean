import ResidualAffineCoverAliasQuotient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 7000
set_option maxHeartbeats 850000

/-- An ordered contraction may discard an entry or replace it with an allowed image. -/
inductive Contracts {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Contracts R [] []
  | drop (b : α) : Contracts R a c → Contracts R a (b :: c)
  | keep : R a b → Contracts R as bs → Contracts R (a :: as) (b :: bs)

namespace Contracts

theorem thin {α : Type} {R : α → α → Prop} {as bs cs : List α}
    (edit : Contracts R as bs) (part : cs.Sublist as) : Contracts R cs bs := by
  induction edit generalizing cs with
  | nil => cases part; exact .nil
  | drop b _ ih => exact .drop b (ih part)
  | keep h _ ih =>
    cases part with
    | cons _ sub => exact .drop _ (ih sub)
    | cons_cons _ sub => exact .keep h (ih sub)

theorem origin {α : Type} {R : α → α → Prop} {as bs : List α}
    (edit : Contracts R as bs) {a : α} (used : a ∈ as) : ∃ b ∈ bs,R a b := by
  induction edit with
  | nil => simp at used
  | drop b _ ih =>
    obtain ⟨v,seen,p⟩ := ih used
    exact ⟨v,List.mem_cons_of_mem _ seen,p⟩
  | keep h _ ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨v,seen,p⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ seen,p⟩

theorem sum_le {α : Type} {R : α → α → Prop} (w : α → Nat)
    (mono : ∀ {a b},R a b → w a ≤ w b) {as bs : List α} (edit : Contracts R as bs) :
    (as.map w).sum ≤ (bs.map w).sum := by
  induction edit with
  | nil => rfl
  | drop _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | keep h _ ih => exact Nat.add_le_add (mono h) ih

theorem eq_of_sum_eq {α : Type} {R : α → α → Prop} (w : α → Nat) (positive : ∀ a, 0 < w a)
    (mono : ∀ {a b},R a b → w a ≤ w b)
    (unique : ∀ {a b},R a b → w a = w b → a = b)
    {as bs : List α} (edit : Contracts R as bs) (equal : (as.map w).sum = (bs.map w).sum) :
    as = bs := by
  induction edit with
  | nil => rfl
  | drop b rest ih =>
    have bound := sum_le w mono rest
    have nonzero := positive b
    simp only [List.map_cons,List.sum_cons] at equal
    omega
  | keep h rest ih =>
    have bound := sum_le w mono rest
    have head := mono h
    simp only [List.map_cons,List.sum_cons] at equal
    exact congrArg₂ List.cons (unique h (by omega)) (ih (by omega))

end Contracts

private theorem first_le {xs : List Nat} {x y : Nat} {p : Nat → Bool}
    (sorted : xs.Pairwise (· ≤ ·)) (has : x ∈ xs) (works : p x = true) (hit : xs.find? p = some y) :
    y ≤ x := by
  induction xs with
  | nil => simp at has
  | cons j tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    cases h : p j with
    | false =>
      have inTail : x ∈ tail := by
        rcases List.mem_cons.mp has with eq | there
        · subst x
          rw [h] at works
          contradiction
        · exact there
      exact ih rest inTail (by simpa [List.find?_cons,h] using hit)
    | true =>
      have eq : j = y := by simpa [List.find?_cons,h] using hit
      subst y
      rcases List.mem_cons.mp has with rfl | tail
      · rfl
      · exact head x tail

def LitEdit (f : CNF Nat) (a b : Literal Nat) : Prop :=
  a.1 ∈ f.vars ∧ (a.1 < b.1 ∨ a = b)

private theorem representative_small {f : CNF Nat} {x : Nat} (used : x ∈ f.vars) :
    LitEdit f (Backbone.representative (scope f,x)) (x,true) := by
  let bin := SourceTorso.binaryRows f
  have width : ∀ r ∈ bin,r.length ≤ 2 := fun r hr => (SourceTorso.mem_binary.mp hr).2
  have selfRelated : Backbone.related (scope f).1 x (x,true) = true :=
    (Backbone.related_exact width x _).mpr fun a _ => by cases h : a x <;> simp [Literal.eval,h]
  have ok : Backbone.equivalent (scope f).1 x x = true := by
    simp [Backbone.equivalent,selfRelated]
  have inOrder : x ∈ ordered f :=
    (List.perm_insertionSort ..).mem_iff.mpr (CNF.mem_distinctVars.mpr used)
  have sorted : (ordered f).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  unfold Backbone.representative
  change LitEdit f ((((ordered f).find? (fun y => Backbone.equivalent (scope f).1 x y)).map
    (fun y => (y,Backbone.related (scope f).1 x (y,true)))).getD (x,true)) (x,true)
  cases hit : (ordered f).find? (fun y => Backbone.equivalent (scope f).1 x y) with
  | none => exact ⟨used,.inr rfl⟩
  | some y =>
    have occurs : y ∈ ordered f := List.mem_of_find?_eq_some hit
    have live := CNF.mem_distinctVars.mp ((List.perm_insertionSort ..).mem_iff.mp occurs)
    have small := first_le sorted inOrder ok hit
    change LitEdit f (y,Backbone.related (scope f).1 x (y,true)) (x,true)
    refine ⟨live,?_⟩
    by_cases eq : y = x
    · subst y
      exact .inr (by simp [selfRelated])
    · exact .inl (lt_of_le_of_ne small eq)

theorem view_contract {f : CNF Nat} {l : Literal Nat} (used : l.1 ∈ f.vars)
    (keep : (Backbone.view (table f,l)).1.isSome = false) :
    LitEdit f (Backbone.view (table f,l)).2 l := by
  obtain ⟨x,sign⟩ := l
  have atName : x ∈ (scope f).2 :=
    (List.perm_insertionSort ..).mem_iff.mpr (CNF.mem_distinctVars.mpr used)
  have reading := lookup_entry (scope f) atName
  unfold Backbone.view table at keep ⊢
  rw [reading] at keep ⊢
  unfold Backbone.choose at keep ⊢
  by_cases positive : clauseCheck (scope f).1 [(x,true)] = true
  · simp [positive] at keep
  · by_cases negative : clauseCheck (scope f).1 [(x,false)] = true
    · simp [positive,negative] at keep
    · obtain ⟨live,h⟩ := representative_small used
      simp only [positive,negative] at *
      cases sign
      · refine ⟨live,?_⟩
        rcases h with decrease | eq
        · exact .inl decrease
        · exact .inr (by rw [eq]; rfl)
      · exact ⟨live,h⟩

private def payload (t : Backbone.Table) (r : Clause Nat) : Clause Nat :=
  (((r.map fun l => Backbone.view (t,l)).filter fun v => !v.1.isSome).map Prod.snd)

private theorem payload_contract {f : CNF Nat} {r : Clause Nat} (inside : ∀ l ∈ r,l.1 ∈ f.vars) :
    Contracts (LitEdit f) (payload (table f) r) r := by
  induction r with
  | nil => exact .nil
  | cons l r ih =>
    have after := ih fun m hm => inside m (List.mem_cons_of_mem _ hm)
    cases h : (Backbone.view (table f,l)).1.isSome with
    | false =>
      have head := view_contract (inside l List.mem_cons_self) h
      simpa only [payload,List.map_cons,List.filter_cons,h,Bool.not_false,ite_true] using
        Contracts.keep head after
    | true =>
      simpa only [payload,List.map_cons,List.filter_cons,h,Bool.not_true,Bool.false_eq_true,ite_false] using
        Contracts.drop l after

private theorem packet_contract {f : CNF Nat} {r out : Clause Nat} (present : r ∈ f)
    (written : Backbone.row (table f,r) = some out) : Contracts (LitEdit f) out r := by
  have inside : ∀ l ∈ r,l.1 ∈ f.vars := fun l hl => CNF.mem_vars.mpr ⟨r,present,l.2,hl⟩
  unfold Backbone.row Backbone.residual at written
  split at written
  · contradiction
  · have eq : (payload (table f) r).dedup = out := Option.some.inj written
    rw [← eq]
    exact (payload_contract inside).thin (List.dedup_sublist _)

theorem contracted (f : CNF Nat) : Contracts (Contracts (LitEdit f)) (quotient f) f := by
  have contractRows (g : CNF Nat) (inside : g ⊆ f) :
      Contracts (Contracts (LitEdit f)) (g.filterMap fun c => Backbone.row (table f,c)) g := by
    induction g with
    | nil => exact .nil
    | cons r rs ih =>
      have rest := ih fun c hc => inside (List.mem_cons_of_mem _ hc)
      cases evaluation : Backbone.row (table f,r) with
      | none =>
        simpa only [List.filterMap_cons,evaluation] using Contracts.drop r rest
      | some out =>
        have head := packet_contract (inside List.mem_cons_self) evaluation
        simpa only [List.filterMap_cons,evaluation] using Contracts.keep head rest
  exact (contractRows f (fun _ h => h)).thin List.filter_sublist

theorem names_subset (f : CNF Nat) : (quotient f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,onRow⟩ := CNF.mem_vars.mp used
  obtain ⟨old,_,replaced⟩ := (contracted f).origin hr
  obtain ⟨l,_,bounded⟩ := replaced.origin onRow
  exact bounded.1

def rank (ns : Names) (v : Nat) : Nat := (ns.filter fun x => decide (x < v)).length

private theorem rank_le (ns : Names) {a b : Nat} (cmp : a ≤ b) : rank ns a ≤ rank ns b := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    by_cases left : x < a
    · have right := left.trans_le cmp
      simp [rank,left,right] at ih ⊢
      omega
    · by_cases right : x < b
      · simp [rank,left,right] at ih ⊢
        omega
      · simpa [rank,left,right] using ih

private theorem rank_lt {ns : Names} {a b : Nat} (used : a ∈ ns) (cmp : a < b) :
    rank ns a < rank ns b := by
  induction ns with
  | nil => simp at used
  | cons x xs ih =>
    rcases List.mem_cons.mp used with rfl | rest
    · have lower := rank_le xs cmp.le
      simp [rank,cmp] at lower ⊢
      omega
    · have lower := ih rest
      by_cases left : x < a
      · have right := left.trans cmp
        simp [rank,left,right] at lower ⊢
        omega
      · by_cases right : x < b
        · simp [rank,left,right] at lower ⊢
          omega
        · simpa [rank,left,right] using lower

private def literalCost (ns : Names) (l : Literal Nat) : Nat := 1 + rank ns l.1

private def clauseCost (ns : Names) (r : Clause Nat) : Nat := 1 + (r.map (literalCost ns)).sum

def potential (ns : Names) (f : CNF Nat) : Nat := (f.map (clauseCost ns)).sum

theorem strict_decrease {f : CNF Nat} {ns : Names} (inside : f.vars ⊆ ns) (changes : quotient f ≠ f) :
    potential ns (quotient f) < potential ns f := by
  have literal {l r : Literal Nat} (step : LitEdit f l r) :
      literalCost ns l ≤ literalCost ns r ∧ (literalCost ns l = literalCost ns r → l = r) := by
    obtain ⟨named,less | rfl⟩ := step
    · have lower := rank_lt (inside named) less
      unfold literalCost
      omega
    · exact ⟨le_rfl,fun _ => rfl⟩
  have row {a b : Clause Nat} (edit : Contracts (LitEdit f) a b) :
      clauseCost ns a ≤ clauseCost ns b ∧ (clauseCost ns a = clauseCost ns b → a = b) := by
    have weak := Contracts.sum_le (literalCost ns) (fun h => (literal h).1) edit
    refine ⟨Nat.add_le_add_left weak 1,fun eq => ?_⟩
    have equal : (a.map (literalCost ns)).sum = (b.map (literalCost ns)).sum := by
      unfold clauseCost at eq
      omega
    exact Contracts.eq_of_sum_eq (literalCost ns) (fun l => by unfold literalCost; omega)
      (fun h => (literal h).1) (fun h => (literal h).2) edit equal
  have weak := Contracts.sum_le (clauseCost ns) (fun h => (row h).1) (contracted f)
  apply lt_of_le_of_ne weak
  intro equal
  exact changes (Contracts.eq_of_sum_eq (clauseCost ns) (fun r => by unfold clauseCost; omega)
    (fun h => (row h).1) (fun h => (row h).2) (contracted f) equal)

private def catalogue (f : CNF Nat) : Names := f.flatten.map Prod.fst

private theorem catalogue_contains (f : CNF Nat) : f.vars ⊆ catalogue f := by
  intro v present
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp present
  exact List.mem_map_of_mem (f := Prod.fst) (List.mem_flatten.mpr ⟨r,hr,hl⟩)

def fuel (f : CNF Nat) : Nat := f.length + f.flatten.length * (f.flatten.length + 1)

private theorem clause_bound (ns : Names) (r : Clause Nat) :
    clauseCost ns r ≤ 1 + r.length * (ns.length+1) := by
  induction r with
  | nil => simp [clauseCost]
  | cons l ls ih =>
    have smaller : rank ns l.1 ≤ ns.length := List.length_filter_le _ _
    simp only [clauseCost,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,literalCost] at *
    omega

private theorem potential_bound (ns : Names) (f : CNF Nat) :
    potential ns f ≤ f.length + f.flatten.length * (ns.length+1) := by
  induction f with
  | nil => simp [potential]
  | cons r rest ih =>
    have head := clause_bound ns r
    simp only [potential,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,List.length_cons,
      Nat.add_mul] at *
    omega

private theorem potential_le_fuel (f : CNF Nat) : potential (catalogue f) f ≤ fuel f := by
  simpa only [catalogue,List.length_map,fuel] using potential_bound (catalogue f) f

def Fixed (f : CNF Nat) : Prop := quotient f = f

theorem iterate_of_fixed {f : CNF Nat} (fixed : Fixed f) (n : Nat) : quotient^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem iterate_fixed (ns : Names) (n : Nat) (f : CNF Nat) (inside : f.vars ⊆ ns)
    (enough : potential ns f ≤ n) : Fixed (quotient^[n] f) := by
  induction n generalizing f with
  | zero =>
    change Fixed f
    by_contra moves
    have lower := strict_decrease inside moves
    omega
  | succ n ih =>
    by_cases stable : Fixed f
    · rwa [iterate_of_fixed stable]
    · rw [Function.iterate_succ_apply]
      have lower := strict_decrease inside stable
      exact ih _ (fun _ h => inside (names_subset f h)) (by omega)

abbrev Stage := Bool × CNF Nat

def tick (s : Stage) : Stage :=
  if s.1 then s else
    let next := quotient s.2
    (next == s.2,next)

private def DoneSound (s : Stage) : Prop := s.1 = true → Fixed s.2

private theorem tick_done {s : Stage} (h : DoneSound s) : DoneSound (tick s) := by
  obtain ⟨done,f⟩ := s
  cases done
  · intro equal
    have stable : quotient f = f := beq_iff_eq.mp equal
    change Fixed (quotient f)
    rwa [stable]
  · exact h

private theorem tick_projection {s : Stage} (h : DoneSound s) : (tick s).2 = quotient s.2 := by
  obtain ⟨done,f⟩ := s
  cases done
  · rfl
  · exact (h rfl).symm

theorem rounds (f : CNF Nat) (n : Nat) :
    DoneSound (tick^[n] (false,f)) ∧ (tick^[n] (false,f)).2 = quotient^[n] f := by
  induction n with
  | zero => exact ⟨by simp [DoneSound],rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨tick_done ih.1,(tick_projection ih.1).trans (congrArg quotient ih.2)⟩

def close (f : CNF Nat) : CNF Nat := (tick^[fuel f] (false,f)).2

theorem close_fixed (f : CNF Nat) : Fixed (close f) := by
  rw [close,(rounds f _).2]
  exact iterate_fixed _ _ _ (catalogue_contains f) (potential_le_fuel f)

theorem close_exact (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  rw [close,(rounds f _).2]
  generalize fuel f = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',quotient_exact,ih]

theorem close_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ close f,r.length ≤ 3 := by
  rw [close,(rounds f _).2]
  generalize fuel f = n
  induction n with
  | zero => exact width
  | succ n ih => rw [Function.iterate_succ_apply']; exact quotient_width ih

def Normalized (f : CNF Nat) : Prop :=
  ∀ r ∈ f,r.Nodup ∧ SignedPropagationSubstitution.tautology r = false

theorem fixed_of_identity_views {f : CNF Nat} (normal : Normalized f)
    (view : ∀ l : Literal Nat,l.1 ∈ f.vars → Backbone.view (table f,l) = (none,l)) : Fixed f := by
  have keep (r : Clause Nat) (hr : r ∈ f) : Backbone.row (table f,r) = some r := by
    have readings : r.map (fun l => Backbone.view (table f,l)) = r.map (fun l => (none,l)) := by
      apply List.map_congr_left
      intro l used
      exact view l (CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩)
    have noTrue (s : Clause Nat) :
        (s.map fun l => (none,l) : List Backbone.View).any (fun v => v.1 == some true) = false := by
      simp
    have allFree (s : Clause Nat) :
        ((s.map fun l => (none,l) : List Backbone.View).filter fun v => !v.1.isSome).map Prod.snd = s := by
      induction s with
      | nil => rfl
      | cons l ls ih => simpa using congrArg (List.cons l) ih
    simp only [Backbone.row,readings,Backbone.residual,noTrue,Bool.false_eq_true,ite_false,allFree,
      List.dedup_eq_self.mpr (normal r hr).1]
  have noChange (g : CNF Nat) (inside : g ⊆ f) : Backbone.rewrite (table f,g) = g := by
    induction g with
    | nil => rfl
    | cons r rest ih =>
      have here := inside List.mem_cons_self
      have remaining := ih fun _ h => inside (List.mem_cons_of_mem _ h)
      unfold Backbone.rewrite at remaining ⊢
      simp only [List.filterMap_cons,keep r here,List.filter_cons,(normal r here).2,Bool.not_false,ite_true]
      exact congrArg (List.cons r) remaining
  exact noChange f (fun _ h => h)

theorem fixed_without_short_rows {f : CNF Nat} (long : ∀ r ∈ f,2 < r.length)
    (distinct : ∀ r ∈ f,r.Nodup)
    (clean : ∀ r ∈ f,SignedPropagationSubstitution.tautology r = false) : Fixed f := by
  have empty : SourceTorso.binaryRows f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨present,short⟩ := SourceTorso.mem_binary.mp used
    exact (not_le_of_gt (long r present)) short
  have restore (a : Nat → Bool) : Backbone.restore (table f) a = a := by
    apply Backbone.restore_model (fun r hr => (SourceTorso.mem_binary.mp hr).2)
    rw [empty]
    rfl
  have read (x : Nat) : Backbone.lookup (table f,x) = (none,(x,true)) := by
    rcases hit : Backbone.lookup (table f,x) with ⟨known,⟨y,b⟩⟩
    cases known with
    | some fixed =>
      have impossible := congrFun (restore (fun _ => !fixed)) x
      cases fixed <;> simp [Backbone.restore,hit] at impossible
    | none =>
      have yes := congrFun (restore (fun _ => true)) x
      have sign : b = true := by simpa [Backbone.restore,hit,Literal.eval] using yes
      subst b
      by_cases same : y = x
      · subst y
        rfl
      · have impossible := congrFun (restore (fun z => decide (z = x))) x
        simp [Backbone.restore,hit,Literal.eval,same] at impossible
  apply fixed_of_identity_views (fun r used => ⟨distinct r used,clean r used⟩)
  rintro ⟨x,s⟩ _
  unfold Backbone.view
  rw [read]
  cases s <;> rfl

theorem close_of_fixed {f : CNF Nat} (stable : Fixed f) : close f = f := by
  rw [close,(rounds f _).2,iterate_of_fixed stable]

private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B C

private theorem literal_bits {f : CNF Nat} {a b : Literal Nat} (h : LitEdit f a b) :
    (L a).length ≤ (L b).length := by
  have le : a.1 ≤ b.1 := h.2.elim Nat.le_of_lt (fun e => e ▸ le_rfl)
  have size := length_encNat_mono le
  change (encPair encNat encBool a).length ≤ (encPair encNat encBool b).length
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

theorem quotient_bits (f : CNF Nat) : (C (quotient f)).length ≤ (C f).length := by
  have row {a b : Clause Nat} (edit : Contracts (LitEdit f) a b) : (R a).length ≤ (R b).length := by
    change (encList L a).length ≤ (encList L b).length
    rw [length_encList,length_encList]
    exact Contracts.sum_le (fun l => 2 * (L l).length+1) (fun h => by
      have le := literal_bits h
      omega) edit
  change (encList R (quotient f)).length ≤ (encList R f).length
  rw [length_encList,length_encList]
  exact Contracts.sum_le (fun r => 2 * (R r).length+1) (fun h => by
    have le := row h
    omega) (contracted f)

theorem tick_bits (s : Stage) : (S (tick s)).length ≤ (S s).length := by
  obtain ⟨done,f⟩ := s
  cases done
  · change (S (quotient f == f,quotient f)).length ≤ (S (false,f)).length
    simpa only [S,length_encPair,encBool_apply,List.length_singleton] using
      Nat.add_le_add_left (quotient_bits f) 3
  · exact le_rfl

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

theorem fuel_poly : ComputableInPolyTime fuel C encUnary := by
  have letters := (length_list L).comp (flatten L)
  exact unary_add' (length_list R) (unary_mul' letters (unary_add' letters (const 1)))

attribute [local irreducible] quotient in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let old := fst C C
  let next := snd C C
  have score := (beq next old).prod next
  have update := score.comp ((id' (encIn := C)).prod quotient_poly)
  exact ((fst B C).ite id' (update.comp (snd B C))).of_enc_eq (fun ⟨done,f⟩ => by cases done <;> rfl)

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close C C := by
  have trace := iterate_of_bounded_growth (encIn := C) (encState := S)
    fuel_poly ((const false (encOut := B)).prod (id' (encIn := C))) tick_poly
    (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact trace.snd'

def attempt (f : CNF Nat) : Option Bool := SourceBackdoor.attempt (close f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (SourceBackdoor.attempt_exact hit).trans (close_exact f)

theorem attempt_total_of_cover {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (cover : ∃ xs,SourceBackdoor.Cover (SourceBackdoor.supports (close f)) xs ∧
      xs.length ≤ SourceBackdoor.budget (close f)) : ∃ b,attempt f = some b :=
  SourceBackdoor.attempt_total (close_width width) cover

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => AliasQuotient.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => AliasQuotient.run_exact) hit

theorem run_preserves {f : CNF Nat} {b : Bool} (old : AliasQuotient.run f = some b) : run f = some b := by
  cases new : attempt f with
  | none => simp [run,new,old]
  | some r =>
    have eq : r = b := Bool.eq_iff_iff.mpr ((attempt_exact new).trans (AliasQuotient.run_exact old).symm)
    simp [run,new,eq]

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) := SourceBackdoor.attempt_poly.comp close_poly

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly AliasQuotient.run_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation
