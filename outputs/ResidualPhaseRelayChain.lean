import ResidualPhaseRelayUnion
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.ProjectionWidth.RelayChain

open Cslib.Logic.PL
open BinaryAffine (Lit)
open RelayUnion (Plan Arm names boundary block taut frame union_eval taut_eval)
open SharedRelay (touches touches_iff clause_agrees edge relay)

def split : List Nat → Clause Nat → CNF Nat
  | n :: more, x :: y :: z :: w :: tail => [x,y,(n,true)] :: split more ((n,false) :: z :: w :: tail)
  | _, r => [r]

def reserve (ns : List Nat) : Clause Nat := ns.flatMap fun n => [(n,true),(n,false)]

theorem split_small (ns : List Nat) (r : Clause Nat) (wide : r.length ≤ 3) : split ns r = [r] := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> try rfl
    change tail.length+1+1+1+1 ≤ 3 at wide
    omega

private theorem long_row {r : Clause Nat} (long : ¬r.length ≤ 3) :
    ∃ x y z w tail, r = x :: y :: z :: w :: tail := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  · exact (long (by simp)).elim
  · exact (long (by simp)).elim
  · exact (long (by simp)).elim
  · exact (long (by simp)).elim
  · exact ⟨x,y,z,w,tail,rfl⟩

theorem split_width_count (ns : List Nat) (r : Clause Nat) (enough : r.length ≤ ns.length + 3) :
    (∀ c ∈ split ns r, c.length ≤ 3) ∧ (split ns r).length = max 1 (r.length-2) := by
  induction ns generalizing r with
  | nil =>
    change r.length ≤ 3 at enough
    refine ⟨fun c hc => ?_,?_⟩
    · have equal : c = r := List.mem_singleton.mp hc
      exact equal.symm ▸ enough
    · change 1 = max 1 (r.length-2)
      omega
  | cons n ns ih =>
    by_cases short : r.length ≤ 3
    · rw [split_small _ _ short]
      refine ⟨fun c hc => (List.mem_singleton.mp hc).symm ▸ short,?_⟩
      change 1 = max 1 (r.length-2)
      omega
    · obtain ⟨x,y,z,w,tail,rfl⟩ := long_row short
      have tailEnough : ((n,false) :: z :: w :: tail).length ≤ ns.length+3 := by
        simp only [List.length_cons] at enough ⊢
        omega
      obtain ⟨below,cnt⟩ := ih _ tailEnough
      constructor
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (by decide : 3 ≤ 3)
        · exact below c hc
      · change (split ns ((n,false) :: z :: w :: tail)).length+1 = _
        rw [cnt]
        simp only [List.length_cons]
        omega

theorem split_literals (ns : List Nat) (r : Clause Nat) :
    (split ns r).flatten.Subperm (r ++ reserve ns) := by
  induction ns generalizing r with
  | nil =>
    simpa [split,reserve] using (List.Subperm.refl r)
  | cons n ns ih =>
    by_cases short : r.length ≤ 3
    · rw [split_small _ _ short]
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
        (List.prefix_append r (reserve (n :: ns))).sublist.subperm
    · obtain ⟨x,y,z,w,tail,rfl⟩ := long_row short
      let rest : Clause Nat := z :: w :: tail
      let first : Clause Nat := [x,y,(n,true)]
      have joined := (List.Subperm.refl first).append (ih ((n,false) :: rest))
      have move : (first ++ ((n,false) :: rest) ++ reserve ns).Perm
          ((x :: y :: rest) ++ reserve (n :: ns)) := by
        have exchange := (List.perm_append_comm (l₁ := ([(n,true),(n,false)] : Clause Nat))
          (l₂ := rest)).append_right (reserve ns)
        simpa only [first,reserve,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc] using
          exchange.append_left [x,y]
      rw [split,List.flatten_cons]
      change (first ++ (split ns ((n,false) :: rest)).flatten).Subperm _
      exact joined.trans (by simpa only [List.append_assoc] using move.subperm)

theorem split_sound (ns : List Nat) (r : Clause Nat) (a : Nat → Bool)
    (pass : (split ns r).eval a = true) : r.eval a = true := by
  induction ns generalizing r with
  | nil => simpa [split] using pass
  | cons n ns ih =>
    by_cases short : r.length ≤ 3
    · simpa [split_small _ _ short] using pass
    · obtain ⟨x,y,z,w,tail,rfl⟩ := long_row short
      obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp pass
      have suffix := ih ((n,false) :: z :: w :: tail) remaining
      cases v : a n
      · have together : a x.1 = x.2 ∨ a y.1 = y.2 := by
          simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,v] using first
        rcases together with hx | hy
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨x,List.mem_cons_self,hx⟩
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨y,List.mem_cons_of_mem _ List.mem_cons_self,hy⟩
      · have negFalse : Literal.eval a (n,false) = false := by simp [Literal.eval,v]
        have live : Clause.eval a (z :: w :: tail) = true := by
          simpa only [Clause.eval_cons,negFalse,Bool.false_or] using suffix
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp live
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl),yes⟩

theorem split_lift (ns : List Nat) (r : Clause Nat) (a : Nat → Bool)
    (unique : ns.Nodup) (outside : ∀ l ∈ r, l.1 ∉ ns) (sat : r.eval a = true) :
    ∃ b : Nat → Bool, (split ns r).eval b = true ∧ ∀ n, n ∉ ns → b n = a n := by
  induction ns generalizing r a with
  | nil => exact ⟨a,by simpa [split] using sat,fun _ _ => rfl⟩
  | cons n ns ih =>
    by_cases short : r.length ≤ 3
    · exact ⟨a,by simpa [split_small _ _ short] using sat,fun _ _ => rfl⟩
    · obtain ⟨x,y,z,w,tail,rfl⟩ := long_row short
      let rest : Clause Nat := z :: w :: tail
      have safe (l : Lit) (inRow : l ∈ x :: y :: rest) : l.1 ≠ n ∧ l.1 ∉ ns := by
        simpa only [List.mem_cons,not_or] using outside l inRow
      let b := Function.update a n (rest.eval a)
      have atN : b n = rest.eval a := by simp [b]
      have agreement (l : Lit) (inRow : l ∈ x :: y :: rest) : b l.1 = a l.1 :=
        Function.update_of_ne (safe l inRow).1 _ _
      have sameRest : rest.eval b = rest.eval a := clause_agrees
        (fun l hl => agreement l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)))
      have last : Clause.eval b ((n,false) :: rest) = true := by
        rw [Clause.eval_cons,sameRest]
        cases h : rest.eval a <;> simp [Literal.eval,atN,h]
      have fresh (l : Lit) (hl : l ∈ (n,false) :: rest) : l.1 ∉ ns := by
        rcases List.mem_cons.mp hl with rfl | hl
        · exact (List.nodup_cons.mp unique).1
        · exact (safe l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))).2
      obtain ⟨c,correct,kept⟩ := ih _ b (List.nodup_cons.mp unique).2 fresh last
      have before (l : Lit) (hl : l ∈ ([x,y,(n,true)] : Clause Nat)) : c l.1 = b l.1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with eq | eq | eq
        · rw [eq]
          exact kept _ (safe x List.mem_cons_self).2
        · rw [eq]
          exact kept _ (safe y (List.mem_cons_of_mem _ List.mem_cons_self)).2
        · rw [eq]
          exact kept _ (List.nodup_cons.mp unique).1
      have first : Clause.eval b [x,y,(n,true)] = true := by
        have hx := agreement x List.mem_cons_self
        have hy := agreement y (List.mem_cons_of_mem _ List.mem_cons_self)
        have before : (Literal.eval a x || (Literal.eval a y || rest.eval a)) = true := sat
        change (Literal.eval b x || (Literal.eval b y || (Literal.eval b (n,true) || false))) = true
        simpa [Literal.eval,atN,hx,hy] using before
      refine ⟨c,Bool.and_eq_true_iff.mpr ⟨(clause_agrees before).trans first,correct⟩,?_⟩
      intro k hk
      have apart : k ≠ n ∧ k ∉ ns := by simpa only [List.mem_cons,not_or] using hk
      exact (kept _ apart.2).trans (Function.update_of_ne apart.1 _ _)

def isolated (f : CNF Nat) (p : Plan) : Bool :=
  !p.isEmpty && (names p).dedup.length == (names p).length && !touches (names p) (boundary p) &&
    (block p).all f.contains && f.all (fun r => !touches (names p) r || (block p).contains r)

def output (f : CNF Nat) (p : Plan) : CNF Nat :=
  if taut (boundary p) then frame f p else split (names p) (boundary p) ++ frame f p

def admissible (f : CNF Nat) (p : Plan) : Bool :=
  isolated f p && (taut (boundary p) || decide ((boundary p).length ≤ (names p).length+3)) &&
    decide ((output f p).length < f.length)

theorem isolated_spec {f : CNF Nat} {p : Plan} (pass : isolated f p = true) :
    p ≠ [] ∧ (names p).Nodup ∧ touches (names p) (boundary p) = false ∧ block p ⊆ f ∧
    (∀ r ∈ f, touches (names p) r = true → r ∈ block p) := by
  simp only [isolated,Bool.and_eq_true_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    beq_iff_eq,Bool.or_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  rcases pass with ⟨⟨⟨⟨live,unique⟩,outside⟩,found⟩,all⟩
  exact ⟨live,List.nodup_iff_length_dedup_eq.mpr unique,outside,found,
    fun r hr tagged => (all r hr).resolve_left (by simp [tagged])⟩

theorem admissible_spec {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    isolated f p = true ∧ (taut (boundary p) = true ∨ (boundary p).length ≤ (names p).length + 3) ∧
    (output f p).length < f.length := by
  simpa only [admissible,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq,and_assoc] using pass

private theorem frame_agrees {f : CNF Nat} {p : Plan} {a b : Nat → Bool}
    (agree : ∀ n, n ∉ names p → b n = a n) : (frame f p).eval b = (frame f p).eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro hr
  rw [clause_agrees (a := b) (b := a) (r := r) (by
    intro l hl
    apply agree
    intro tag
    have h := (List.mem_filter.mp hr).2
    change (!touches (names p) r) = true at h
    simp [touches_iff.mpr ⟨l,hl,tag⟩] at h)]

theorem output_exact {f : CNF Nat} {p : Plan} (isol : isolated f p = true) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (output f p).eval b = true ∧ ∀ n, n ∉ names p → b n = a n) ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ n, n ∉ names p → b n = a n := by
  obtain ⟨_,unique,outside,old,covered⟩ := isolated_spec isol
  have equivalent := RelayUnion.output_exact_of_coverage unique outside old covered a
  have fresh (l : Lit) (hl : l ∈ boundary p) : l.1 ∉ names p := by
    intro tag
    exact Bool.false_ne_true (outside.symm.trans (touches_iff.mpr ⟨l,hl,tag⟩))
  by_cases hit : taut (boundary p) = true
  · simp only [output,ite_eq_left hit]
    rw [← equivalent,RelayUnion.output,ite_eq_left hit]
    constructor
    · rintro ⟨b,good,agree⟩
      exact (frame_agrees agree).symm.trans good
    · exact fun good => ⟨a,good,fun _ _ => rfl⟩
  · rw [← equivalent,RelayUnion.output_eval,output,ite_eq_right hit]
    constructor
    · rintro ⟨b,good,agree⟩
      obtain ⟨localTrue,frameTrue⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using good)
      have boundaryTrue := split_sound (names p) (boundary p) b localTrue
      exact ⟨(clause_agrees (fun l hl => agree l.1 (fresh l hl))).symm.trans boundaryTrue,
        (frame_agrees agree).symm.trans frameTrue⟩
    · rintro ⟨holds,kept⟩
      obtain ⟨b,good,agree⟩ := split_lift (names p) (boundary p) a unique fresh holds
      refine ⟨b,?_,agree⟩
      rw [CNF.eval_append]
      exact Bool.and_eq_true_iff.mpr ⟨good,(frame_agrees agree).trans kept⟩

theorem output_sat {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    (output f p).Satisfiable ↔ f.Satisfiable := by
  have iso := (admissible_spec pass).1
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,hb,_⟩ := (output_exact iso a).mp ⟨a,good,fun _ _ => rfl⟩
    exact ⟨b,hb⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,hb,_⟩ := (output_exact iso a).mpr ⟨a,good,fun _ _ => rfl⟩
    exact ⟨b,hb⟩

theorem output_width {f : CNF Nat} {p : Plan} (pass : admissible f p = true)
    (wide : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ output f p, r.length ≤ 3 := by
  intro r hr
  by_cases hit : taut (boundary p) = true
  · rw [output,ite_eq_left hit] at hr
    exact wide r (List.mem_filter.mp hr).1
  · rw [output,ite_eq_right hit] at hr
    rcases List.mem_append.mp hr with chain | rest
    · exact (split_width_count _ _ ((admissible_spec pass).2.1.resolve_left hit)).1 r chain
    · exact wide r (List.mem_filter.mp rest).1

def pick (f : CNF Nat) : Option (Clause Nat) := f.find? (fun r => admissible f (RelayUnion.candidate f r))
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (fun r => output f (RelayUnion.candidate f r))
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f
def refute (f : CNF Nat) : Option Bool := RelayUnion.refute (sweep f)

theorem picked_admissible {f : CNF Nat} {r : Clause Nat} (found : pick f = some r) :
    admissible f (RelayUnion.candidate f r) = true :=
  List.find?_some (p := fun row => admissible f (RelayUnion.candidate f row)) found

theorem advance_exact (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some] using output_sat (picked_admissible h)

theorem advance_decreases {f : CNF Nat} (work : pick f ≠ none) : (advance f).length < f.length := by
  cases h : pick f with
  | none => exact (work h).elim
  | some r =>
    rw [advance,h]
    exact (admissible_spec (picked_admissible h)).2.2

theorem sweep_exact (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (advance^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact loop _

theorem refute_exact {f : CNF Nat} {b : Bool} (answer : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable :=
  (RelayUnion.refute_exact answer).trans (not_congr (sweep_exact f))

end CanonicalResidual.ProjectionWidth.RelayChain

#print axioms CanonicalResidual.ProjectionWidth.RelayChain.split_literals
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.output_exact
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.refute_exact
