import ResidualPhaseSharedRelay

namespace CanonicalResidual.ProjectionWidth.RelayUnion

open Cslib.Logic.PL
open BinaryAffine (Lit)
open SharedRelay (Branch edge relay mate firstRelay touches touches_iff edge_eval relay_eval clause_agrees)

abbrev Arm := Branch × Clause Nat
abbrev Plan := List Arm

def internal (p : Plan) : Clause Nat := p.flatMap fun e => [e.1.1,e.1.2]
def names (p : Plan) : List Nat := (internal p).map Prod.fst
def boundary (p : Plan) : Clause Nat := (p.flatMap Prod.snd).dedup
def block (p : Plan) : CNF Nat :=
  (p.map fun e => e.1.1) :: (p.map (edge ∘ Prod.fst) ++ p.map fun e => relay e.2 e.1)

def taut (r : Clause Nat) : Bool := r.any fun l => r.contains (Unate.flip l)
def frame (f : CNF Nat) (p : Plan) : CNF Nat := f.filter (fun r => !touches (names p) r)
def output (f : CNF Nat) (p : Plan) : CNF Nat :=
  if taut (boundary p) then frame f p else boundary p :: frame f p

def admissible (f : CNF Nat) (p : Plan) : Bool :=
  !p.isEmpty && (names p).dedup.length == (names p).length && !touches (names p) (boundary p) &&
    (taut (boundary p) || decide ((boundary p).length ≤ 3)) && (block p).all f.contains &&
    f.all (fun r => !touches (names p) r || (block p).contains r) &&
    decide ((output f p).length < f.length)

def branchAt (f : CNF Nat) (x : Lit) : Arm :=
  let y := mate f x
  ((x,y),(firstRelay f y).tail)

def candidate (f : CNF Nat) (r : Clause Nat) : Plan := r.map (branchAt f)
def pick (f : CNF Nat) : Option (Clause Nat) := f.find? (fun r => admissible f (candidate f r))
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (fun r => output f (candidate f r))
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f
def refute (f : CNF Nat) : Option Bool := SharedRelay.refute (sweep f)

theorem admissible_spec {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    p ≠ [] ∧ (names p).Nodup ∧ touches (names p) (boundary p) = false ∧
    (taut (boundary p) = true ∨ (boundary p).length ≤ 3) ∧ block p ⊆ f ∧
    (∀ r ∈ f, touches (names p) r = true → r ∈ block p) ∧ (output f p).length < f.length := by
  simp only [admissible,Bool.and_eq_true_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  rcases pass with ⟨⟨⟨⟨⟨⟨nonempty,nodup⟩,outside⟩,width⟩,old⟩,all⟩,smaller⟩
  exact ⟨nonempty,List.nodup_iff_length_dedup_eq.mpr nodup,outside,width,old,
    fun r hr touch => (all r hr).resolve_left (by simp [touch]),smaller⟩

theorem boundary_mem {p : Plan} {l : Lit} : l ∈ boundary p ↔ ∃ e ∈ p, l ∈ e.2 := by
  simp only [boundary,List.mem_dedup,List.mem_flatMap]

theorem union_eval (p : Plan) (a : Nat → Bool) :
    (boundary p).eval a = true ↔ ∃ e ∈ p, e.2.eval a = true := by
  constructor
  · intro good
    obtain ⟨l,live,value⟩ := (Clause.eval_eq_true_iff ..).mp good
    obtain ⟨e,he,inEnd⟩ := boundary_mem.mp live
    exact ⟨e,he,(Clause.eval_eq_true_iff ..).mpr ⟨l,inEnd,value⟩⟩
  · rintro ⟨e,he,good⟩
    obtain ⟨l,live,value⟩ := (Clause.eval_eq_true_iff ..).mp good
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,boundary_mem.mpr ⟨e,he,live⟩,value⟩

theorem taut_eval {r : Clause Nat} (hit : taut r = true) (a : Nat → Bool) : r.eval a = true := by
  obtain ⟨l,hl,other⟩ := List.any_eq_true.mp hit
  have hc := List.contains_iff_mem.mp other
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases value : a l.1 = l.2
  · exact ⟨l,hl,value⟩
  · exact ⟨Unate.flip l,hc,by rcases l with ⟨n,s⟩; cases s <;> simpa [Unate.flip] using value⟩

theorem output_eval (f : CNF Nat) (p : Plan) (a : Nat → Bool) :
    (output f p).eval a = true ↔ (boundary p).eval a = true ∧ (frame f p).eval a = true := by
  by_cases hit : taut (boundary p) = true
  · simp [output,hit,taut_eval hit a]
  · simp [output,hit]

private theorem frame_has_no_names {f : CNF Nat} {p : Plan} {r : Clause Nat} (hr : r ∈ frame f p)
    {l : Lit} (hl : l ∈ r) : l.1 ∉ names p := by
  intro tag
  have h := (List.mem_filter.mp hr).2
  change (!touches (names p) r) = true at h
  simp [touches_iff.mpr ⟨l,hl,tag⟩] at h

private theorem assign {ls : Clause Nat} (unique : (ls.map Prod.fst).Nodup) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ n, n ∉ ls.map Prod.fst → b n = a n) ∧ ∀ l ∈ ls, b l.1 = l.2 := by
  let b (n : Nat) := (ls.find? (fun l => decide (l.1 = n))).elim (a n) Prod.snd
  have same {l k : Lit} (hl : l ∈ ls) (hk : k ∈ ls) (eq : l.1 = k.1) : l = k :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique _ hl _ hk eq
  refine ⟨b,?_,?_⟩
  · intro n nOutside
    cases seen : ls.find? (fun l => decide (l.1 = n)) with
    | none => simp [b,seen]
    | some k =>
      have id := of_decide_eq_true (List.find?_some (p := fun l : Lit => decide (l.1 = n)) seen)
      exact (nOutside (id ▸ List.mem_map_of_mem (f := Prod.fst) (List.mem_of_find?_eq_some seen))).elim
  · intro l hl
    cases seen : ls.find? (fun k => decide (k.1 = l.1)) with
    | none =>
      have misses := List.find?_eq_none.mp seen l hl
      simp at misses
    | some k =>
      have id := of_decide_eq_true (List.find?_some (p := fun k : Lit => decide (k.1 = l.1)) seen)
      have eq := same (List.mem_of_find?_eq_some seen) hl id
      simp [b,seen,eq]

private def requested (a : Nat → Bool) (e : Arm) : Clause Nat :=
  if e.2.eval a then [e.1.1,e.1.2] else [Unate.flip e.1.1,Unate.flip e.1.2]

private theorem request_names (p : Plan) (a : Nat → Bool) :
    (p.flatMap (requested a)).map Prod.fst = names p := by
  simp only [names,internal,List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  cases value : e.2.eval a <;> simp [requested,value,Unate.flip]

private theorem chosen_values (p : Plan) (a : Nat → Bool) (unique : (names p).Nodup) :
    ∃ b : Nat → Bool, (∀ n, n ∉ names p → b n = a n) ∧
      ∀ e ∈ p, (b e.1.1.1 = e.1.1.2 ↔ e.2.eval a = true) ∧ (b e.1.2.1 = e.1.2.2 ↔ e.2.eval a = true) := by
  have distinct : ((p.flatMap (requested a)).map Prod.fst).Nodup := request_names p a ▸ unique
  obtain ⟨b,outside,inside⟩ := assign distinct a
  rw [request_names p a] at outside
  refine ⟨b,outside,fun e he => ?_⟩
  have assigned {l : Lit} (hl : l ∈ requested a e) : b l.1 = l.2 :=
    inside l (List.mem_flatMap.mpr ⟨e,he,hl⟩)
  cases value : e.2.eval a
  · have left : b e.1.1.1 = !e.1.1.2 := assigned (l := Unate.flip e.1.1) (by simp [requested,value])
    have right : b e.1.2.1 = !e.1.2.2 := assigned (l := Unate.flip e.1.2) (by simp [requested,value])
    simp [left,right]
  · have left := assigned (l := e.1.1) (by simp [requested,value])
    have right := assigned (l := e.1.2) (by simp [requested,value])
    simp [left,right]

theorem output_exact_of_coverage {f : CNF Nat} {p : Plan}
    (unique : (names p).Nodup) (unshared : touches (names p) (boundary p) = false)
    (old : block p ⊆ f) (covered : ∀ r ∈ f, touches (names p) r = true → r ∈ block p)
    (a : Nat → Bool) :
    (output f p).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ n, n ∉ names p → b n = a n := by
  have endOutside {e : Arm} (he : e ∈ p) {l : Lit} (hl : l ∈ e.2) : l.1 ∉ names p := by
    intro h
    exact Bool.false_ne_true (unshared.symm.trans
      (touches_iff.mpr ⟨l,boundary_mem.mpr ⟨e,he,hl⟩,h⟩))
  have sameEnd {b : Nat → Bool} (agree : ∀ n, n ∉ names p → b n = a n) {e : Arm} (he : e ∈ p) :
      e.2.eval b = e.2.eval a := clause_agrees (fun l hl => agree l.1 (endOutside he hl))
  rw [output_eval]
  constructor
  · rintro ⟨boundaryTrue,frameTrue⟩
    obtain ⟨e,he,eTrue⟩ := (union_eval p a).mp boundaryTrue
    obtain ⟨b,agree,inside⟩ := chosen_values p a unique
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,agree⟩
    intro r hr
    cases tagged : touches (names p) r with
    | false =>
      have kept : r ∈ frame f p := List.mem_filter.mpr ⟨hr,by simp [tagged]⟩
      have same := clause_agrees (fun l hl => agree l.1 (frame_has_no_names kept hl))
      exact same.trans ((CNF.eval_eq_true_iff ..).mp frameTrue r kept)
    | true =>
      rcases List.mem_cons.mp (covered r hr tagged) with rfl | links
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨e.1.1,List.mem_map_of_mem he,(inside e he).1.mpr eTrue⟩
      · rcases List.mem_append.mp links with fromEdge | fromRelay
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp fromEdge
          exact (edge_eval b j.1.1 j.1.2).mpr ((inside j hj).1.trans (inside j hj).2.symm).mp
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp fromRelay
          exact (relay_eval b j.2 j.1).mpr (fun on => (sameEnd agree hj).trans ((inside j hj).2.mp on))
  · rintro ⟨b,model,agree⟩
    have every := (CNF.eval_eq_true_iff ..).mp model
    have root := every (p.map fun e => e.1.1) (old List.mem_cons_self)
    obtain ⟨l,hl,chosen⟩ := (Clause.eval_eq_true_iff ..).mp root
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
    have atRelay := (edge_eval b e.1.1 e.1.2).mp (every (edge e.1)
      (old (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he))))) chosen
    have endAtB := (relay_eval b e.2 e.1).mp (every (relay e.2 e.1)
      (old (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))))) atRelay
    refine ⟨(union_eval p a).mpr ⟨e,he,(sameEnd agree he).symm.trans endAtB⟩,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have same := clause_agrees (fun l hl => agree l.1 (frame_has_no_names hr hl))
    exact same.symm.trans (every r (List.mem_filter.mp hr).1)

theorem output_exact {f : CNF Nat} {p : Plan} (pass : admissible f p = true) (a : Nat → Bool) :
    (output f p).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ n, n ∉ names p → b n = a n := by
  obtain ⟨_,unique,unshared,_,old,covered,_⟩ := admissible_spec pass
  exact output_exact_of_coverage unique unshared old covered a

theorem output_sat {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    (output f p).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,good,_⟩ := (output_exact pass a).mp ok
    exact ⟨b,good⟩
  · rintro ⟨b,ok⟩
    exact ⟨b,(output_exact pass b).mpr ⟨b,ok,fun _ _ => rfl⟩⟩

theorem output_width {f : CNF Nat} {p : Plan} (pass : admissible f p = true)
    (wide : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ output f p, r.length ≤ 3 := by
  intro r hr
  by_cases hit : taut (boundary p) = true
  · simp only [output,hit,ite_true] at hr
    exact wide r (List.mem_filter.mp hr).1
  · simp only [output,ite_eq_right hit] at hr
    rcases List.mem_cons.mp hr with rfl | kept
    · exact ((admissible_spec pass).2.2.2.1).resolve_left hit
    · exact wide r (List.mem_filter.mp kept).1

theorem picked_admissible {f : CNF Nat} {r : Clause Nat} (found : pick f = some r) :
    admissible f (candidate f r) = true :=
  List.find?_some (p := fun row => admissible f (candidate f row)) found

theorem advance_exact (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some] using output_sat (picked_admissible h)

theorem advance_decreases {f : CNF Nat} (work : pick f ≠ none) : (advance f).length < f.length := by
  cases h : pick f with
  | none => exact (work h).elim
  | some r =>
    rw [advance,h]
    exact (admissible_spec (picked_admissible h)).2.2.2.2.2.2

theorem sweep_exact (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (advance^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact loop _

theorem sweep_terminal (f : CNF Nat) : pick (sweep f) = none := by
  have stable {g : CNF Nat} (h : pick g = none) (n : Nat) : advance^[n] g = g := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply',ih,advance,h]
  have after (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : pick (advance^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      subst g
      rfl
    | succ n ih =>
      by_cases done : pick g = none
      · rwa [stable done]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have fewer := advance_decreases done; omega)
  exact after _ _ le_rfl

theorem refute_exact {f : CNF Nat} {b : Bool} (answer : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable :=
  (SharedRelay.refute_exact answer).trans (not_congr (sweep_exact f))

end CanonicalResidual.ProjectionWidth.RelayUnion

#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.output_exact
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.output_width
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.refute_exact
