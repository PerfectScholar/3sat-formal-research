import ResidualImplicationBatchRepair

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (Oracle build precedes)
open GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

abbrev Pair := Literal Nat × Literal Nat

def movePair (q : Plan) (a : Word) (pair : Pair) : Word :=
  q.1.2.filter (reviseAll q.2 [pair.1,pair.2] a.contains)

def pairLegal (q : Plan) (a : Word) (pair : Pair) : Bool :=
  ProjectedPins.Shared.check q.2 [pair.1,pair.2] && keeps q.1.1 a (movePair q a pair)

def lostRow (f : CNF Nat) (a b : Word) : Option (Clause Nat) :=
  f.find? (fun r => r.eval a.contains && !r.eval b.contains)

def eligible (o : Oracle) (lost : Option (Clause Nat)) (s : Literal Nat) : Bool :=
  lost.elim true (fun r => r.any (precedes o s))

def catalog (q : Plan) : Clause Nat :=
  q.1.2.flatMap (fun v => [(v,false),(v,true)])

def secondAt (q : Plan) (a : Word) (l : Literal Nat) : Option (Literal Nat) :=
  let lost := lostRow q.1.1 a (move q a l)
  (catalog q).find? (fun s => eligible q.2 lost s && pairLegal q a (l,s))

def pick (q : Plan) (a : Word) (r : Clause Nat) : Option Pair :=
  r.findSome? (fun l => (secondAt q a l).map (l, ·))

def advance (q : Plan) (a : Word) : Word :=
  match q.1.1.find? (fun r => !r.eval a.contains) with
  | none => a
  | some r =>
    match r.find? (legal q a) with
    | some l => move q a l
    | none => (pick q a r).elim a (movePair q a)

private theorem names_left {f p : CNF Nat} {v : Nat} (used : v ∈ f.vars) : v ∈ names f p :=
  CNF.mem_distinctVars.mpr (by simpa only [CNF.vars_append] using List.mem_append_left p.vars used)

private theorem names_right {f p : CNF Nat} {v : Nat} (used : v ∈ p.vars) : v ∈ names f p :=
  CNF.mem_distinctVars.mpr (by simpa only [CNF.vars_append] using List.mem_append_right f.vars used)

private theorem row_scope {f p : CNF Nat} {r : Clause Nat} (used : r ∈ f) {l : Literal Nat}
    (hl : l ∈ r) : l.1 ∈ names f p :=
  names_left (CNF.mem_vars.mpr ⟨r,used,l.2,by simpa using hl⟩)

theorem catalog_mem {q : Plan} {s : Literal Nat} : s ∈ catalog q ↔ s.1 ∈ q.1.2 := by
  rcases s with ⟨v,b⟩
  cases b <;> simp [catalog,List.mem_flatMap]

theorem movePair_reads (f p : CNF Nat) (a : Word) (l s : Literal Nat) (v : Nat)
    (used : v ∈ names f p) :
    (movePair (plan f p) a (l,s)).contains v = reviseAll (build p) [l,s] a.contains v := by
  apply Bool.eq_iff_iff.mpr
  simp [movePair,plan,List.mem_filter,used]

theorem legal_pair_model {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true)
    {l s : Literal Nat} (left : l.1 ∈ names f p) (right : s.1 ∈ names f p)
    (ready : pairLegal (plan f p) a (l,s) = true) :
    PinnedAll p [l,s] (movePair (plan f p) a (l,s)).contains := by
  have feasible : ∃ b, PinnedAll p [l,s] b := (pins_exact thin [l,s]).mp (Bool.and_eq_true_iff.mp ready).1
  obtain ⟨b,fits⟩ := feasible
  have restored := reviseAll_pinned thin model fits
  constructor
  · exact (CNF.eval_congr (fun v hv => movePair_reads f p a l s v (names_right (f := f) hv))).trans restored.1
  · intro t used
    have known : t.1 ∈ names f p := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact left
      · exact right
    exact (movePair_reads f p a l s t.1 known).trans (restored.2 t used)

theorem eligible_of_legal {f p : CNF Nat} (thin : Thin p) {a : Word} {l s : Literal Nat}
    (ready : pairLegal (plan f p) a (l,s) = true) :
    eligible (build p) (lostRow f a (move (plan f p) a l)) s = true := by
  cases searched : lostRow f a (move (plan f p) a l) with
  | none => rfl
  | some r =>
    change f.find? (fun t => t.eval a.contains && !t.eval (move (plan f p) a l).contains) = some r at searched
    have hr := List.mem_of_find?_eq_some searched
    have accepted := List.find?_some searched
    have hit := Bool.and_eq_true_iff.mp accepted
    have lost : r.eval (revise (build p) l a.contains) = false :=
      (Clause.eval_congr (fun v hv => move_reads f p a l v.1 (row_scope hr hv))).symm.trans
        (by simpa using hit.2)
    have keep := (keeps_exact ..).mp (Bool.and_eq_true_iff.mp ready).2 r hr hit.1
    have restored : r.eval (reviseAll (build p) [l,s] a.contains) = true :=
      (Clause.eval_congr (fun v hv => movePair_reads f p a l s v.1 (row_scope hr hv))).symm.trans keep
    obtain ⟨b,model⟩ := (pins_exact thin [l,s]).mp (Bool.and_eq_true_iff.mp ready).1
    exact List.any_eq_true.mpr (restored_clause_requires_seed thin model lost restored)

theorem secondAt_sound {q : Plan} {a : Word} {l s : Literal Nat} (picked : secondAt q a l = some s) :
    s ∈ catalog q ∧ pairLegal q a (l,s) = true := by
  change (catalog q).find? (fun t => eligible q.2 (lostRow q.1.1 a (move q a l)) t &&
    pairLegal q a (l,t)) = some s at picked
  have passed := List.find?_some picked
  exact ⟨List.mem_of_find?_eq_some picked,(Bool.and_eq_true_iff.mp passed).2⟩

theorem secondAt_complete {f p : CNF Nat} (thin : Thin p) {a : Word} {l s : Literal Nat}
    (seen : s ∈ catalog (plan f p)) (ready : pairLegal (plan f p) a (l,s) = true) :
    (secondAt (plan f p) a l).isSome = true := by
  cases selected : secondAt (plan f p) a l with
  | some t => rfl
  | none =>
    exact ((List.find?_eq_none.mp selected) s seen
      (Bool.and_eq_true_iff.mpr ⟨eligible_of_legal thin ready,ready⟩)).elim

theorem pick_sound {q : Plan} {a : Word} {r : Clause Nat} {pair : Pair}
    (picked : pick q a r = some pair) : pair.1 ∈ r ∧ pair.2 ∈ catalog q ∧ pairLegal q a pair = true := by
  induction r with
  | nil => simp [pick] at picked
  | cons l r ih =>
    cases h : secondAt q a l with
    | none =>
      have tail : pick q a r = some pair := by simpa [pick,h] using picked
      obtain ⟨seen,used,legal⟩ := ih tail
      exact ⟨List.mem_cons_of_mem _ seen,used,legal⟩
    | some s =>
      have eq : (l,s) = pair := by simpa [pick,h] using picked
      subst pair
      exact ⟨List.mem_cons_self,(secondAt_sound h).1,(secondAt_sound h).2⟩

theorem pick_complete {f p : CNF Nat} (thin : Thin p) {a : Word} {r : Clause Nat} {l s : Literal Nat}
    (first : l ∈ r) (second : s ∈ catalog (plan f p))
    (ready : pairLegal (plan f p) a (l,s) = true) :
    (pick (plan f p) a r).isSome = true := by
  induction r with
  | nil => simp at first
  | cons t r ih =>
    cases chosen : secondAt (plan f p) a t with
    | some x => simp [pick,chosen]
    | none =>
      rcases List.mem_cons.mp first with same | tail
      · subst t
        have yes := secondAt_complete thin second ready
        rw [chosen] at yes
        contradiction
      · simpa only [pick,List.findSome?_cons,chosen,Option.map_none] using ih tail

theorem advance_cases (q : Plan) (a : Word) :
    advance q a = Repair.step q a ∨
    ∃ r ∈ q.1.1, r.eval a.contains = false ∧
      ∃ pair : Pair, pair.1 ∈ r ∧ pair.2 ∈ catalog q ∧ pairLegal q a pair = true ∧
        advance q a = movePair q a pair := by
  cases miss : q.1.1.find? (fun r => !r.eval a.contains) with
  | none => exact Or.inl (by simp [advance,Repair.step,miss])
  | some r =>
    cases single : r.find? (legal q a) with
    | some l => exact Or.inl (by simp [advance,Repair.step,miss,single])
    | none =>
      cases hit : pick q a r with
      | none => exact Or.inl (by simp [advance,Repair.step,miss,single,hit])
      | some pair =>
        obtain ⟨left,right,ready⟩ := pick_sound hit
        exact Or.inr ⟨r,List.mem_of_find?_eq_some miss,
          (by simpa using List.find?_some miss),pair,left,right,ready,by simp [advance,miss,single,hit]⟩

theorem advance_sublist {q : Plan} {a : Word} (sub : a.Sublist q.1.2) :
    (advance q a).Sublist q.1.2 := by
  rcases advance_cases q a with same | ⟨_,_,_,_,_,_,_,update⟩
  · exact same.symm ▸ step_sublist sub
  · exact update.symm ▸ List.filter_sublist

theorem advance_keeps (q : Plan) (a : Word) : keeps q.1.1 a (advance q a) = true := by
  rcases advance_cases q a with same | ⟨_,_,_,_,_,_,ready,update⟩
  · exact same.symm ▸ step_keeps q a
  · exact update.symm ▸ (Bool.and_eq_true_iff.mp ready).2

theorem advance_fixed_of_model {q : Plan} {a : Word} (model : q.1.1.eval a.contains = true) :
    advance q a = a := by
  have found : q.1.1.find? (fun r => !r.eval a.contains) = none :=
    List.find?_eq_none.mpr fun r hr => by simp [(CNF.eval_eq_true_iff ..).mp model r hr]
  simp [advance,found]

theorem advance_model {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true) :
    p.eval (advance (plan f p) a).contains = true := by
  rcases advance_cases (plan f p) a with same | ⟨r,hr,_,⟨l,s⟩,hl,hs,ready,update⟩
  · exact same.symm ▸ step_model thin model
  · have left : l.1 ∈ names f p := names_left (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)
    exact update.symm ▸ (legal_pair_model thin model left (catalog_mem.mp hs) ready).1

theorem advance_increases {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true)
    (moves : advance (plan f p) a ≠ a) :
    (covered f a).length < (covered f (advance (plan f p) a)).length := by
  rcases advance_cases (plan f p) a with same | ⟨r,hr,miss,⟨l,s⟩,hl,hs,ready,update⟩
  · rw [same] at moves ⊢
    exact step_increases thin model moves
  · have left : l.1 ∈ names f p := names_left (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)
    have filled : r.eval (advance (plan f p) a).contains = true := by
      rw [update]
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨l,hl,(legal_pair_model thin model left (catalog_mem.mp hs) ready).2 l List.mem_cons_self⟩
    have keep := (keeps_exact ..).mp (advance_keeps (plan f p) a)
    have sub : (covered f a).Sublist (covered f (advance (plan f p) a)) := by
      apply List.sublist_filter_iff.mpr
      exact ⟨covered f a,List.filter_sublist,(List.filter_eq_self.mpr (fun t ht => by
        obtain ⟨used,yes⟩ := List.mem_filter.mp ht
        exact keep t used yes)).symm⟩
    have unequal : covered f a ≠ covered f (advance (plan f p) a) := by
      intro eq
      have there : r ∈ covered f (advance (plan f p) a) := List.mem_filter.mpr ⟨hr,filled⟩
      rw [← eq] at there
      exact Bool.false_ne_true (miss.symm.trans (List.mem_filter.mp there).2)
    exact Nat.lt_of_le_of_ne sub.length_le (fun eq => unequal (sub.eq_of_length eq))

def extraRounds (f p : CNF Nat) (n : Nat) : Word :=
  (advance (plan f p))^[n] (Repair.repaired f p)

def finishRepairs (f p : CNF Nat) : Word := extraRounds f p f.length

theorem extraRounds_sublist (f p : CNF Nat) (n : Nat) : (extraRounds f p n).Sublist (names f p) := by
  induction n with
  | zero => exact rounds_sublist f p f.length
  | succ n ih =>
    rw [extraRounds,Function.iterate_succ_apply']
    exact advance_sublist (q := plan f p) ih

theorem solved_stays {f p : CNF Nat} {a : Word} (model : f.eval a.contains = true) (n : Nat) :
    (advance (plan f p))^[n] a = a := Function.iterate_fixed (advance_fixed_of_model (q := plan f p) model) n

theorem finishRepairs_fixed (f : CNF Nat) {p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable) :
    advance (plan f p) (finishRepairs f p) = finishRepairs f p := by
  have stops (n : Nat) (a : Word) (model : p.eval a.contains = true)
      (room : f.length ≤ (covered f a).length + n) :
      advance (plan f p) (((advance (plan f p))^[n]) a) = (((advance (plan f p))^[n]) a) := by
    induction n generalizing a with
    | zero =>
      change advance (plan f p) a = a
      by_contra moves
      have grew := advance_increases thin model moves
      have bound : (covered f (advance (plan f p) a)).length ≤ f.length := List.length_filter_le ..
      omega
    | succ n ih =>
      by_cases fixed : advance (plan f p) a = a
      · rwa [Function.iterate_fixed fixed]
      · have grew := advance_increases thin model fixed
        rw [Function.iterate_succ_apply]
        exact ih _ (advance_model thin model) (by omega)
  exact stops f.length (Repair.repaired f p) (rounds_model f thin sat f.length) (by omega)

def checkPair (f p : CNF Nat) : Bool :=
  TwoSAT.solve p && f.eval (finishRepairs f p).contains

theorem checkPair_sound {f p : CNF Nat} (yes : checkPair f p = true) : f.Satisfiable :=
  ⟨(finishRepairs f p).contains,(Bool.and_eq_true_iff.mp yes).2⟩

theorem checkPair_extends {f p : CNF Nat} (yes : Repair.check f p = true) : checkPair f p = true := by
  obtain ⟨live,model⟩ := Bool.and_eq_true_iff.mp yes
  have stays : finishRepairs f p = Repair.repaired f p := solved_stays (p := p) model f.length
  exact Bool.and_eq_true_iff.mpr ⟨live,stays.symm ▸ model⟩

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch
