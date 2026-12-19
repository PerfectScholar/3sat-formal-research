import ResidualPhaseChoiceRepairSynthesisExact

namespace CanonicalResidual.ProjectionWidth.SharedRelay

open Cslib.Logic.PL
open BinaryAffine (Lit)

abbrev Branch := Lit × Lit
abbrev Plan := List Branch × Clause Nat

def internal (p : Plan) : Clause Nat := p.1.map Prod.fst ++ p.1.map Prod.snd
def names (p : Plan) : List Nat := (internal p).map Prod.fst
def edge (b : Branch) : Clause Nat := [Unate.flip b.1,b.2]
def relay (endRow : Clause Nat) (b : Branch) : Clause Nat := Unate.flip b.2 :: endRow
def block (p : Plan) : CNF Nat := (p.1.map Prod.fst) :: (p.1.map edge ++ p.1.map (relay p.2))
def touches (ns : List Nat) (r : Clause Nat) : Bool := r.any fun l => ns.contains l.1
def frame (f : CNF Nat) (p : Plan) : CNF Nat := f.filter (fun r => !touches (names p) r)
def output (f : CNF Nat) (p : Plan) : CNF Nat := p.2 :: frame f p

def admissible (f : CNF Nat) (p : Plan) : Bool :=
  !p.1.isEmpty && (names p).dedup.length == (names p).length && !touches (names p) p.2 &&
    decide (p.2.length ≤ 3) && (block p).all f.contains &&
    f.all (fun r => !touches (names p) r || (block p).contains r) &&
    decide ((output f p).length < f.length)

def firstEdge (f : CNF Nat) (x : Lit) : Clause Nat :=
  (f.find? fun r => r.length == 2 && r.head? == some (Unate.flip x)).getD []

def mate (f : CNF Nat) (x : Lit) : Lit := (firstEdge f x).tail.headD (0,false)

def firstRelay (f : CNF Nat) (y : Lit) : Clause Nat :=
  (f.find? fun r => r.head? == some (Unate.flip y)).getD []

def candidate (f : CNF Nat) (r : Clause Nat) : Plan :=
  (r.map (fun x => (x,mate f x)),(firstRelay f (mate f (r.headD (0,false)))).tail)

def pick (f : CNF Nat) : Option (Clause Nat) := f.find? (fun r => admissible f (candidate f r))
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (fun r => output f (candidate f r))
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f
def refute (f : CNF Nat) : Option Bool := ChoiceRepair.Synthesis.refute (sweep f)

theorem touches_iff {ns : List Nat} {r : Clause Nat} :
    touches ns r = true ↔ ∃ l ∈ r, l.1 ∈ ns := by
  simp [touches,List.any_eq_true]

theorem admissible_spec {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    p.1 ≠ [] ∧ (names p).Nodup ∧ touches (names p) p.2 = false ∧ p.2.length ≤ 3 ∧ block p ⊆ f ∧
      (∀ r ∈ f, touches (names p) r = true → r ∈ block p) ∧ (output f p).length < f.length := by
  simp only [admissible,Bool.and_eq_true_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at pass
  rcases pass with ⟨⟨⟨⟨⟨⟨nonempty,nodup⟩,outside⟩,width⟩,old⟩,all⟩,smaller⟩
  refine ⟨nonempty,List.nodup_iff_length_dedup_eq.mpr nodup,outside,width,old,?_,smaller⟩
  intro r hr tagged
  have h := all r hr
  simp [tagged] at h
  exact h

theorem edge_eval (a : Nat → Bool) (x y : Lit) :
    (edge (x,y)).eval a = true ↔ a x.1 = x.2 → a y.1 = y.2 := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  cases b <;> cases hi : a i <;>
    simp [edge,Unate.flip,Clause.eval_cons,Clause.eval_nil,Literal.eval,hi]

theorem relay_eval (a : Nat → Bool) (q : Clause Nat) (b : Branch) :
    (relay q b).eval a = true ↔ a b.2.1 = b.2.2 → q.eval a = true := by
  rcases same : b.2 with ⟨v,t⟩
  cases t <;> cases hv : a v <;>
    simp [relay,same,Unate.flip,Clause.eval_cons,Literal.eval,hv]

private theorem frame_has_no_names {f : CNF Nat} {p : Plan} {r : Clause Nat} (hr : r ∈ frame f p)
    {l : Lit} (hl : l ∈ r) : l.1 ∉ names p := by
  intro touch
  have yes := touches_iff.mpr ⟨l,hl,touch⟩
  have no := (List.mem_filter.mp hr).2
  change (!touches (names p) r) = true at no
  simp [yes] at no

theorem clause_agrees {a b : Nat → Bool} {r : Clause Nat} (agree : ∀ l ∈ r, a l.1 = b l.1) :
    r.eval a = r.eval b := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact exists_congr (fun l => and_congr_right (fun hl => by rw [agree l hl]))

private theorem forced (p : Plan) (a : Nat → Bool) (unique : (names p).Nodup) :
    ∃ b : Nat → Bool, (∀ n, n ∉ names p → b n = a n) ∧ ∀ l ∈ internal p, b l.1 = l.2 := by
  let b (n : Nat) := ((internal p).find? (fun l => decide (l.1 = n))).elim (a n) Prod.snd
  have same {l k : Lit} (hl : l ∈ internal p) (hk : k ∈ internal p) (h : l.1 = k.1) : l = k :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique _ hl _ hk h
  refine ⟨b,?_,?_⟩
  · intro n nOutside
    cases seen : (internal p).find? (fun l => decide (l.1 = n)) with
    | none => simp [b,seen]
    | some k =>
      have id := of_decide_eq_true (List.find?_some (p := fun l : Lit => decide (l.1 = n)) seen)
      exact (nOutside (id ▸ List.mem_map_of_mem (f := Prod.fst) (List.mem_of_find?_eq_some seen))).elim
  · intro l hl
    cases seen : (internal p).find? (fun k => decide (k.1 = l.1)) with
    | none =>
      have misses := List.find?_eq_none.mp seen l hl
      simp at misses
    | some k =>
      have id := of_decide_eq_true (List.find?_some (p := fun k : Lit => decide (k.1 = l.1)) seen)
      have eq := same (List.mem_of_find?_eq_some seen) hl id
      simp [b,seen,eq]

theorem output_exact {f : CNF Nat} {p : Plan} (pass : admissible f p = true) (a : Nat → Bool) :
    (output f p).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ n, n ∉ names p → b n = a n := by
  obtain ⟨live,unique,outside,_,old,covered,_⟩ := admissible_spec pass
  have endOutside {l : Lit} (hl : l ∈ p.2) : l.1 ∉ names p := by
    intro h
    exact Bool.false_ne_true (outside.symm.trans (touches_iff.mpr ⟨l,hl,h⟩))
  have endSame {b : Nat → Bool} (agree : ∀ n, n ∉ names p → b n = a n) :
      p.2.eval b = p.2.eval a := clause_agrees (fun l hl => agree l.1 (endOutside hl))
  constructor
  · intro model
    obtain ⟨endLive,frameLive⟩ := Bool.and_eq_true_iff.mp model
    obtain ⟨b,agree,pins⟩ := forced p a unique
    have sourceTrue {x : Branch} (hx : x ∈ p.1) : b x.1.1 = x.1.2 :=
      pins _ (List.mem_append_left _ (List.mem_map_of_mem hx))
    have relayTrue {x : Branch} (hx : x ∈ p.1) : b x.2.1 = x.2.2 :=
      pins _ (List.mem_append_right _ (List.mem_map_of_mem hx))
    have endAtB : p.2.eval b = true := (endSame agree).trans endLive
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,agree⟩
    intro r hr
    cases touch : touches (names p) r with
    | false =>
      have kept : r ∈ frame f p := List.mem_filter.mpr ⟨hr,by simp [touch]⟩
      have eq := clause_agrees (fun l hl => agree l.1 (frame_has_no_names kept hl))
      exact eq.trans ((CNF.eval_eq_true_iff ..).mp frameLive r kept)
    | true =>
      rcases List.mem_cons.mp (covered r hr touch) with rfl | links
      · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil p.1 live
        exact (Clause.eval_eq_true_iff ..).mpr ⟨x.1,List.mem_map_of_mem hx,sourceTrue hx⟩
      · rcases List.mem_append.mp links with fromEdge | fromRelay
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp fromEdge
          exact (edge_eval b x.1 x.2).mpr (fun _ => relayTrue hx)
        · obtain ⟨x,_,rfl⟩ := List.mem_map.mp fromRelay
          exact (relay_eval b p.2 x).mpr (fun _ => endAtB)
  · rintro ⟨b,model,agree⟩
    have every := (CNF.eval_eq_true_iff ..).mp model
    have root := every (p.1.map Prod.fst) (old List.mem_cons_self)
    obtain ⟨l,hl,chosen⟩ := (Clause.eval_eq_true_iff ..).mp root
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    have atRelay := (edge_eval b x.1 x.2).mp (every (edge x)
      (old (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx))))) chosen
    have endAtB := (relay_eval b p.2 x).mp (every (relay p.2 x)
      (old (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx))))) atRelay
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(endSame agree).symm.trans endAtB,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have eq := clause_agrees (fun l hl => agree l.1 (frame_has_no_names hr hl))
    exact eq.symm.trans (every r (List.mem_filter.mp hr).1)

theorem output_sat {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    (output f p).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,good,_⟩ := (output_exact pass a).mp ok
    exact ⟨b,good⟩
  · rintro ⟨b,ok⟩
    exact ⟨b,(output_exact pass b).mpr ⟨b,ok,fun _ _ => rfl⟩⟩

theorem picked_admissible {f : CNF Nat} {r : Clause Nat} (found : pick f = some r) :
    admissible f (candidate f r) = true :=
  List.find?_some (p := fun row => admissible f (candidate f row)) found

theorem advance_exact (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [advance,h]
  | some r => exact (by
      simpa only [advance,h,Option.elim_some] using output_sat (picked_admissible h))

theorem advance_decreases {f : CNF Nat} (work : pick f ≠ none) :
    (advance f).length < f.length := by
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
  (ChoiceRepair.Synthesis.refute_exact answer).trans (not_congr (sweep_exact f))

end CanonicalResidual.ProjectionWidth.SharedRelay

#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.output_exact
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.sweep_terminal
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.refute_exact
