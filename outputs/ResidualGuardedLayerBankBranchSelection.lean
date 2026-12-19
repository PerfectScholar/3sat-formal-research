import ResidualGuardedLayerBankBranch

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch

open Cslib.Logic.PL Cslib.Complexity Finset

def mixed (q : Query) : Names :=
  let pool := guardList q.2
  ((pool.filter fun l => pool.contains (opposite l)).map Prod.fst).dedup

theorem mixed_exact (q : Query) (v : Nat) :
    v ∈ mixed q ↔ (v,false) ∈ guardList q.2 ∧ (v,true) ∈ guardList q.2 := by
  constructor
  · intro used
    obtain ⟨⟨x,pol⟩,hit,same⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    have eq : x = v := same
    subst x
    obtain ⟨one,two⟩ := List.mem_filter.mp hit
    have other := List.contains_iff_mem.mp two
    cases pol
    · exact ⟨one,other⟩
    · exact ⟨other,one⟩
  · rintro ⟨negative,positive⟩
    exact List.mem_dedup.mpr (List.mem_map.mpr
      ⟨(v,false),List.mem_filter.mpr ⟨negative,List.contains_iff_mem.mpr positive⟩,rfl⟩)

theorem erased_guards {q : Query} {xs : Names} {l : Literal Nat} :
    l ∈ guardList (erase q xs).2 ↔ l ∈ guardList q.2 ∧ l.1 ∉ xs := by
  constructor
  · intro used
    obtain ⟨p,hit,row⟩ := List.mem_flatMap.mp used
    obtain ⟨old,inQ,rfl⟩ := List.mem_map.mp hit
    obtain ⟨c,hc,lit⟩ := List.mem_flatten.mp row
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have both : l ∈ r ∧ l.1 ∉ xs := by simpa [eraseRow,List.mem_filter] using lit
    exact ⟨List.mem_flatMap.mpr ⟨old,inQ,List.mem_flatten.mpr ⟨r,hr,both.1⟩⟩,both.2⟩
  · rintro ⟨hit,away⟩
    obtain ⟨p,inQ,row⟩ := List.mem_flatMap.mp hit
    obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp row
    have kept : l ∈ eraseRow xs r := by simp [eraseRow,List.mem_filter,lit,away]
    exact List.mem_flatMap.mpr ⟨p.map (eraseRow xs),List.mem_map_of_mem inQ,
      List.mem_flatten.mpr ⟨eraseRow xs r,List.mem_map_of_mem hr,kept⟩⟩

theorem mixed_required {q : Query} {xs : Names} {m : Assignment} (ok : Compatible (erase q xs) m) : mixed q ⊆ xs := by
  intro v used
  by_contra absent
  obtain ⟨negative,positive⟩ := (mixed_exact q v).mp used
  have n := ok.2 (v,false) (erased_guards.mpr ⟨negative,absent⟩)
  have p := ok.2 (v,true) (erased_guards.mpr ⟨positive,absent⟩)
  simp [Literal.eval] at n p
  exact Bool.false_ne_true (n.symm.trans p)

theorem mixed_minimum {q : Query} {xs : Names} {m : Assignment} (ok : Compatible (erase q xs) m) :
    (mixed q).length ≤ xs.length := by
  have cover : (mixed q).toFinset ⊆ xs.toFinset := fun _ used =>
    List.mem_toFinset.mpr (mixed_required ok (List.mem_toFinset.mp used))
  have bound := Finset.card_le_card cover
  have unique : (mixed q).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup unique] at bound
  exact bound.trans (List.toFinset_card_le xs)

theorem mixed_sufficient {q : Query} (vacant : q.1 = []) : ∃ m, Compatible (erase q (mixed q)) m := by
  let p := erase q (mixed q)
  let m (v : Nat) := (guardList p.2).contains (v,true)
  refine ⟨m,by simp [erase,vacant,PolarityChange.formula,CNF.IsHorn],?_⟩
  rintro ⟨v,pol⟩ used
  cases pol
  · have off : m v = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have plus : (v,true) ∈ guardList p.2 := List.contains_iff_mem.mp yes
      obtain ⟨neg,away⟩ := erased_guards.mp used
      exact away ((mixed_exact q v).mpr ⟨neg,(erased_guards.mp plus).1⟩)
    simp [Literal.eval,off]
  · have on : m v = true := List.contains_iff_mem.mpr used
    simp [Literal.eval,on]

theorem minimum_empty_exterior {q : Query} (vacant : q.1 = []) :
    IsLeast {n : Nat | ∃ xs : Names, xs.length = n ∧ ∃ m, Compatible (erase q xs) m} (mixed q).length := by
  refine ⟨⟨mixed q,rfl,mixed_sufficient vacant⟩,?_⟩
  rintro n ⟨xs,eq,m,shape⟩
  rw [← eq]
  exact mixed_minimum shape

abbrev Request := Query × Names

def requestBoard (p : Request) : CNF Nat := board (erase p.1 p.2)

def accept (k : Nat) (p : Request) : Option Bool :=
  if p.2.length ≤ k then
    let b := requestBoard p
    let ms := BinaryFrameMonomials.center b
    if b.eval ms.contains then some (search k p.1 p.2 ms) else none
  else none

theorem accept_exact {k : Nat} {p : Request} {b : Bool} (out : accept k p = some b) :
    b = true ↔ ∃ a, Holds p.1 a := by
  unfold accept at out
  split at out
  next few =>
    dsimp only at out
    split at out
    next good =>
      obtain rfl := Option.some.inj out
      exact search_exact few ((board_exact ..).mp good)
    next => contradiction
  next => contradiction

theorem accept_total {k : Nat} {p : Request} {m : Assignment} (few : p.2.length ≤ k)
    (ready : Compatible (erase p.1 p.2) m) : ∃ b, accept k p = some b := by
  let b := requestBoard p
  let ms := BinaryFrameMonomials.center b
  have sat : b.Satisfiable := ⟨m,(board_exact ..).mpr ready⟩
  have good : b.eval ms.contains = true := by
    rw [show ms.contains = TwoSAT.assignment b from BinaryFrameMonomials.center_reads b]
    exact TwoSAT.eval_assignment_of_satisfiable (board_width _) sat
  refine ⟨search k p.1 p.2 ms,?_⟩
  simp [accept,few,ms,b,show (requestBoard p).eval (BinaryFrameMonomials.center (requestBoard p)).contains = true from good]

def solve (k : Nat) (q : Query) : Option Bool :=
  let p := normalize q
  accept k (p,mixed p)

def checked (k : Nat) (p : CNF Nat × Query) : Option Bool :=
  if p.1 == source p.2 then solve k p.2 else none

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (out : solve k q = some b) :
    b = true ↔ (source q).Satisfiable :=
  (accept_exact out).trans ((exists_congr (normalize_exact q)).trans (source_sat q).symm)

theorem solve_empty_exterior {k : Nat} {q : Query} (vacant : q.1 = []) (bound : (mixed (normalize q)).length ≤ k) :
    ∃ b, solve k q = some b := by
  obtain ⟨m,ready⟩ := mixed_sufficient (q := normalize q) vacant
  exact accept_total (p := (normalize q,mixed (normalize q))) bound ready

theorem checked_exact {k : Nat} {p : CNF Nat × Query} {b : Bool} (out : checked k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at out
  split at out
  · rename_i has
    rw [beq_iff_eq.mp has]
    exact solve_exact out
  · contradiction

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch
