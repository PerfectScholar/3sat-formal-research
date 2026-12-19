import ResidualGuardedLayerQuotientRecovery
import ResidualProjectedPinsSharedOracle

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query accepts splitRows)
open GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open GuardedPrivateBinaryPackets (narrow narrow_exact)

set_option maxHeartbeats 480000
set_option maxRecDepth 23000

abbrev Work := Block × CNF Nat

def unavoidable (o : Oracle) (r : Clause Nat) : Bool :=
  r.all fun l => !ProjectedPins.Shared.check o [l]

def possible (o : Oracle) (r : Clause Nat) : Bool :=
  ProjectedPins.Shared.check o (r.map Std.Sat.Literal.negate)

def mustRows (o : Oracle) (b : Block) : CNF Nat :=
  (b.filter fun r => unavoidable o r.1).map Prod.snd

def mayRows (o : Oracle) (b : Block) : CNF Nat :=
  (b.filter fun r => possible o r.1).map Prod.snd

theorem pins_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (p : Clause Nat) :
    ProjectedPins.Shared.check (build g) p = true ↔
      ∃ x : Assignment,g.eval x = true ∧ ∀ l ∈ p,x l.1 = l.2 := by
  rw [ProjectedPins.Shared.pairwise_extend thin,ProjectedPins.viable_exact thin]

theorem unavoidable_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (r : Clause Nat) :
    unavoidable (build g) r = true ↔ ∀ x : Assignment,g.eval x = true → r.eval x = false := by
  constructor
  · intro all x base
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,used,here⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have hit := (pins_exact thin [l]).mpr ⟨x,base,by simpa using here⟩
    have no := List.all_eq_true.mp all l used
    simp [hit] at no
  · intro never
    apply List.all_eq_true.mpr
    intro l used
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro hit
    obtain ⟨x,base,here⟩ := (pins_exact thin [l]).mp hit
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,here _ (by simp)⟩
    exact Bool.noConfusion ((never x base).symm.trans yes)

theorem possible_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (r : Clause Nat) :
    possible (build g) r = true ↔ ∃ x : Assignment,g.eval x = true ∧ r.eval x = false := by
  rw [possible,pins_exact thin]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  have sign (l : Literal Nat) : x l.negate.1 = l.negate.2 ↔ x l.1 ≠ l.2 := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : x v <;> simp [Std.Sat.Literal.negate,h]
  rw [List.forall_mem_map]
  simp only [sign]
  constructor
  · intro no
    apply Bool.eq_false_of_not_eq_true
    rintro yes
    obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact no l used bit
  · intro no l used bit
    exact Bool.noConfusion (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,bit⟩))

theorem must_sound {g : CNF Nat} {b : Block} (thin : ∀ r ∈ g,r.length ≤ 2)
    {x a : Assignment} (base : g.eval x = true) (model : accepts b x a) :
    (mustRows (build g) b).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨r,kept,rfl⟩ := List.mem_map.mp used
  obtain ⟨hr,forced⟩ := List.mem_filter.mp kept
  have off := (unavoidable_exact thin _).mp forced x base
  exact (model r hr).resolve_left (by simp [off])

theorem may_sound {g : CNF Nat} {b : Block} (thin : ∀ r ∈ g,r.length ≤ 2)
    {x a : Assignment} (base : g.eval x = true) (model : (mayRows (build g) b).eval a = true) :
    accepts b x a := by
  intro r used
  by_cases yes : r.1.eval x = true
  · exact Or.inl yes
  · have possible_ := (possible_exact thin _).mpr ⟨x,base,Bool.eq_false_of_not_eq_true yes⟩
    exact Or.inr ((CNF.eval_eq_true_iff ..).mp model r.2
      (List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.mpr ⟨used,possible_⟩)))

def assume (g : CNF Nat) (c : Clause Nat) : CNF Nat := AffineCertificate.assumptions c ++ g

theorem assume_width {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (c : Clause Nat) :
    ∀ r ∈ assume g c,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with pins | body
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pins
    simp
  · exact thin r body

abbrev PrivateBinary (b : Block) := ∀ r ∈ b,r.2.length ≤ 2

private theorem solver_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) :
    TwoSAT.solve g = true ↔ g.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]

def refuted (b : Block) (g : CNF Nat) (c : Clause Nat) : Bool :=
  !TwoSAT.solve (mustRows (build (assume g c)) b)

theorem refuted_sound {b : Block} {g : CNF Nat} {c : Clause Nat}
    (hidden : PrivateBinary b) (thin : ∀ r ∈ g,r.length ≤ 2)
    (yes : refuted b g c = true) {x a : Assignment} (base : g.eval x = true) (model : accepts b x a) :
    c.eval x = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have pinned : (assume g c).eval x = true := by
    simp [assume,CNF.eval_append,AffineCertificate.assumptions_false bad,base]
  have width : ∀ r ∈ mustRows (build (assume g c)) b,r.length ≤ 2 := by
    intro r used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    exact hidden row (List.mem_filter.mp hr).1
  have possible_ := (solver_exact width).mpr ⟨a,must_sound (assume_width thin c) pinned model⟩
  simp [refuted,possible_] at yes

def certifies (b : Block) (g : CNF Nat) (c : Clause Nat) : Bool :=
  let query := assume g c
  TwoSAT.solve query && TwoSAT.solve (mayRows (build query) b)

theorem certifies_sound {b : Block} {g : CNF Nat} {c : Clause Nat}
    (hidden : PrivateBinary b) (thin : ∀ r ∈ g,r.length ≤ 2)
    (ok : certifies b g c = true) : ∃ x a,accepts b x a := by
  have width : ∀ r ∈ mayRows (build (assume g c)) b,r.length ≤ 2 := by
    intro r used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    exact hidden row (List.mem_filter.mp hr).1
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,base⟩ := (solver_exact (assume_width thin c)).mp first
  obtain ⟨a,model⟩ := (solver_exact width).mp second
  exact ⟨x,a,may_sound (assume_width thin c) base model⟩

def pool (q : Query) : CNF Nat := BinaryCoreSummary.catalog q.2
def work (q : Query) : Work := (splitRows q,pool q)

def step (p : Work) (old : CNF Nat) : CNF Nat :=
  p.2.filter fun c => old.contains c || refuted p.1 old c

theorem step_sublist (p : Work) (old : CNF Nat) : (step p old).Sublist p.2 := List.filter_sublist

theorem step_keeps {p : Work} {old : CNF Nat} (sub : old.Sublist p.2) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,sub,(List.filter_eq_self.mpr ?_).symm⟩
  intro r used
  exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))

def rounds (q : Query) (n : Nat) : CNF Nat := (step (work q))^[n] []

def close (q : Query) : CNF Nat := rounds q (pool q).length

theorem rounds_sublist (q : Query) (n : Nat) : (rounds q n).Sublist (pool q) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sublist .. 

theorem pool_width (q : Query) {r : Clause Nat} (used : r ∈ pool q) : r.length ≤ 2 :=
  ((BinaryCoreSummary.catalog_spec _ _).mp used).1

theorem rounds_width (q : Query) (n : Nat) : ∀ r ∈ rounds q n,r.length ≤ 2 :=
  fun _ used => pool_width q ((rounds_sublist q n).subset used)

theorem rounds_sound {q : Query} (hidden : PrivateBinary (splitRows q))
    {x a : Assignment} (model : accepts (splitRows q) x a) (n : Nat) : (rounds q n).eval x = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have used' : r ∈ step (work q) (rounds q n) := by simpa only [rounds,Function.iterate_succ_apply'] using used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used').2 with prior | fresh
    · exact (CNF.eval_eq_true_iff ..).mp ih r (List.contains_iff_mem.mp prior)
    · exact refuted_sound hidden (rounds_width q n) fresh ih model

theorem close_fixed (q : Query) : step (work q) (close q) = close q := by
  have reaches (n : Nat) (old : CNF Nat) (sub : old.Sublist (pool q))
      (room : (pool q).length ≤ old.length+n) :
      step (work q) ((step (work q))^[n] old) = ((step (work q))^[n] old) := by
    induction n generalizing old with
    | zero =>
      change step (work q) old = old
      have included := step_keeps (p := work q) sub
      have bound : (step (work q) old).length ≤ (pool q).length :=
        (step_sublist (work q) old).length_le
      have grows := included.length_le
      exact (included.eq_of_length (by omega)).symm
    | succ n ih =>
      by_cases fixed : step (work q) old = old
      · rwa [Function.iterate_fixed fixed]
      · have included := step_keeps (p := work q) sub
        have rise : old.length < (step (work q) old).length :=
          Nat.lt_of_le_of_ne included.length_le (fun same => fixed (included.eq_of_length same).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ (step_sublist ..) (by omega)
  exact reaches _ [] (List.nil_sublist _) (by simp)

theorem learns_at_fixed {q : Query} {c : Clause Nat}
    (used : c ∈ pool q) (yes : refuted (splitRows q) (close q) c = true) : c ∈ close q := by
  rw [← close_fixed q]
  exact List.mem_filter.mpr ⟨used,by simp [work,yes]⟩

private theorem split_blend (q : Query) (x a : Assignment) :
    q.1.eval (blend q.2 x a) = true ↔ accepts (splitRows q) x a := by
  constructor
  · intro yes r used
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
    have known := (CNF.eval_eq_true_iff ..).mp yes c seen
    rwa [eval_blend,Bool.or_eq_true] at known
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rw [eval_blend,Bool.or_eq_true]
    exact yes _ (List.mem_map_of_mem used)

def run (q : Query) : Option Bool :=
  let b := splitRows q
  let learned := close q
  if !TwoSAT.solve learned then some false
  else if (pool q).any (certifies b learned) then some true else none

def decideCut (q : Query) : Option Bool :=
  if narrow ((splitRows q).map Prod.snd) then run q else none

theorem cut_exact {q : Query} {ans : Bool} (hit : decideCut q = some ans) :
    ans = true ↔ q.1.Satisfiable := by
  unfold decideCut at hit
  split at hit
  · rename_i shape
    have hidden : PrivateBinary (splitRows q) := fun r used =>
      (narrow_exact _).mp shape _ (List.mem_map_of_mem used)
    have width := rounds_width q (pool q).length
    simp only [run] at hit
    split at hit
    · rename_i no
      obtain rfl := (Option.some.inj hit).symm
      have unsat (sat : q.1.Satisfiable) : False := by
        obtain ⟨x,model⟩ := sat
        have joined : blend q.2 x x = x := by funext v; simp [blend]
        have real : accepts (splitRows q) x x := (split_blend q x x).mp (by rwa [joined])
        have learned : (close q).eval x = true := rounds_sound hidden real (pool q).length
        have fit : TwoSAT.solve (close q) = true := (solver_exact width).mpr ⟨x,learned⟩
        rw [fit] at no
        cases no
      exact ⟨fun h => (Bool.false_ne_true h).elim,fun sat => (unsat sat).elim⟩
    · split at hit
      · rename_i found
        obtain rfl := (Option.some.inj hit).symm
        obtain ⟨_,_,yes⟩ := List.any_eq_true.mp found
        obtain ⟨x,a,model⟩ := certifies_sound hidden width yes
        exact ⟨fun _ => ⟨_,(split_blend q x a).mpr model⟩,fun _ => rfl⟩
      · contradiction
  · contradiction

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse fun _ => GuardedLayerCut.QuotientRecovery.solveWith cap f

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {ans : Bool} (hit : solveWith cap f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact GuardedLayerCut.QuotientRecovery.solve_with_exact (by simpa [solveWith,h] using hit)
  | some a =>
    obtain ⟨_,s,_,_,got,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : a = ans := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact got

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope
