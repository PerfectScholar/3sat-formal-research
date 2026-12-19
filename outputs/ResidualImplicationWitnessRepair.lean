import ResidualSharedBinaryProbeWitness

/-! Repair a binary-frame model by applying exactly the changes forced by one literal. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (Oracle build precedes precedes_exact)
open GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 900000
set_option maxRecDepth 5200

attribute [local irreducible] precedes build ProjectedPins.Shared.check TwoSAT.solve

def revise (o : Oracle) (l : Literal Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if precedes o l (v,true) then true else
    if precedes o l (v,false) then false else a v

def Pinned (p : CNF Nat) (l : Literal Nat) (a : Nat → Bool) : Prop :=
  p.eval a = true ∧ a l.1 = l.2

theorem forced_exact {p : CNF Nat} (thin : Thin p) (l t : Literal Nat) :
    precedes (build p) l t = true ↔ ∀ a, Pinned p l a → a t.1 = t.2 := by
  rw [precedes_exact thin]
  exact ⟨fun h a fits => (Literal.eval_eq_true_iff ..).mp
    (h a fits.1 ((Literal.eval_eq_true_iff ..).mpr fits.2)),
    fun h a on seed => (Literal.eval_eq_true_iff ..).mpr
      (h a ⟨on,(Literal.eval_eq_true_iff ..).mp seed⟩)⟩

theorem needs_change {p : CNF Nat} (thin : Thin p) {l : Literal Nat} (a : Nat → Bool) {v : Nat}
    (different : revise (build p) l a v ≠ a v) {b : Nat → Bool} (fits : Pinned p l b) :
    revise (build p) l a v = b v := by
  by_cases hi : precedes (build p) l (v,true) = true
  · simpa only [revise,hi,ite_true] using ((forced_exact thin l (v,true)).mp hi b fits).symm
  · by_cases lo : precedes (build p) l (v,false) = true
    · unfold revise
      rw [ite_eq_right hi,ite_eq_left lo]
      exact ((forced_exact thin l (v,false)).mp lo b fits).symm
    · have same : revise (build p) l a v = a v := by
        unfold revise
        rw [ite_eq_right hi,ite_eq_right lo]
      exact (different same).elim

private theorem revise_reads {p : CNF Nat} (thin : Thin p) {l t : Literal Nat}
    (live : ∃ b, Pinned p l b) (a : Nat → Bool) (forced : ∀ b, Pinned p l b → b t.1 = t.2) :
    revise (build p) l a t.1 = t.2 := by
  rcases t with ⟨v,bit⟩
  cases bit
  · have lo := (forced_exact thin l (v,false)).mpr forced
    have no : precedes (build p) l (v,true) ≠ true := by
      intro hi
      obtain ⟨b,fits⟩ := live
      have eq := (forced_exact thin l (v,true)).mp hi b fits
      exact Bool.false_ne_true ((forced b fits).symm.trans eq)
    unfold revise
    rw [ite_eq_right no,ite_eq_left lo]
  · have hi := (forced_exact thin l (v,true)).mpr forced
    unfold revise
    exact ite_eq_left hi

private theorem binary_partner {r : Clause Nat} (thin : r.length ≤ 2) {l : Literal Nat}
    (used : l ∈ r) : ∃ t ∈ r, ∀ x ∈ r, x = l ∨ x = t := by
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
  · simp at used
  · obtain rfl := List.mem_singleton.mp used
    exact ⟨l,by simp,by simp⟩
  · rcases List.mem_pair.mp used with rfl | rfl
    · exact ⟨y,by simp,by simp⟩
    · exact ⟨x,by simp,by simp [or_comm]⟩
  · simp at thin

theorem revise_pinned {p : CNF Nat} (thin : Thin p) {l : Literal Nat}
    {a : Nat → Bool} (model : p.eval a = true) (live : ∃ b, Pinned p l b) :
    Pinned p l (revise (build p) l a) := by
  refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,revise_reads thin live a (fun b fits => fits.2)⟩
  intro r hr
  obtain ⟨u,hu,base⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases still : revise (build p) l a u.1 = u.2
  · exact ⟨u,hu,still⟩
  · obtain ⟨t,ht,partner⟩ := binary_partner (thin r hr) hu
    have changeU : revise (build p) l a u.1 ≠ a u.1 := fun same => still (same.trans base)
    have forced (b : Nat → Bool) (fits : Pinned p l b) : b t.1 = t.2 := by
      obtain ⟨s,hs,yes⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp fits.1 r hr)
      rcases partner s hs with rfl | rfl
      · exact (still ((needs_change thin a changeU fits).trans yes)).elim
      · exact yes
    exact ⟨t,ht,revise_reads thin live a forced⟩

theorem changed_iff_forced {p : CNF Nat} (thin : Thin p) {l : Literal Nat}
    {a : Nat → Bool} (model : p.eval a = true) (live : ∃ b, Pinned p l b) (v : Nat) :
    revise (build p) l a v ≠ a v ↔ ∀ b, Pinned p l b → b v ≠ a v := by
  constructor
  · intro different b fits
    exact fun same => different ((needs_change thin a different fits).trans same)
  · intro all
    exact all _ (revise_pinned thin model live)

theorem revised_minimal {p : CNF Nat} (thin : Thin p) {l : Literal Nat}
    (a : Nat → Bool) {b : Nat → Bool} (fits : Pinned p l b) (names : Finset Nat) :
    (names.filter (fun v => revise (build p) l a v ≠ a v)).card ≤
      (names.filter (fun v => b v ≠ a v)).card := by
  apply Finset.card_le_card
  intro v changed
  obtain ⟨seen,diff⟩ := Finset.mem_filter.mp changed
  exact Finset.mem_filter.mpr ⟨seen,fun eq => diff ((needs_change thin a diff fits).trans eq)⟩

abbrev Word := List Nat
abbrev Plan := (CNF Nat × Word) × Oracle

def names (f p : CNF Nat) : Word := (f ++ p).distinctVars

def plan (f p : CNF Nat) : Plan := ((f,names f p),build p)

def initial (f p : CNF Nat) : Word := (names f p).filter (completion f p)

def move (q : Plan) (a : Word) (l : Literal Nat) : Word :=
  q.1.2.filter (revise q.2 l a.contains)

def keeps (f : CNF Nat) (a b : Word) : Bool :=
  f.all fun r => !r.eval a.contains || r.eval b.contains

theorem keeps_exact (f : CNF Nat) (a b : Word) :
    keeps f a b = true ↔ ∀ r ∈ f, r.eval a.contains = true → r.eval b.contains = true := by
  simp [keeps,List.all_eq_true,Bool.or_eq_true]
  constructor
  · intro all r hr on
    exact (all r hr).resolve_left (by simp [on])
  · intro all r hr
    cases h : r.eval a.contains
    · exact Or.inl rfl
    · exact Or.inr (all r hr h)

def legal (q : Plan) (a : Word) (l : Literal Nat) : Bool :=
  ProjectedPins.Shared.check q.2 [l] && keeps q.1.1 a (move q a l)

def step (q : Plan) (a : Word) : Word :=
  match q.1.1.find? (fun r => !r.eval a.contains) with
  | none => a
  | some r =>
    match r.find? (legal q a) with
    | none => a
    | some l => move q a l

def rounds (f p : CNF Nat) (n : Nat) : Word := (step (plan f p))^[n] (initial f p)

def repaired (f p : CNF Nat) : Word := rounds f p f.length

private theorem filter_word {w : Word} {v : Nat} (used : v ∈ w) (a : Nat → Bool) :
    (w.filter a).contains v = a v := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter,used]

private theorem names_left {f p : CNF Nat} {v : Nat} (used : v ∈ f.vars) : v ∈ names f p := by
  exact CNF.mem_distinctVars.mpr (by simpa only [CNF.vars_append] using List.mem_append_left p.vars used)

private theorem names_right {f p : CNF Nat} {v : Nat} (used : v ∈ p.vars) : v ∈ names f p := by
  exact CNF.mem_distinctVars.mpr (by simpa only [CNF.vars_append] using List.mem_append_right f.vars used)

theorem initial_reads (f p : CNF Nat) (v : Nat) (used : v ∈ names f p) :
    (initial f p).contains v = completion f p v := filter_word used _

theorem move_reads (f p : CNF Nat) (a : Word) (l : Literal Nat) (v : Nat) (used : v ∈ names f p) :
    (move (plan f p) a l).contains v = revise (build p) l a.contains v := filter_word used _

theorem legal_move {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true)
    {l : Literal Nat} (used : l.1 ∈ names f p) (hit : legal (plan f p) a l = true) :
    Pinned p l (move (plan f p) a l).contains := by
  have possible : ProjectedPins.Shared.check (build p) [l] = true := (Bool.and_eq_true_iff.mp hit).1
  have live : ∃ b, Pinned p l b := by
    obtain ⟨b,base,pins⟩ := (pins_exact thin [l]).mp possible
    exact ⟨b,base,pins l (by simp)⟩
  have kept := revise_pinned thin model live
  exact ⟨(CNF.eval_congr (fun v hv => move_reads f p a l v (names_right (f := f) hv))).trans kept.1,
    (move_reads f p a l l.1 used).trans kept.2⟩

theorem step_cases (q : Plan) (a : Word) :
    step q a = a ∨ ∃ r ∈ q.1.1, r.eval a.contains = false ∧
      ∃ l ∈ r, legal q a l = true ∧ step q a = move q a l := by
  cases h : q.1.1.find? (fun r => !r.eval a.contains) with
  | none => exact Or.inl (by simp [step,h])
  | some r =>
    cases k : r.find? (legal q a) with
    | none => exact Or.inl (by simp [step,h,k])
    | some l =>
      have missed : r.eval a.contains = false := by simpa using List.find?_some h
      exact Or.inr ⟨r,List.mem_of_find?_eq_some h,missed,
        l,List.mem_of_find?_eq_some k,List.find?_some k,by simp [step,h,k]⟩

theorem step_sublist {q : Plan} {a : Word} (sub : a.Sublist q.1.2) :
    (step q a).Sublist q.1.2 := by
  rcases step_cases q a with same | ⟨r,_,_,l,_,_,replace⟩
  · rw [same]
    exact sub
  · rw [replace]
    exact List.filter_sublist

theorem rounds_sublist (f p : CNF Nat) (n : Nat) : (rounds f p n).Sublist (names f p) := by
  induction n with
  | zero => exact List.filter_sublist
  | succ n ih =>
    change (((step (plan f p))^[n+1]) (initial f p)).Sublist (names f p)
    rw [Function.iterate_succ_apply']
    exact step_sublist (q := plan f p) ih

theorem step_keeps (q : Plan) (a : Word) : keeps q.1.1 a (step q a) = true := by
  rcases step_cases q a with h | ⟨_,_,_,l,_,pass,h⟩
  · rw [h]
    exact (keeps_exact ..).mpr (fun _ _ yes => yes)
  · rw [h]
    exact (Bool.and_eq_true_iff.mp pass).2

theorem step_fixed_of_model {q : Plan} {a : Word} (model : q.1.1.eval a.contains = true) :
    step q a = a := by
  have passed : (q.1.1.find? (fun r => !r.eval a.contains)) = none := List.find?_eq_none.mpr
    (fun r hr => by simp [(CNF.eval_eq_true_iff ..).mp model r hr])
  simp [step,passed]

theorem rounds_solved_stays {f p : CNF Nat} {n : Nat}
    (reached : f.eval (rounds f p n).contains = true) (k : Nat) :
    rounds f p (n+k) = rounds f p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have next : rounds f p (n+(k+1)) = step (plan f p) (rounds f p (n+k)) := by
      simp only [rounds,Nat.add_succ,Function.iterate_succ_apply']
    rw [next,ih]
    exact step_fixed_of_model (q := plan f p) reached

theorem step_model {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true) :
    p.eval (step (plan f p) a).contains = true := by
  rcases step_cases (plan f p) a with same | ⟨r,hr,_,l,hl,ready,eq⟩
  · rw [same]
    exact model
  · rw [eq]
    exact (legal_move thin model (names_left (p := p) (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)) ready).1

theorem rounds_model (f : CNF Nat) {p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable) (n : Nat) :
    p.eval (rounds f p n).contains = true := by
  induction n with
  | zero =>
    change p.eval (initial f p).contains = true
    exact (CNF.eval_congr (fun v hv => initial_reads f p v (names_right (f := f) hv))).trans
      (completion_model f thin sat)
  | succ n ih =>
    simp only [rounds,Function.iterate_succ_apply']
    exact step_model thin ih

def covered (f : CNF Nat) (a : Word) : CNF Nat := f.filter (fun r => r.eval a.contains)

theorem step_increases {f p : CNF Nat} (thin : Thin p) {a : Word} (model : p.eval a.contains = true)
    (moves : step (plan f p) a ≠ a) :
    (covered f a).length < (covered f (step (plan f p) a)).length := by
  obtain ⟨r,hr,missed,l,hl,ready,next⟩ := (step_cases (plan f p) a).resolve_left moves
  have regains : r.eval (step (plan f p) a).contains = true := by
    rw [next]
    have bit := (legal_move thin model (names_left (p := p) (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩)) ready).2
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,bit⟩
  have keep := (keeps_exact ..).mp (step_keeps (plan f p) a)
  have sub : (covered f a).Sublist (covered f (step (plan f p) a)) := by
    apply List.sublist_filter_iff.mpr
    refine ⟨covered f a,List.filter_sublist,?_⟩
    exact (List.filter_eq_self.mpr (fun s h => by
      obtain ⟨seen,on⟩ := List.mem_filter.mp h
      exact keep s seen on)).symm
  have neq : covered f a ≠ covered f (step (plan f p) a) := by
    intro eq
    have belongs : r ∈ covered f (step (plan f p) a) := List.mem_filter.mpr ⟨hr,regains⟩
    have on := (List.mem_filter.mp (show r ∈ covered f a from eq.symm ▸ belongs)).2
    rw [missed] at on
    contradiction
  exact Nat.lt_of_le_of_ne sub.length_le (fun eq => neq (sub.eq_of_length eq))

theorem repaired_fixed (f : CNF Nat) {p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable) :
    step (plan f p) (repaired f p) = repaired f p := by
  have stops (n : Nat) (a : Word) (model : p.eval a.contains = true)
      (room : f.length ≤ (covered f a).length + n) :
      step (plan f p) (((step (plan f p))^[n]) a) = (((step (plan f p))^[n]) a) := by
    induction n generalizing a with
    | zero =>
      change step (plan f p) a = a
      by_contra moves
      have grew := step_increases thin model moves
      have bound : (covered f (step (plan f p) a)).length ≤ f.length := List.length_filter_le ..
      omega
    | succ n ih =>
      by_cases fixed : step (plan f p) a = a
      · rwa [Function.iterate_fixed fixed]
      · have grew := step_increases thin model fixed
        rw [Function.iterate_succ_apply]
        exact ih _ (step_model thin model) (by omega)
  exact stops f.length (initial f p) (rounds_model f thin sat 0) (by omega)

theorem stalled_row {f p : CNF Nat} (thin : Thin p) (sat : p.Satisfiable)
    (off : f.eval (repaired f p).contains = false) :
    ∃ r ∈ f, r.eval (repaired f p).contains = false ∧
      ∀ l ∈ r, legal (plan f p) (repaired f p) l = false := by
  let a := repaired f p
  have fixed : step (plan f p) a = a := repaired_fixed f thin sat
  cases picked : f.find? (fun r => !r.eval a.contains) with
  | none =>
    have all : f.eval a.contains = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      Bool.eq_true_of_not_eq_false fun no =>
        (List.find?_eq_none.mp picked r hr) (by simp [no])
    exact (Bool.false_ne_true (off.symm.trans all)).elim
  | some r =>
    have used := List.mem_of_find?_eq_some picked
    have missed : r.eval a.contains = false := by simpa using List.find?_some picked
    refine ⟨r,used,missed,fun l hl => Bool.eq_false_of_not_eq_true fun yes => ?_⟩
    cases found : r.find? (legal (plan f p) a) with
    | none => exact (List.find?_eq_none.mp found l hl) yes
    | some t =>
      have ht := List.mem_of_find?_eq_some found
      have inside := names_left (p := p) (CNF.mem_vars.mpr ⟨r,used,t.2,by simpa using ht⟩)
      have model : p.eval a.contains = true := rounds_model f thin sat f.length
      have bit := (legal_move thin model inside (List.find?_some found)).2
      have changed : step (plan f p) a = move (plan f p) a t := by
        simp only [step,show (plan f p).1.1 = f from rfl,picked,found]
      rw [← changed,fixed] at bit
      have yesR := (Clause.eval_eq_true_iff ..).mpr ⟨t,ht,bit⟩
      exact Bool.false_ne_true (missed.symm.trans yesR)

def check (f p : CNF Nat) : Bool :=
  TwoSAT.solve p && f.eval (repaired f p).contains

def probe (f g : CNF Nat) (c : Clause Nat) : Bool := check f (Witness.clean (prepared f g c))

theorem probe_sound {f g : CNF Nat} {c : Clause Nat} (yes : probe f g c = true) : f.Satisfiable :=
  ⟨(repaired f (Witness.clean (prepared f g c))).contains,(Bool.and_eq_true_iff.mp yes).2⟩

theorem probe_extends {f g : CNF Nat} {c : Clause Nat} (earlier : Witness.probe f g c = true) :
    probe f g c = true := by
  let p := Witness.clean (prepared f g c)
  have found : TwoSAT.solve p && f.eval (completion f p) = true := earlier
  obtain ⟨live,valid⟩ := Bool.and_eq_true_iff.mp found
  have initialModel : f.eval (rounds f p 0).contains = true := by
    change f.eval (initial f p).contains = true
    exact (CNF.eval_congr (fun v hv => initial_reads f p v (names_left (p := p) hv))).trans valid
  have ends : f.eval (repaired f p).contains = true := by
    have fixed : repaired f p = rounds f p 0 := by
      simpa only [repaired,Nat.zero_add] using rounds_solved_stays initialModel f.length
    exact fixed.symm ▸ initialModel
  exact Bool.and_eq_true_iff.mpr ⟨live,ends⟩

def finish (f g : CNF Nat) : Option Bool :=
  if !TwoSAT.solve g then some false
  else if (pool f).any (probe f g) then some true else none

theorem finish_exact {f g : CNF Nat} (thin : Thin g)
    (entails : ∀ a : Nat → Bool, f.eval a = true → g.eval a = true)
    {b : Bool} (answer : finish f g = some b) : b = true ↔ f.Satisfiable := by
  cases live : TwoSAT.solve g with
  | false => exact Witness.finish_exact thin entails (by simpa [finish,Witness.finish,live] using answer)
  | true =>
    have found : (pool f).any (probe f g) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro none
      simp [finish,live,none] at answer
    obtain ⟨c,_,yes⟩ := List.any_eq_true.mp found
    have eq : true = b := by simpa [finish,live,found] using answer
    simp [← eq,probe_sound yes]

theorem finish_extends {f g : CNF Nat} {b : Bool} (earlier : Witness.finish f g = some b) : finish f g = some b := by
  cases live : TwoSAT.solve g with
  | false => simpa [finish,Witness.finish,live] using earlier
  | true =>
    have old : (pool f).any (Witness.probe f g) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro none
      simp [Witness.finish,live,none] at earlier
    obtain ⟨c,used,yes⟩ := List.any_eq_true.mp old
    have present : (pool f).any (probe f g) = true := List.any_eq_true.mpr ⟨c,used,probe_extends yes⟩
    simpa [finish,Witness.finish,live,old,present] using earlier

def run (f : CNF Nat) : Option Bool :=
  if probe f [] [] then some true else finish f (close f)

theorem run_exact {f : CNF Nat} {b : Bool} (answer : run f = some b) : b = true ↔ f.Satisfiable := by
  cases found : probe f [] [] with
  | false =>
    have verdict : finish f (close f) = some b := by simpa [run,found] using answer
    exact finish_exact (rounds_width f _) (fun _ model => rounds_sound model _) verdict
  | true =>
    have eq : true = b := by simpa [run,found] using answer
    simp [← eq,probe_sound found]

theorem run_extends {f : CNF Nat} {b : Bool} (earlier : Witness.run f = some b) :
    run f = some b := by
  cases found : probe f [] [] with
  | false =>
    have missed : Witness.probe f [] [] = false := Bool.eq_false_of_not_eq_true
      (fun yes => Bool.false_ne_true (found.symm.trans (probe_extends yes)))
    have old : Witness.finish f (close f) = some b := by simpa [Witness.run,missed] using earlier
    simpa [run,found] using finish_extends old
  | true => simp [run,found,(Witness.run_exact earlier).mpr (probe_sound found)]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair
