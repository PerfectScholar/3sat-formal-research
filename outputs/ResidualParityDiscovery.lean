import ResidualParityDeletion

/-! Offer parity comparisons from binary clauses, with no supplied anchor or partition. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL

def binaryOffer (r : Clause Nat) : List Edge :=
  if r.length == 2 then
    let a := r.headD (0,false)
    let b := r.tail.headD (0,false)
    [(a.1,b.1,a.2 ^^ b.2)]
  else []

def evidence (f : CNF Nat) : List Edge := f.flatMap binaryOffer

def offer (p : CNF Nat × List Edge) (a : Mark) : Option (CNF Nat) :=
  finish p.1 (anchored (p.2,[a]))

def anchor (p : CNF Nat × List Edge) : Option Mark :=
  p.1.flatten.find? fun a => (offer p a).isSome

def discover (f : CNF Nat) : Option (CNF Nat) :=
  let p := (f,evidence f)
  (anchor p).bind (offer p)

theorem offer_shrinks {p : CNF Nat × List Edge} {a : Mark} {out : CNF Nat}
    (seed : a ∈ p.1.flatten) (hit : offer p a = some out) : out.length < p.1.length := by
  let problem : Problem := (p.2,[a])
  have live (b : Mark) (hb : b ∈ problem.2) : b ∈ states problem := anchor_live hb b.2
  have anchoredSeed : a ∈ anchored problem :=
    (closure_exact live a).mpr (Reach.start (by simp [problem]))
  obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp seed
  have name : a.1 ∈ p.1.vars := CNF.mem_vars.mpr ⟨r,hr,a.2,lit⟩
  have marked : a.1 ∈ selected p.1 (anchored problem) := by
    apply List.mem_filter.mpr
    refine ⟨CNF.mem_distinctVars.mpr name,?_⟩
    obtain ⟨v,b⟩ := a
    cases b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr anchoredSeed))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr anchoredSeed))
  have touched := (UniformAutarky.touches_iff ..).mpr ⟨a,lit,List.mem_toFinset.mpr marked⟩
  change finish p.1 (anchored problem) = some out at hit
  unfold finish at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨r,hr,by simp [touched]⟩
  · contradiction

theorem discover_sound {f out : CNF Nat} (hit : discover f = some out) :
    out.Sublist f ∧ out.length < f.length ∧ (out.Satisfiable ↔ f.Satisfiable) := by
  let p := (f,evidence f)
  change (anchor p).bind (offer p) = some out at hit
  cases pick : anchor p with
  | none => simp [pick] at hit
  | some a =>
    rw [pick] at hit
    change offer p a = some out at hit
    have used : a ∈ p.1.flatten := List.mem_of_find?_eq_some pick
    obtain ⟨sub,sat⟩ := finish_sound hit
    exact ⟨sub,offer_shrinks used hit,sat⟩

def step (f : CNF Nat) : CNF Nat := (discover f).getD f

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases hit : discover f with
  | none => simp [step,hit]
  | some out => simpa [step,hit] using (discover_sound hit).1

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases hit : discover f with
  | none => simp [step,hit]
  | some out => simpa [step,hit] using (discover_sound hit).2.2

def prepare (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  unfold prepare
  generalize f.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih

theorem prepare_fixed (f : CNF Nat) : discover (prepare f) = none := by
  suffices enough : ∀ (k : Nat) (g : CNF Nat), g.length ≤ k → discover (step^[k] g) = none by
    exact enough _ f le_rfl
  intro k
  induction k with
  | zero =>
    intro g small
    cases hit : discover g with
    | none => exact hit
    | some out => have lt := (discover_sound hit).2.1; omega
  | succ k ih =>
    intro g small
    cases hit : discover g with
    | none =>
      have same : step g = g := by simp [step,hit]
      have still (j : Nat) : step^[j] g = g := by
        induction j with
        | zero => rfl
        | succ j ij => rw [Function.iterate_succ_apply,same,ij]
      rwa [still]
    | some out =>
      have lt := (discover_sound hit).2.1
      rw [Function.iterate_succ_apply,show step g = out by simp [step,hit]]
      exact ih out (by omega)

private theorem anchored_no_edges (a : Mark) : anchored ([],[a]) = [a] := by
  have fixed : grow ([],[a]) [a] = [a] := by
    obtain ⟨v,b⟩ := a
    cases b <;> simp [grow,states,copies,adjacent]
  have repeats (n : Nat) : (grow ([],[a]))^[n] [a] = [a] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,fixed,ih]
  exact repeats _

theorem no_binary_barrier {f : CNF Nat} (width : ∀ r ∈ f, r.length ≠ 2)
    (opposite : ∀ a ∈ f.flatten, ∃ r ∈ f, (a.1,!a.2) ∈ r ∧ a ∉ r) : discover f = none := by
  have empty : evidence f = [] :=
    List.flatMap_eq_nil_iff.mpr fun r hr => by simp [binaryOffer,width r hr]
  cases picked : anchor (f,evidence f) with
  | none => simp [discover,picked]
  | some a =>
    have seed : a ∈ f.flatten := List.mem_of_find?_eq_some picked
    have tried : (offer (f,evidence f) a).isSome = true :=
      List.find?_some (p := fun a => (offer (f,evidence f) a).isSome) picked
    obtain ⟨r,hr,op,absent⟩ := opposite a seed
    have live : a.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,!a.2,op⟩
    have marked : a.1 ∈ selected f [a] := by
      obtain ⟨v,b⟩ := a
      refine List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr live,?_⟩
      cases b <;> simp
    have touches := (UniformAutarky.touches_iff ..).mpr
      ⟨(a.1,!a.2),op,List.mem_toFinset.mpr marked⟩
    rw [empty] at tried
    unfold offer at tried
    rw [anchored_no_edges] at tried
    unfold finish at tried
    split at tried
    · rename_i pass
      have checked := (Bool.and_eq_true_iff.mp pass).2
      have check := List.all_eq_true.mp checked r hr
      change (!UniformAutarky.touches (selected f [a]) r || r.any (fun l => [a].contains l)) = true at check
      have pays := (Bool.or_eq_true_iff.mp check).resolve_left (by simp [touches])
      obtain ⟨l,hl,selected⟩ := List.any_eq_true.mp pays
      have same := List.mem_singleton.mp (List.contains_iff_mem.mp selected)
      exact (absent (same ▸ hl)).elim
    · contradiction

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.discover_sound
#print axioms CanonicalResidual.ParityReach.prepare_fixed
#print axioms CanonicalResidual.ParityReach.no_binary_barrier
