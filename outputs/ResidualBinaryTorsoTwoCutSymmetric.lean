import ResidualBinaryTorsoTwoCutEarlyNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (bits bits_complete)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator (either either_false either_true)

def flipped (r : Clause Nat) : Clause Nat := r.map Std.Sat.Literal.negate

def closed (f : CNF Nat) : Bool := f.all fun r => f.contains (flipped r)

def opposite (b : Bits) : Bits := (!b.1,!b.2)

theorem flipped_eval (r : Clause Nat) (a : Nat → Bool) :
    (flipped r).eval a = r.eval (fun v => !(a v)) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    change Clause.eval a (l.negate :: flipped r) = Clause.eval (fun v => !(a v)) (l :: r)
    obtain ⟨v,s⟩ := l
    cases s <;> cases h : a v <;>
      simp [Clause.eval_cons,Std.Sat.Literal.negate,Literal.eval,h,ih]

theorem closed_model {f : CNF Nat} (h : closed f = true) {a : Nat → Bool}
    (model : f.eval a = true) : f.eval (fun v => !(a v)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rw [← flipped_eval]
  exact (CNF.eval_eq_true_iff ..).mp model _
    (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))

theorem opposite_admits {f : CNF Nat} (h : closed f = true) (p : Pins) (b : Bits) :
    admits (f,p) b ↔ admits (f,p) (opposite b) := by
  constructor
  · rintro ⟨a,model,hx,hy⟩
    exact ⟨fun v => !(a v),closed_model h model,congrArg (!·) hx,congrArg (!·) hy⟩
  · rintro ⟨a,model,hx,hy⟩
    exact ⟨fun v => !(a v),closed_model h model,by simpa [opposite] using congrArg (!·) hx,
      by simpa [opposite] using congrArg (!·) hy⟩

def Refines (new prior : Option Bool) : Prop := ∀ b, prior = some b → new = some b

def Reply (claim : Prop) (answer : Option Bool) : Prop := ∀ b, answer = some b → (b = true ↔ claim)

theorem refines_refl (x : Option Bool) : Refines x x := fun _ h => h

theorem refines_trans {a b c : Option Bool} (h : Refines a b) (k : Refines b c) : Refines a c :=
  fun v e => h v (k v e)

private theorem reply_transfer {p q : Prop} {r : Option Bool} (e : p ↔ q) (h : Reply p r) : Reply q r :=
  fun b eq => (h b eq).trans e

theorem both_reply {p q : Prop} {a b : Option Bool} (ha : Reply p a) (hb : Reply q b) :
    Reply (p ∧ q) (Early.both a b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp_all [Reply,Early.both]

theorem both_refines {a a' b b' : Option Bool} (ha : Refines a' a) (hb : Refines b' b) :
    Refines (Early.both a' b') (Early.both a b) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases a' with _ | (_ | _) <;> rcases b' with _ | (_ | _) <;>
    simp_all [Refines,Early.both]

def shared (use : Bool) (a b : Option Bool) : Bool := use && a != some false && b != some false

def reuse (askA askB : Unit → Option Bool) : Option Bool :=
  let saved := askA ()
  if saved.isSome then saved else askB ()

theorem reuse_eq (askA askB : Unit → Option Bool) : reuse askA askB = (askA ()).orElse askB := by
  unfold reuse
  cases askA () <;> rfl

def updatePair (use : Bool) (a b : Option Bool) (askA askB : Unit → Option Bool) : Option Bool × Option Bool :=
  if shared use a b then
    let reply := reuse askA askB
    (Early.both a reply,Early.both b reply)
  else (Early.lane a askA,Early.lane b askB)

private theorem orElse_reply {p : Prop} {a : Option Bool} {ask : Unit → Option Bool}
    (ha : Reply p a) (hb : Reply p (ask ())) : Reply p (a.orElse ask) := by
  cases a <;> simp_all

private theorem orElse_refines {p : Prop} {a : Option Bool} {ask : Unit → Option Bool}
    (ha : Reply p a) (hb : Reply p (ask ())) : Refines (a.orElse ask) a ∧ Refines (a.orElse ask) (ask ()) := by
  cases a with
  | none =>
    refine ⟨?_,refines_refl _⟩
    intro _ h
    cases h
  | some a =>
    refine ⟨refines_refl _,fun b h => congrArg some ?_⟩
    exact Bool.eq_iff_iff.mpr ((ha a rfl).trans (hb b h).symm)

theorem pair_spec {p q s t : Prop} {use : Bool} {a b : Option Bool} {askA askB : Unit → Option Bool}
    (eq : use = true → (p ↔ q)) (a_ok : Reply s a) (b_ok : Reply t b)
    (askA_ok : Reply p (askA ())) (askB_ok : Reply q (askB ())) :
    let r := updatePair use a b askA askB
    Reply (s ∧ p) r.1 ∧ Reply (t ∧ q) r.2 ∧
      Refines r.1 (Early.both a (askA ())) ∧ Refines r.2 (Early.both b (askB ())) := by
  dsimp only
  unfold updatePair
  split
  · rename_i yes
    have enabled : (use = true ∧ a ≠ some false) ∧ b ≠ some false := by
      simpa [shared,Bool.and_eq_true] using yes
    have h := eq enabled.1.1
    have askB_p := reply_transfer h.symm askB_ok
    have joined := orElse_reply askA_ok askB_p
    have retains := orElse_refines askA_ok askB_p
    simp only [reuse_eq]
    exact ⟨both_reply a_ok joined,both_reply b_ok (reply_transfer h joined),
      both_refines (refines_refl _) retains.1,both_refines (refines_refl _) retains.2⟩
  · simp only [Early.lane_exact]
    exact ⟨both_reply a_ok askA_ok,both_reply b_ok askB_ok,refines_refl _,refines_refl _⟩

def diag : Bits := (false,false)
def cross : Bits := (false,true)

def update (use : Bool) (ask : Bits → Option Bool) (p : Profile) : Profile :=
  let d := updatePair use p.1.1 p.2.2 (fun _ => ask diag) (fun _ => ask (opposite diag))
  let c := updatePair use p.1.2 p.2.1 (fun _ => ask cross) (fun _ => ask (opposite cross))
  ((d.1,c.1),(c.2,d.2))

theorem update_spec (use : Bool) (ask : Bits → Option Bool) (p : Profile) (before target : Bits → Prop)
    (symm : ∀ b, use = true → (target b ↔ target (opposite b)))
    (old : ∀ b, Reply (before b) (valueAt b p))
    (local_ok : ∀ b, Reply (target b) (ask b)) (b : Bits) :
    Reply (before b ∧ target b) (valueAt b (update use ask p)) ∧
      Refines (valueAt b (update use ask p)) (Early.both (valueAt b p) (ask b)) := by
  have d := pair_spec (askA := fun _ => ask diag) (askB := fun _ => ask (opposite diag))
    (symm diag) (old diag) (old (opposite diag)) (local_ok diag) (local_ok (opposite diag))
  have c := pair_spec (askA := fun _ => ask cross) (askB := fun _ => ask (opposite cross))
    (symm cross) (old cross) (old (opposite cross)) (local_ok cross) (local_ok (opposite cross))
  obtain ⟨x,y⟩ := b
  cases x <;> cases y
  · exact ⟨d.1,d.2.2.1⟩
  · exact ⟨c.1,c.2.2.1⟩
  · exact ⟨c.2.1,c.2.2.2⟩
  · exact ⟨d.2.1,d.2.2.2⟩

def step (pins : Pins) (p : Profile) (f : CNF Nat) : Profile :=
  update (closed f) (Early.phase pins f) p

theorem phase_reply (pins : Pins) (f : CNF Nat) (b : Bits) :
    Reply (admits (f,pins) b) (Early.phase pins f b) := by
  intro a ha
  exact (Articulation.Contraction.Sweep.solve_exact ha).trans (withBits_exact _ _)

theorem step_spec (pins : Pins) (f : CNF Nat) (p : Profile) (before : Bits → Prop)
    (old : ∀ b, Reply (before b) (valueAt b p)) (b : Bits) :
    Reply (before b ∧ admits (f,pins) b) (valueAt b (step pins p f)) ∧
      Refines (valueAt b (step pins p f)) (valueAt b (Early.advance (Early.phase pins) p f)) := by
  rw [Early.advance_at]
  exact update_spec _ _ _ before (admits (f,pins)) (fun b h => opposite_admits h pins b) old (phase_reply pins f) b

theorem fold_spec (pins : Pins) (fs : List (CNF Nat)) (p prior : Profile) (before : Bits → Prop)
    (ok : ∀ b, Reply (before b) (valueAt b p)) (retains : ∀ b, Refines (valueAt b p) (valueAt b prior)) (b : Bits) :
    Reply (before b ∧ ∀ f ∈ fs, admits (f,pins) b) (valueAt b (fs.foldl (step pins) p)) ∧
      Refines (valueAt b (fs.foldl (step pins) p))
        (valueAt b (fs.foldl (Early.advance (Early.phase pins)) prior)) := by
  induction fs generalizing p prior before with
  | nil => simpa using And.intro (ok b) (retains b)
  | cons f fs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have h := ih (step pins p f) (Early.advance (Early.phase pins) prior f)
      (fun b => before b ∧ admits (f,pins) b) (fun b => (step_spec pins f p before ok b).1) (fun b => by
        refine refines_trans (step_spec pins f p before ok b).2 ?_
        simp only [Early.advance_at]
        exact both_refines (retains b) (refines_refl _))
    exact ⟨reply_transfer (by simp only [List.forall_mem_cons]; exact and_assoc) h.1,h.2⟩

def finish (p : Pins) (prepared : CNF Nat × List (CNF Nat)) : Profile :=
  prepared.2.foldl (step p) (Early.start fun b => prepared.1.eval (assignment p b))

def inspect (q : Query) : Profile := finish q.2 (Early.prepare q)

theorem inspect_spec (q : Query) (b : Bits) :
    Reply ((guard q).eval (assignment q.2 b) = true ∧ ∀ f ∈ arms q, admits (f,q.2) b)
      (valueAt b (inspect q)) ∧ Refines (valueAt b (inspect q)) (valueAt b (Early.inspect q)) := by
  let test (b : Bits) := (guard q).eval (assignment q.2 b)
  apply fold_spec q.2 (arms q) (Early.start test) (Early.start test) (fun b => test b = true)
  · intro b a h
    have h' : some (test b) = some a := by simpa [Early.start] using h
    rw [Option.some.inj h']
  · intro b
    exact refines_refl _

theorem inspect_exact (q : Query) (h : q.2.1 ≠ q.2.2) (b : Bits) :
    Reply (admits q b) (valueAt b (inspect q)) := by
  apply reply_transfer _ (inspect_spec q b).1
  exact (admits_iff_arms h b).symm

def tryPins (q : Query) : Option Bool :=
  if q.2.1 == q.2.2 then none else
    let p := inspect q
    either (bits.map fun b => valueAt b p)

theorem tryPins_exact {q : Query} {a : Bool} (hit : tryPins q = some a) :
    a = true ↔ q.1.Satisfiable := by
  unfold tryPins at hit
  split at hit
  · contradiction
  · rename_i ne
    have apart : q.2.1 ≠ q.2.2 := by simpa using ne
    cases a
    · refine ⟨Bool.noConfusion,?_⟩
      rintro ⟨model,yes⟩
      let b : Bits := (model q.2.1,model q.2.2)
      have no := (either_false _).mp hit _ (List.mem_map_of_mem (bits_complete b.1 b.2))
      exact Bool.noConfusion ((inspect_exact q apart b _ no).mpr ⟨model,yes,rfl,rfl⟩)
    · refine ⟨fun _ => ?_,fun _ => rfl⟩
      obtain ⟨b,_,hb⟩ := List.mem_map.mp ((either_true _).mp hit)
      obtain ⟨a,yes,_,_⟩ := (inspect_exact q apart b _ hb).mp rfl
      exact ⟨a,yes⟩

theorem tryPins_retains (q : Query) : Refines (tryPins q) (Early.tryPins q) := by
  intro a hit
  by_cases h : (q.2.1 == q.2.2) = true
  · simp [Early.tryPins,h] at hit
  · simp only [tryPins,Early.tryPins,h] at *
    cases a
    · apply (either_false _).mpr
      intro o ho
      obtain ⟨b,used,rfl⟩ := List.mem_map.mp ho
      exact (inspect_spec q b).2 false ((either_false _).mp hit _ (List.mem_map_of_mem used))
    · obtain ⟨b,used,yes⟩ := List.mem_map.mp ((either_true _).mp hit)
      exact (either_true _).mpr (List.mem_map.mpr ⟨b,used,(inspect_spec q b).2 true yes⟩)

def attempt (f : CNF Nat) : Option Bool := (candidates f).findSome? fun p => tryPins (f,p)

theorem attempt_exact {f : CNF Nat} {a : Bool} (h : attempt f = some a) : a = true ↔ f.Satisfiable := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some h
  exact tryPins_exact hit

theorem attempt_retains (f : CNF Nat) : Refines (attempt f) (Early.attempt f) := by
  intro a h
  cases new : attempt f with
  | some b => exact congrArg some (Bool.eq_iff_iff.mpr ((attempt_exact new).trans (Early.attempt_exact h).symm))
  | none =>
    obtain ⟨p,used,hit⟩ := List.exists_of_findSome?_eq_some h
    have gone := List.findSome?_eq_none_iff.mp new p used
    rw [tryPins_retains (f,p) a hit] at gone
    contradiction

end CanonicalResidual.BinaryTorsoPath.TwoCut.Symmetric
