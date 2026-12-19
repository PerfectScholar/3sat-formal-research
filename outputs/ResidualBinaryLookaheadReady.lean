import ResidualBinaryLookahead

/-! A phase can resolve through consequences of its binary background. -/
namespace CanonicalResidual.BinaryLookahead

open Cslib.Logic.PL

def Forced (base : CNF Nat) (v : Nat) : Prop :=
  ∃ b : Bool, ∀ x : Nat → Bool, base.eval x = true → x v = b

def Ready (s : LocalBinary.State) : Prop :=
  ∀ r ∈ s.2, r.length = 3 ∧ ∃ l ∈ r, Forced s.1 l.1

private theorem tryRow_forced {base : CNF Nat} (width : LocalBinary.Binary base) {r : Clause Nat}
    (len : r.length = 3) (fixed : ∃ l ∈ r, Forced base l.1) :
    ∃ p, LocalBinary.tryRow base r = some p := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at len
  cases h : LocalBinary.tryRow base [a,b,c] with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have probes : LocalBinary.probe base a b c = true ∧
        LocalBinary.probe base a c b = true ∧ LocalBinary.probe base b c a = true := by
      cases i : LocalBinary.probe base a b c <;> cases j : LocalBinary.probe base a c b <;>
        cases k : LocalBinary.probe base b c a <;> simp_all [LocalBinary.tryRow,LocalBinary.shorten]
    obtain ⟨x,hx,xa,xb,xc⟩ := (LocalBinary.probe_iff width a b c).mp probes.1
    obtain ⟨y,hy,_,yc,yb⟩ := (LocalBinary.probe_iff width a c b).mp probes.2.1
    obtain ⟨z,hz,_,_,za⟩ := (LocalBinary.probe_iff width b c a).mp probes.2.2
    obtain ⟨l,listed,t,force⟩ := fixed
    have same (u v : Nat → Bool) (hu : base.eval u = true) (hv : base.eval v = true) :
        Literal.eval u l = Literal.eval v l := by
      simp [Literal.eval,force u hu,force v hv]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl
    · have no := same x z hx hz
      rw [xa,za] at no
      contradiction
    · have no := same x y hx hy
      rw [xb,yb] at no
      contradiction
    · have no := same x y hx hy
      rw [xc,yc] at no
      contradiction

private theorem fold_ready (todo base : CNF Nat) (narrow : LocalBinary.Binary base)
    (ready : Ready (base,todo)) :
    (todo.foldl LocalBinary.insertRow (base,[])).2 = [] := by
  induction todo generalizing base with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨len,forced⟩ := ready r List.mem_cons_self
    obtain ⟨p,installed⟩ := tryRow_forced narrow len forced
    have pwidth := (LocalBinary.tryRow_spec narrow installed).1
    simp only [List.foldl_cons,LocalBinary.insertRow,installed]
    apply ih
    · intro q present
      rcases List.mem_cons.mp present with rfl | older
      · exact pwidth.le
      · exact narrow _ older
    · intro q present
      obtain ⟨width,l,where_,bit,forces⟩ := ready q (List.mem_cons_of_mem _ present)
      refine ⟨width,l,where_,bit,fun x hx => ?_⟩
      have both : (Clause.eval x p && base.eval x) = true := hx
      exact forces x (Bool.and_eq_true_iff.mp both).2

theorem phase_ready {f : CNF Nat} {v : Nat} {b : Bool}
    (ready : Ready (LocalBinary.start (pin f v b))) : (phase f v b).isSome = true := by
  let g := pin f v b
  let s := LocalBinary.start g
  have swept : (LocalBinary.sweep s).2 = [] := by
    rw [LocalBinary.sweep,fold_ready s.2 s.1 (LocalBinary.start_binary g) ready]
    rfl
  have fixed : LocalBinary.Fixed (LocalBinary.sweep s) := by simp [LocalBinary.Fixed,swept]
  have repeat_ (k : Nat) : LocalBinary.sweep^[k] (LocalBinary.sweep s) = LocalBinary.sweep s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,LocalBinary.sweep_of_fixed fixed]
  have result : (LocalBinary.saturate g).2 = [] := by
    unfold LocalBinary.saturate
    rw [Function.iterate_succ_apply,repeat_]
    exact swept
  change (LocalBinary.tryBinary g).isSome = true
  simp [LocalBinary.tryBinary,LocalBinary.finishBinary,result]

theorem scan_answers_ready {f : CNF Nat} {v : Nat}
    (seen : v ∈ f.vars) (ready : ∀ b, Ready (LocalBinary.start (pin f v b))) :
    (scan f).isSome = true :=
  scan_finds seen (tryAt_finds fun b => phase_ready (ready b))

end CanonicalResidual.BinaryLookahead

#print axioms CanonicalResidual.BinaryLookahead.phase_ready
