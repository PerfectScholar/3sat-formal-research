import ResidualProbeTrace
import SupportBlindRecovery
import CslibFrontier.Computability.Complexity.Problems.XORSAT

/-! Extract affine consequences from certified clauses over binary-encoded names. -/
namespace CanonicalResidual.AffineCertificate

open Cslib.Logic.PL Cslib.Complexity

abbrev Gate := Nat × Nat × Nat × Bool

def rows (g : Gate) : CNF Nat :=
  let (x,y,z,b) := g
  [[(x,true),(y,true),(z,b)],[(x,true),(y,false),(z,!b)],
   [(x,false),(y,true),(z,!b)],[(x,false),(y,false),(z,b)]]

def equation (g : Gate) : AffineEquation Nat :=
  let (x,y,z,b) := g
  ⟨[x,y,z],b⟩

theorem rows_equation (a : Nat → Bool) (g : Gate) :
    (rows g).eval a = true ↔ (equation g).Holds a := by
  obtain ⟨x,y,z,b⟩ := g
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> cases b <;>
    simp [rows,equation,AffineEquation.Holds,CNF.eval_cons,Clause.eval_cons,Literal.eval,
      hx,hy,hz,Bool.add_eq_xor]

def gateAt (r : Clause Nat) : Gate :=
  let a := r.getD 0 (0,false)
  let b := r.getD 1 (0,false)
  let c := r.getD 2 (0,false)
  (a.1,b.1,c.1,Bool.xor (Bool.xor a.2 b.2) c.2)

def covers (f : CNF Nat) (r : Clause Nat) : Bool :=
  f.any fun c => c.all fun l => r.contains l

theorem covers_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (model : f.eval a = true) (h : covers f r = true) : r.eval a = true := by
  obtain ⟨c,hc,sub⟩ := List.any_eq_true.mp h
  obtain ⟨l,hl,satisfied⟩ :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
  exact (Clause.eval_eq_true_iff ..).mpr
    ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl),satisfied⟩

theorem covers_of_mem {f : CNF Nat} {r : Clause Nat} (h : r ∈ f) : covers f r = true :=
  List.any_eq_true.mpr ⟨r,h,List.all_eq_true.mpr fun _ hl => List.contains_iff_mem.mpr hl⟩

def eligible (f : CNF Nat) (r : Clause Nat) : Bool :=
  (r.length == 3) && (rows (gateAt r)).all (covers f)

def extract (f : CNF Nat) : XORSAT.System :=
  (f.filter (eligible f)).map (equation ∘ gateAt)

theorem extract_holds {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (extract f).Holds a := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have pass := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2).2
  apply (rows_equation ..).mp
  exact (CNF.eval_eq_true_iff ..).mpr
    (fun q hq => covers_sound model (List.all_eq_true.mp pass q hq))

theorem offered_of_rows {f : CNF Nat} {g : Gate} (present : rows g ⊆ f) :
    equation g ∈ extract f := by
  obtain ⟨x,y,z,b⟩ := g
  let r : Clause Nat := [(x,true),(y,true),(z,b)]
  have same : gateAt r = (x,y,z,b) := by cases b <;> rfl
  have receipt : r ∈ f := present (by simp [rows,r])
  apply List.mem_map.mpr
  refine ⟨r,List.mem_filter.mpr ⟨receipt,?_⟩,congrArg equation same⟩
  unfold eligible
  rw [same]
  exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr (fun q hq => covers_of_mem (present hq))⟩

def reject (f : CNF Nat) : Bool := !XORSAT.solve (extract f)

theorem reject_sound {f : CNF Nat} (h : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have affine := (XORSAT.solve_eq_true_iff _).mpr ⟨a,extract_holds model⟩
  simp [reject,affine] at h

theorem reject_of_rows {f : CNF Nat} {gs : List Gate} (all : ∀ g ∈ gs, rows g ⊆ f)
    (contradiction : ¬ XORSAT.Satisfiable (gs.map equation)) : reject f = true := by
  unfold reject
  cases sat : XORSAT.solve (extract f)
  · rfl
  exfalso
  obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp sat
  apply contradiction
  refine ⟨a,fun e he => ?_⟩
  obtain ⟨g,used,rfl⟩ := List.mem_map.mp he
  exact ha _ (offered_of_rows (all g used))

def assumptions (r : Clause Nat) : CNF Nat :=
  r.map fun l => [(l.1,!l.2)]

theorem assumptions_false {r : Clause Nat} {a : Nat → Bool} (no : r.eval a = false) :
    (assumptions r).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
  have unsupported : a l.1 ≠ l.2 := fun same => by
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,same⟩
    simp [no] at yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨(l.1,!l.2),by simp,?_⟩
  change a l.1 = !l.2
  cases h : l.2 <;> cases b : a l.1 <;> simp_all

def certifies (f : CNF Nat) (r : Clause Nat) : Bool :=
  Probe.scan 2 (assumptions r ++ f)

theorem certifies_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (h : certifies f r = true) (model : f.eval a = true) : r.eval a = true := by
  cases value : r.eval a with
  | true => rfl
  | false =>
    exact (Probe.scan_sound h ⟨a,by simp [CNF.eval_append,assumptions_false value,model]⟩).elim

def checkedRows (f : CNF Nat) : CNF Nat := (SupportBlindRecovery.recover f).filter (certifies f)

theorem checkedRows_eval {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (checkedRows f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun _ hr => certifies_sound (List.mem_filter.mp hr).2 model)

def rejectWithHints (f : CNF Nat) : Bool := reject (f ++ checkedRows f)

theorem rejectWithHints_sound {f : CNF Nat} (h : rejectWithHints f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  exact reject_sound h ⟨a,by simp [CNF.eval_append,model,checkedRows_eval model]⟩

end CanonicalResidual.AffineCertificate

#print axioms CanonicalResidual.AffineCertificate.reject_sound
#print axioms CanonicalResidual.AffineCertificate.rejectWithHints_sound
