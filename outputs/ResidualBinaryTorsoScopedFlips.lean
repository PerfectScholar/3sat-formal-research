import FlipNormalization
import ResidualBinaryTorsoTwoCutSymmetricNative
import CslibFrontier.Computability.Complexity.Problems.XORSAT

/-! Allowed sign translations of the forbidden tuples of each ordered scope. -/
namespace CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips

open Cslib.Logic.PL Cslib.Complexity
open FlipNormalization (Stabilizes)

abbrev Word := Bool × Bool × Bool
abbrev Half := (Bool × Bool) × (Bool × Bool)
abbrev Table := Half × Half
abbrev Scope := Nat × Nat × Nat

def words : List Word := [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
  (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem words_complete (w : Word) : w ∈ words := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> decide

def tabulate (f : Word → Bool) : Table :=
  (((f (false,false,false),f (false,false,true)),(f (false,true,false),f (false,true,true))),
   ((f (true,false,false),f (true,false,true)),(f (true,true,false),f (true,true,true))))

def bit (t : Table) (w : Word) : Bool :=
  let a := if w.1 then t.2 else t.1
  let b := if w.2.1 then a.2 else a.1
  if w.2.2 then b.2 else b.1

@[simp] theorem bit_tabulate (f : Word → Bool) (w : Word) : bit (tabulate f) w = f w := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> rfl

def shift (w m : Word) : Word := (w.1 ^^ m.1,w.2.1 ^^ m.2.1,w.2.2 ^^ m.2.2)

def parity (d m : Word) : Bool := ((d.1 && m.1) ^^ (d.2.1 && m.2.1)) ^^ (d.2.2 && m.2.2)

def permits (t : Table) (m : Word) : Bool := words.all fun w => bit t w == bit t (shift w m)

def normals (t : Table) : List Word := words.filter fun d => words.all fun m => !permits t m || !parity d m

theorem permits_iff (t : Table) (m : Word) : permits t m = true ↔ ∀ w, bit t w = bit t (shift w m) := by
  simp only [permits,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h w => h w (words_complete w),fun h w _ => h w⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem local_exhaustive : ∀ (t : Table) (m : Word),
    permits t m = (normals t).all (fun d => !parity d m) := by decide +kernel

theorem local_annihilator (t : Table) (m : Word) :
    permits t m = true ↔ ∀ d ∈ normals t, parity d m = false := by
  rw [local_exhaustive]
  simp [List.all_eq_true]

def restrict (s : Scope) (a : Nat → Bool) : Word := (a s.1,a s.2.1,a s.2.2)

def row (s : Scope) (w : Word) : Clause Nat := [(s.1,!w.1),(s.2.1,!w.2.1),(s.2.2,!w.2.2)]

def scopeAt (r : Clause Nat) : Scope := ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1,(r.getD 2 (0,false)).1)

def wordAt (r : Clause Nat) : Word := (!(r.getD 0 (0,false)).2,!(r.getD 1 (0,false)).2,!(r.getD 2 (0,false)).2)

theorem row_scope (s : Scope) (w : Word) : scopeAt (row s w) = s := by
  obtain ⟨x,y,z⟩ := s
  rfl

theorem row_word (s : Scope) (w : Word) : wordAt (row s w) = w := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> rfl

theorem row_reconstruct {r : Clause Nat} (h : r.length = 3) : row (scopeAt r) (wordAt r) = r := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,rfl⟩ := List.length_eq_three.mp h
  cases a <;> cases b <;> cases c <;> rfl

theorem row_fails (s : Scope) (w : Word) (a : Nat → Bool) :
    (row s w).eval a = false ↔ restrict s a = w := by
  obtain ⟨x,y,z⟩ := s
  obtain ⟨u,v,w⟩ := w
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    cases u <;> cases v <;> cases w <;>
    simp [row,restrict,Clause.eval_cons,Literal.eval,hx,hy,hz]

def scopeList (f : CNF Nat) : List Scope := (f.map scopeAt).dedup

def tableAt (f : CNF Nat) (s : Scope) : Table := tabulate fun w => f.contains (row s w)

def Width (f : CNF Nat) : Prop := ∀ r ∈ f, r.length = 3

def width (f : CNF Nat) : Bool := f.all fun r => r.length == 3

theorem width_exact (f : CNF Nat) : width f = true ↔ Width f := by
  simp [width,Width,List.all_eq_true]

theorem eval_scopes {f : CNF Nat} (h : Width f) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ s ∈ scopeList f, bit (tableAt f s) (restrict s a) = false := by
  constructor
  · intro yes s _
    simp only [tableAt,bit_tabulate]
    apply Bool.eq_false_iff.mpr
    intro bad
    have inF := List.contains_iff_mem.mp bad
    have good := (CNF.eval_eq_true_iff ..).mp yes _ inF
    have no := (row_fails s (restrict s a) a).mpr rfl
    rw [no] at good
    contradiction
  · intro models
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have known : scopeAt r ∈ scopeList f := List.mem_dedup.mpr (List.mem_map_of_mem hr)
    have safe := models _ known
    have same := row_reconstruct (h r hr)
    cases value : r.eval a with
    | true => rfl
    | false =>
      have bad := (row_fails (scopeAt r) (wordAt r) a).mp ((congrArg (Clause.eval a) same).trans value)
      simp only [tableAt,bit_tabulate,bad,same] at safe
      exact Bool.noConfusion (safe.symm.trans (List.contains_iff_mem.mpr hr))

def equation (s : Scope) (d : Word) : AffineEquation Nat :=
  ⟨(if d.1 then [s.1] else []) ++ (if d.2.1 then [s.2.1] else []) ++ (if d.2.2 then [s.2.2] else []),false⟩

theorem equation_exact (s : Scope) (d : Word) (a : Nat → Bool) :
    (equation s d).Holds a ↔ parity d (restrict s a) = false := by
  obtain ⟨x,y,z⟩ := s
  obtain ⟨i,j,k⟩ := d
  cases i <;> cases j <;> cases k <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [equation,AffineEquation.Holds,restrict,parity,hx,hy,hz,Bool.add_eq_xor,Bool.zero_eq_false]

def equations (f : CNF Nat) (s : Scope) : XORSAT.System := (normals (tableAt f s)).map (equation s)

def compile (f : CNF Nat) : XORSAT.System := (scopeList f).flatMap (equations f)

theorem compile_exact (f : CNF Nat) (a : Nat → Bool) :
    (compile f).Holds a ↔ ∀ s ∈ scopeList f, permits (tableAt f s) (restrict s a) = true := by
  simp only [compile,AffineSystem.Holds,List.mem_flatMap]
  constructor
  · intro model s hs
    apply (local_annihilator _ _).mpr
    intro d hd
    exact (equation_exact s d a).mp (model _ ⟨s,hs,List.mem_map_of_mem hd⟩)
  · rintro localProof _ ⟨s,hs,inS⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inS
    exact (equation_exact s d a).mpr ((local_annihilator _ _).mp (localProof s hs) d hd)

theorem certified_stabilizes {f : CNF Nat} (h : Width f) {m : Nat → Bool} (cert : (compile f).Holds m) :
    Stabilizes (fun a => f.eval a = true) m := by
  intro a
  change f.eval a = true ↔ f.eval (FlipNormalization.xor a m) = true
  rw [eval_scopes h,eval_scopes h]
  have same (s : Scope) (hs : s ∈ scopeList f) :
      bit (tableAt f s) (restrict s a) = bit (tableAt f s) (restrict s (FlipNormalization.xor a m)) :=
    (permits_iff _ _).mp ((compile_exact f m).mp cert s hs) (restrict s a)
  constructor <;> intro model s hs
  · exact (same s hs).symm.trans (model s hs)
  · exact (same s hs).trans (model s hs)

def pinRows (p : Pins) (d : Bits) : XORSAT.System := [⟨[p.1],d.1⟩,⟨[p.2],d.2⟩]

def projected (q : Query) (d : Bits) : Bool := width q.1 && XORSAT.solve (pinRows q.2 d ++ compile q.1)

theorem projected_exact (q : Query) (d : Bits) :
    projected q d = true ↔ Width q.1 ∧ ∃ m : Nat → Bool,
      (compile q.1).Holds m ∧ m q.2.1 = d.1 ∧ m q.2.2 = d.2 := by
  rw [projected,Bool.and_eq_true,width_exact,XORSAT.solve_eq_true_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro m
  simp [AffineSystem.Holds,AffineEquation.Holds,pinRows]
  tauto

def addBits (a b : Bits) : Bits := (a.1 ^^ b.1,a.2 ^^ b.2)

theorem projected_admits {q : Query} {d : Bits} (hit : projected q d = true) (b : Bits) :
    admits q b ↔ admits q (addBits b d) := by
  obtain ⟨wide,m,cert,ml,mr⟩ := (projected_exact q d).mp hit
  have valid := certified_stabilizes wide cert
  constructor
  · rintro ⟨a,ok,al,ar⟩
    exact ⟨FlipNormalization.xor a m,(valid a).mp ok,
      by simp [FlipNormalization.xor,addBits,al,ml],by simp [FlipNormalization.xor,addBits,ar,mr]⟩
  · rintro ⟨a,ok,al,ar⟩
    exact ⟨FlipNormalization.xor a m,(valid a).mp ok,
      by simp [FlipNormalization.xor,addBits,al,ml],by simp [FlipNormalization.xor,addBits,ar,mr]⟩

def full (q : Query) : Bool :=
  width q.1 &&
    (let sys := compile q.1
     XORSAT.solve (pinRows q.2 (true,false) ++ sys) && XORSAT.solve (pinRows q.2 (false,true) ++ sys))

theorem full_exact (q : Query) :
    full q = true ↔ projected q (true,false) = true ∧ projected q (false,true) = true := by
  simp [full,projected,Bool.and_eq_true, and_left_comm,and_assoc]

theorem full_orbit {q : Query} (h : full q = true) (b : Bits) : admits q b ↔ admits q (false,false) := by
  obtain ⟨x,y⟩ := (full_exact q).mp h
  obtain ⟨u,v⟩ := b
  cases u <;> cases v
  · rfl
  · exact projected_admits y (false,true)
  · exact projected_admits x (true,false)
  · exact (projected_admits x (true,true)).trans (projected_admits y (false,true))

theorem full_sat {q : Query} (h : full q = true) : q.1.Satisfiable ↔ (withBits q (false,false)).Satisfiable := by
  rw [withBits_exact]
  constructor
  · rintro ⟨a,ha⟩
    exact (full_orbit h (a q.2.1,a q.2.2)).mp ⟨a,ha,rfl,rfl⟩
  · rintro ⟨a,ha,_,_⟩
    exact ⟨a,ha⟩

def tryFull (q : Query) : Option Bool := if full q then Early.phase q.2 q.1 (false,false) else none

theorem tryFull_exact {q : Query} {b : Bool} (h : tryFull q = some b) : b = true ↔ q.1.Satisfiable := by
  unfold tryFull at h
  split at h
  · rename_i yes
    exact (Articulation.Contraction.Sweep.solve_exact h).trans (full_sat yes).symm
  · contradiction

end CanonicalResidual.BinaryTorsoPath.TwoCut.ScopedFlips
