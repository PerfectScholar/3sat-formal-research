import ResidualSameScopePairAffineProjection
import ResidualPairEraseSemanticHardnessNative

/-! A family of exact four-name projected exclusions can encode arbitrary
exact 3-SAT even when every block shares the same visible reference. -/
namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Eqn Equations)

set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

abbrev Denials := List Equations

def relative (a : Nat → Bool) (v : Nat) : Bool := a v ^^ a 0

def make (c : Clause Nat) : Equations :=
  let l := c.getD 0 (0,false)
  let r := c.getD 1 (0,false)
  let s := c.getD 2 (0,false)
  [⟨[0,l.1],!l.2⟩,⟨[r.1,s.1],r.2 ^^ s.2⟩,⟨[0,r.1],!r.2⟩]

def blank : Eqn := ⟨[],false⟩

def guess (d : Equations) : Clause Nat :=
  let l := d.getD 0 blank
  let r := d.getD 1 blank
  let s := d.getD 2 blank
  [(l.vars.getD 1 0,!l.rhs),(r.vars.getD 0 0,!s.rhs),(r.vars.getD 1 0,!(r.rhs ^^ s.rhs))]

def nonzero (c : Clause Nat) : Bool := c.all fun l => l.1 != 0

def readRow (d : Equations) : Clause Nat :=
  let c := guess d
  if nonzero c && (make c == d) then c else []

def decode (ds : Denials) : CNF Nat := ds.map readRow

def Legal (ds : Denials) : Prop := (decode ds).IsExactThreeDistinct

def Avoids (ds : Denials) (a : Nat → Bool) : Prop := ∀ d ∈ ds,¬ d.Holds a

def Sat (ds : Denials) : Prop := ∃ a : Nat → Bool,Avoids ds a

def language : Set Denials := {ds | Legal ds ∧ Sat ds}

private theorem phase_relation :
    ∀ g x y z b c d : Bool,
      (¬ ((g ^^ x) = !b ∧ (y ^^ z) = (c ^^ d) ∧ (g ^^ y) = !c)) ↔
        ((((x ^^ g) == b) || ((y ^^ g) == c) || ((z ^^ g) == d)) = true) := by decide

theorem make_exact {c : Clause Nat} (shape : c.IsExactThreeDistinct) (a : Nat → Bool) :
    ¬ (make c).Holds a ↔ c.eval (relative a) = true := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  simpa [make,relative,AffineSystem.Holds,AffineEquation.Holds,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.add_eq_xor,Bool.zero_eq_false,
    and_assoc,or_assoc] using phase_relation (a 0) (a x) (a y) (a z) b c d

theorem guess_make {c : Clause Nat} (shape : c.IsExactThreeDistinct) : guess (make c) = c := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  cases b <;> cases c <;> cases d <;> rfl

theorem read_make {c : Clause Nat} (shape : c.IsExactThreeDistinct) (nz : nonzero c = true) :
    readRow (make c) = c := by
  simp [readRow,guess_make shape,nz]

theorem read_sound {d : Equations} (accepted : (readRow d).IsExactThreeDistinct) :
    make (readRow d) = d ∧ nonzero (readRow d) = true := by
  simp only [readRow] at accepted ⊢
  split at accepted <;> rename_i h
  · have both : nonzero (guess d) = true ∧ make (guess d) = d := by simpa [Bool.and_eq_true] using h
    simp [both.1,both.2]
  · simp [Clause.IsExactThreeDistinct] at accepted

theorem well_formed_row (d : Equations) :
    (readRow d).IsExactThreeDistinct ↔
      ∃ c : Clause Nat,c.IsExactThreeDistinct ∧ nonzero c = true ∧ make c = d := by
  constructor
  · intro h
    have shape := read_sound h
    exact ⟨readRow d,h,shape.2,shape.1⟩
  · rintro ⟨c,good,nz,rfl⟩
    simpa [read_make good nz] using good

theorem decode_pointwise {ds : Denials} (good : Legal ds) (a : Nat → Bool) :
    Avoids ds a ↔ (decode ds).eval (relative a) = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro allowed c hc
    obtain ⟨d,used,rfl⟩ := List.mem_map.mp hc
    have shape := good _ (List.mem_map_of_mem used)
    exact (make_exact shape a).mp (by rw [(read_sound shape).1]; exact allowed d used)
  · intro sat d hd
    have row : readRow d ∈ decode ds := List.mem_map_of_mem hd
    have shape := good _ row
    rw [← (read_sound shape).1]
    exact (make_exact shape a).mpr (sat _ row)

private theorem decoded_nonzero {ds : Denials} (good : Legal ds) {v : Nat} (used : v ∈ (decode ds).vars) :
    v ≠ 0 := by
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have shape := good _ (List.mem_map_of_mem hd)
  have zeros := (read_sound shape).2
  have nz := List.all_eq_true.mp zeros (v,b) hb
  simpa using nz

theorem decode_sat {ds : Denials} (good : Legal ds) :
    Sat ds ↔ (decode ds).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨relative a,(decode_pointwise good a).mp model⟩
  · rintro ⟨a,model⟩
    let b := fun v => if v = 0 then false else a v
    have agrees : ∀ v ∈ (decode ds).vars,relative b v = a v := by
      intro v hv
      simp [relative,b,decoded_nonzero good hv]
    exact ⟨b,(decode_pointwise good b).mpr ((CNF.eval_congr agrees).trans model)⟩

theorem decode_language (ds : Denials) : ds ∈ language ↔ decode ds ∈ EUThreeSAT := by
  change Legal ds ∧ Sat ds ↔ Legal ds ∧ (decode ds).Satisfiable
  exact and_congr_right decode_sat

def renumber (l : Literal Nat) : Literal Nat := (l.1 + 1,l.2)

def shift (f : CNF Nat) : CNF Nat := f.relabel (· + 1)

def encode (f : CNF Nat) : Denials := (shift f).map make

theorem shift_exact (f : CNF Nat) : (shift f).Satisfiable ↔ f.Satisfiable := by
  exact CNF.satisfiable_relabel (show Function.Injective fun n : Nat => n + 1 from by
    intro x y h
    change x + 1 = y + 1 at h
    omega) f

private theorem shift_rows (f : CNF Nat) : shift f = f.map (List.map renumber) := rfl

theorem shift_good {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (shift f).IsExactThreeDistinct ∧ ∀ c ∈ shift f,nonzero c = true := by
  rw [shift_rows]
  constructor
  · intro c used
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp used
    obtain ⟨l,r,s,rfl,hlr,hls,hrs⟩ := Clause.isExactThreeDistinct_iff.mp (shape _ hs)
    apply Clause.isExactThreeDistinct_iff.mpr
    exact ⟨renumber l,renumber r,renumber s,rfl,by simpa [renumber] using hlr,
      by simpa [renumber] using hls,by simpa [renumber] using hrs⟩
  · intro c used
    obtain ⟨src,_,rfl⟩ := List.mem_map.mp used
    simp [nonzero,renumber,List.all_eq_true]

theorem decode_encode {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    decode (encode f) = shift f := by
  have good := shift_good shape
  rw [decode,encode,List.map_map]
  calc
    (shift f).map (readRow ∘ make) = (shift f).map id := by
      apply List.map_congr_left
      intro c used
      exact read_make (good.1 _ used) (good.2 _ used)
    _ = shift f := List.map_id _

theorem encode_legal {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Legal (encode f) := by
  unfold Legal
  rw [decode_encode shape]
  exact (shift_good shape).1

theorem encode_sat {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Sat (encode f) ↔ f.Satisfiable := by
  rw [decode_sat (encode_legal shape),decode_encode shape,shift_exact]

theorem encode_counts (f : CNF Nat) : (encode f).length = f.length ∧
    ∀ d ∈ encode f,d.length = 3 ∧ ∀ e ∈ d,e.vars.length = 2 := by
  refine ⟨by simp [encode,shift_rows],?_⟩
  intro d used
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
  simp [make]

def normalize (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then f else PairEraseSemantic.emptyCube

def reduce (f : CNF Nat) : Denials := encode (normalize f)

theorem normalize_shape (f : CNF Nat) : (normalize f).IsExactThreeDistinct := by
  unfold normalize
  split
  · exact (EUThreeSAT.syntaxCheck_iff f).mp ‹_›
  · exact PairEraseSemantic.emptyCube_width

theorem normalize_exact (f : CNF Nat) : (normalize f).Satisfiable ↔ f ∈ EUThreeSAT := by
  change (normalize f).Satisfiable ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases h : EUThreeSAT.syntaxCheck f
  · have no : ¬ f.IsExactThreeDistinct := fun good =>
      Bool.false_ne_true (h.symm.trans ((EUThreeSAT.syntaxCheck_iff f).mpr good))
    simp [normalize,h,no,PairEraseSemantic.emptyCube_unsat]
  · have yes := (EUThreeSAT.syntaxCheck_iff f).mp h
    simp [normalize,h,yes]

theorem reduce_exact (f : CNF Nat) : reduce f ∈ language ↔ f ∈ EUThreeSAT := by
  change Legal (encode (normalize f)) ∧ Sat (encode (normalize f)) ↔ f ∈ EUThreeSAT
  rw [and_iff_right (encode_legal (normalize_shape f)),encode_sat (normalize_shape f),normalize_exact]

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family

