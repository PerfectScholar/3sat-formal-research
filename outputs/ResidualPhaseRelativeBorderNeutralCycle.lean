import ResidualPhaseRelativeBorderNeutralPivotNative

/-! A ring of complementary triples can have an unrestricted exterior relation. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL Cslib.Complexity

abbrev Gate := Nat × Nat × Nat

def left (g : Gate) : Nat := g.1
def right (g : Gate) : Nat := g.2.1
def port (g : Gate) : Nat := g.2.2

def signed (g : Gate) (b : Bool) : Clause Nat := [(left g,b),(right g,b),(port g,b)]
def gateRows (g : Gate) : CNF Nat := [signed g true,signed g false]
def rows (ring : List Gate) : CNF Nat := ring.flatMap gateRows
def inside (ring : List Gate) : List Nat := ring.map left
def ports (ring : List Gate) : List Nat := ring.map port

def Mix (x y p : Bool) : Prop := x≠p ∨ y≠p

private theorem gate_eval (g : Gate) (a : Nat → Bool) :
    (gateRows g).eval a=true ↔ Mix (a (left g)) (a (right g)) (a (port g)) := by
  cases l : a (left g) <;> cases r : a (right g) <;> cases p : a (port g) <;>
    simp [gateRows,signed,Mix,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,l,r,p]

def Walk : List Bool → Bool → Bool → Prop
  | [], x, y => x=y
  | p::ps, x, y => ∃ bit, Mix x bit p ∧ Walk ps bit y

private def Dense (rel : Bool → Bool → Prop) : Prop :=
  ∃ i j, ∀ x y, x≠i ∨ y≠j → rel x y

private theorem dense_walk (ps : List Bool) (p : Bool) : Dense (Walk (p::ps)) := by
  induction ps generalizing p with
  | nil => exact ⟨p,p,fun _ y differs => ⟨y,differs,rfl⟩⟩
  | cons q rest ih =>
    obtain ⟨i,j,available⟩ := ih q
    refine ⟨p,j,fun x y differs => ?_⟩
    rcases differs with first | last
    · have off : (!i)≠i := by cases i <;> decide
      exact ⟨!i,.inl first,available _ _ (.inl off)⟩
    · have off : (!p)≠p := by cases p <;> decide
      exact ⟨!p,.inr off,available _ _ (.inr last)⟩

theorem closed_walk_exists (ps : List Bool) (p : Bool) : ∃ bit, Walk (p::ps) bit bit := by
  obtain ⟨i,j,ok⟩ := dense_walk ps p
  exact ⟨!i,ok _ _ (.inl (by cases i <;> decide))⟩

private theorem realize {root : Nat} (g : Gate) (rest : List Gate) (a : Nat → Bool)
    (link : (g::rest).map right = inside rest ++ [root]) (unique : (inside (g::rest)).Nodup)
    (rootAway : root∉inside rest) (disjoint : ∀ p∈ports (g::rest), p∉inside (g::rest))
    (route : Walk ((g::rest).map (fun q => a (port q))) (a (left g)) (a root)) :
    ∃ b : Nat → Bool, (∀ v∉inside rest, b v=a v) ∧ (rows (g::rest)).eval b=true := by
  induction rest generalizing g a with
  | nil =>
    have endpoint : right g=root := by simpa [inside] using link
    obtain ⟨bit,mixed,rfl⟩ := route
    refine ⟨a,fun _ _ => rfl,?_⟩
    simpa [rows,gate_eval,endpoint] using mixed
  | cons h hs ih =>
    obtain ⟨adjacent,links⟩ : right g=left h ∧ (h::hs).map right=inside hs++[root] := by
      simpa only [inside,List.map_cons,List.cons_append,List.cons.injEq] using link
    obtain ⟨bit,head,path⟩ := route
    let next := Function.update a (left h) bit
    have separate : left g∉inside (h::hs) := (List.nodup_cons.mp unique).1
    have tailUnique : (inside (h::hs)).Nodup := (List.nodup_cons.mp unique).2
    have rootOff : root≠left h := fun eq => rootAway (List.mem_cons.mpr (.inl eq))
    have rootTail : root∉inside hs := fun seen => rootAway (List.mem_cons_of_mem _ seen)
    have portOff (q : Gate) (hq : q∈g::h::hs) : port q∉inside (g::h::hs) :=
      disjoint (port q) (List.mem_map_of_mem hq)
    have nextPort (q : Gate) (hq : q∈g::h::hs) : next (port q)=a (port q) :=
      Function.update_of_ne (fun eq => portOff q hq (by simp [inside,eq])) _ _
    have samePorts : (h::hs).map (fun q => next (port q))=(h::hs).map (fun q => a (port q)) :=
      List.map_congr_left (fun q hq => nextPort q (List.mem_cons_of_mem _ hq))
    have tailPath : Walk ((h::hs).map (fun q => next (port q))) (next (left h)) (next root) := by
      rw [samePorts,show next (left h)=bit from Function.update_self ..,
        show next root=a root from Function.update_of_ne rootOff ..]
      exact path
    obtain ⟨b,agrees,restModel⟩ := ih h next links tailUnique rootTail
      (fun p hp hIn => disjoint p (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hIn)) tailPath
    have same (v : Nat) (off : v∉inside (h::hs)) : b v=a v := by
      have away : v≠left h := fun eq => off (List.mem_cons.mpr (.inl eq))
      exact (agrees v (fun h => off (List.mem_cons_of_mem _ h))).trans (Function.update_of_ne away ..)
    refine ⟨b,same,?_⟩
    have first : (gateRows g).eval b=true := by
      apply (gate_eval g b).mpr
      have atNext : b (left h)=bit :=
        (agrees _ (List.nodup_cons.mp tailUnique).1).trans (Function.update_self ..)
      have atPort : b (port g)=a (port g) :=
        same _ (fun seen => portOff g List.mem_cons_self (List.mem_cons_of_mem _ seen))
      rw [same _ separate,adjacent,atNext,atPort]
      exact head
    change (gateRows g ++ rows (h::hs)).eval b=true
    simp [CNF.eval_append,first,restModel]

def Shape (ring : List Gate) : Prop :=
  ring ≠ [] ∧ (inside ring).Nodup ∧ ring.map right = (inside ring).drop 1 ++ (inside ring).take 1 ∧
  ∀ p∈ports ring, p∉inside ring

theorem exterior_extends {ring : List Gate} (closed : Shape ring) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ v∉inside ring, b v=a v) ∧ (rows ring).eval b=true := by
  cases ring with
  | nil => exact (closed.1 rfl).elim
  | cons g gs =>
    obtain ⟨_,distinct,align,apart⟩ := closed
    obtain ⟨bit,walk⟩ := closed_walk_exists (gs.map fun q => a (port q)) (a (port g))
    let next := Function.update a (left g) bit
    have portsSame : (g::gs).map (fun q => next (port q))=(g::gs).map (fun q => a (port q)) := by
      apply List.map_congr_left
      intro q used
      exact Function.update_of_ne (fun same => apart _ (List.mem_map_of_mem used) (by simp [inside,same])) .. 
    have nextWalk : Walk ((g::gs).map fun q => next (port q)) (next (left g)) (next (left g)) := by
      rw [portsSame,show next (left g)=bit from Function.update_self ..]
      exact walk
    obtain ⟨b,same,done⟩ := realize g gs next align distinct (List.nodup_cons.mp distinct).1 apart nextWalk
    refine ⟨b,fun v off => (same v (fun h => off (List.mem_cons_of_mem _ h))).trans ?_,done⟩
    exact Function.update_of_ne (fun eq => off (List.mem_cons.mpr (.inl eq))) ..

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
