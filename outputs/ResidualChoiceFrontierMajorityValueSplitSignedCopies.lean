import ResidualChoiceFrontierMajorityValueSplitSignedSharing

/-! The phase at each occurrence can be renamed while its decoded value stays fixed. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

abbrev Swaps := Bool × Bool × Bool
abbrev Local := Triple × Triple × Swaps
abbrev Layout := List Local

def source (f : Layout) : Form := f.map Prod.fst

def switch (flip : Bool) (x : Value) : Value :=
  if !flip then x else if x == before then after else if x == after then before else escape

@[simp] theorem switch_escape (flip : Bool) : switch flip escape = escape := by
  cases flip <;> rfl

@[simp] theorem switch_false (x : Value) : switch false x = x := rfl

@[simp] theorem switch_twice (flip : Bool) (x : Value) : switch flip (switch flip x) = x := by
  cases flip <;> rcases x with _ | (_ | _) <;> rfl

theorem switch_injective (flip : Bool) : Function.Injective (switch flip) := fun _ _ eq => by
  simpa using congrArg (switch flip) eq

@[simp] theorem switch_reads (flip : Bool) (x : Value) : decode (switch flip x) = decode x := by
  cases flip <;> rcases x with _ | (_ | _) <;> rfl

theorem switch_vote (flip : Bool) (a b c : Value) (v w : Nat) :
    switch flip (phaseRule.apply v a b c) =
      phaseRule.apply w (switch flip a) (switch flip b) (switch flip c) := by
  cases flip <;> rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> rfl

private def wordSwitch (g : Swaps) (a : Word) : Word :=
  [switch g.1 (a.getD 0 before),switch g.2.1 (a.getD 1 before),switch g.2.2 (a.getD 2 before)]

def rows (g : Swaps) : List Word := SignedBarrier.singlePortNAE.2.map (wordSwitch g)

def table (r : Local) : Table := ([r.2.1.1,r.2.1.2.1,r.2.1.2.2],rows r.2.2)

private theorem word_width (w : Word) (used : w ∈ SignedBarrier.singlePortNAE.2) : w.length = 3 := by
  change w ∈ [[before,before,before],[before,escape,before],[after,before,escape],
    [escape,before,escape],[escape,escape,after],[escape,escape,escape]] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordSwitch_twice (g : Swaps) {w : Word} (width : w.length = 3) :
    wordSwitch g (wordSwitch g w) = w := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  change [switch g.1 (switch g.1 x),switch g.2.1 (switch g.2.1 y),switch g.2.2 (switch g.2.2 z)] = _
  simp

private theorem mem_rows {g : Swaps} {w : Word} (width : w.length = 3) :
    w ∈ rows g ↔ wordSwitch g w ∈ SignedBarrier.singlePortNAE.2 := by
  constructor
  · intro h
    obtain ⟨a,used,rfl⟩ := List.mem_map.mp h
    rwa [wordSwitch_twice g (word_width a used)]
  · intro h
    exact List.mem_map.mpr ⟨_,h,wordSwitch_twice g width⟩

private def three (x y z : Value) : Assignment := fun n => if n = 0 then x else if n = 1 then y else z

private theorem word_bits (x y z : Value) :
    [x,y,z] ∈ SignedBarrier.singlePortNAE.2 ↔
      (decode x = decode y ∨ decode x = decode z) ∧
      x = code (decode x) (decode z) ∧ y = code (decode y) (decode y) ∧
      z = code (decode z) (decode x) :=
  List.contains_iff_mem.symm.trans (block_exact (0,1,2) (three x y z))

def localCodes (r : Local) (a : Assignment) : Prop :=
  let p := r.2.1.1
  let q := r.2.1.2.1
  let s := r.2.1.2.2
  (decode (a p) = decode (a q) ∨ decode (a p) = decode (a s)) ∧
    a p = switch r.2.2.1 (code (decode (a p)) (decode (a s))) ∧
    a q = switch r.2.2.2.1 (code (decode (a q)) (decode (a q))) ∧
    a s = switch r.2.2.2.2 (code (decode (a s)) (decode (a p)))

theorem table_exact (r : Local) (a : Assignment) : eval (table r) a = true ↔ localCodes r a := by
  let p := r.2.1.1
  let q := r.2.1.2.1
  let s := r.2.1.2.2
  let g := r.2.2
  have turned (k : Bool) (x y : Value) : switch k x = y ↔ x = switch k y := by
    constructor <;> intro h <;> simpa using congrArg (switch k) h
  change (rows g).contains [a p,a q,a s] = true ↔ _
  rw [List.contains_iff_mem,mem_rows rfl]
  change [switch g.1 (a p),switch g.2.1 (a q),switch g.2.2 (a s)] ∈ SignedBarrier.singlePortNAE.2 ↔ _
  rw [word_bits]
  simp only [switch_reads,turned,localCodes,p,q,s,g]

private def normalized (r : Local) (a : Assignment) : Assignment :=
  three (switch r.2.2.1 (a r.2.1.1)) (switch r.2.2.2.1 (a r.2.1.2.1)) (switch r.2.2.2.2 (a r.2.1.2.2))

private theorem normalized_exact (r : Local) (a : Assignment) :
    eval (table r) a = true ↔ eval (block (0,1,2)) (normalized r a) = true := by
  change (rows r.2.2).contains [a r.2.1.1,a r.2.1.2.1,a r.2.1.2.2] = true ↔ _
  rw [List.contains_iff_mem,mem_rows rfl]
  exact List.contains_iff_mem.symm

theorem table_closed (r : Local) : TableClosedBy phaseRule (table r) := by
  intro a b c ha hb hc
  let norm := normalized r
  have h := block_closed (0,1,2) (norm a) (norm b) (norm c)
    ((normalized_exact r a).mp ha) ((normalized_exact r b).mp hb) ((normalized_exact r c).mp hc)
  apply (normalized_exact r _).mpr
  change SignedBarrier.singlePortNAE.2.contains [
    switch r.2.2.1 (phaseRule.apply r.2.1.1 (a r.2.1.1) (b r.2.1.1) (c r.2.1.1)),
    switch r.2.2.2.1 (phaseRule.apply r.2.1.2.1 (a r.2.1.2.1) (b r.2.1.2.1) (c r.2.1.2.1)),
    switch r.2.2.2.2 (phaseRule.apply r.2.1.2.2 (a r.2.1.2.2) (b r.2.1.2.2) (c r.2.1.2.2))] = true
  rw [switch_vote _ _ _ _ _ 0,switch_vote _ _ _ _ _ 1,switch_vote _ _ _ _ _ 2]
  exact h

def link (u v : Nat) (flip : Bool) : Table :=
  ([u,v],([before,after,escape] : List Value).map (fun x => [x,switch flip x]))

theorem link_exact (u v : Nat) (flip : Bool) (a : Assignment) :
    eval (link u v flip) a = true ↔ a v = switch flip (a u) := by
  change (([before,after,escape] : List Value).map (fun x => [x,switch flip x])).contains [a u,a v] = true ↔ _
  rw [List.contains_iff_mem]
  constructor
  · rintro h
    obtain ⟨w,_,eq⟩ := List.mem_map.mp h
    simp only [List.cons.injEq,and_true] at eq
    exact eq.2.symm.trans (congrArg (switch flip) eq.1)
  · intro h
    refine List.mem_map.mpr ⟨a u,?_,by simp [h]⟩
    rcases a u with _ | (_ | _) <;> decide

theorem link_closed (u v : Nat) (flip : Bool) : TableClosedBy phaseRule (link u v flip) := by
  intro a b c ha hb hc
  apply (link_exact u v flip _).mpr
  change phaseRule.apply v (a v) (b v) (c v) = switch flip (phaseRule.apply u (a u) (b u) (c u))
  rw [(link_exact ..).mp ha,(link_exact ..).mp hb,(link_exact ..).mp hc]
  exact (switch_vote flip (a u) (b u) (c u) u v).symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
