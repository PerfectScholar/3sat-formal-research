import ResidualCyclicWindowAffineDirectedCapacitySignedSolver
import ResidualAffineClauseBatchNative
import ResidualAffineHornRecovered

/-! Three mutually exclusive columns sharing three exact-one source rows
must themselves be exact-one. Compile their affine constraints before
choosing any source offer. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

abbrev Lit := Literal Nat
abbrev Trio := Lit × Lit × Lit
abbrev Grid := Trio × Trio × Trio

def render (t : Trio) : Clause Nat := [t.1,t.2.1,t.2.2]

def defaults : Lit := (0,false)

def pack (r : Clause Nat) : Trio := (r.getD 0 defaults,r.getD 1 defaults,r.getD 2 defaults)

theorem render_pack {r : Clause Nat} (h : r.length = 3) : render (pack r) = r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  all_goals simp only [List.length_cons,List.length_nil] at h
  all_goals try omega
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  subst tail
  rfl

def rows (s : State) : List Trio :=
  ((Signed.recover s).filter fun r => r.length == 3).map pack

theorem render_mem {s : State} {t : Trio} (used : t ∈ rows s) : render t ∈ Signed.recover s := by
  obtain ⟨r,found,rfl⟩ := List.mem_map.mp used
  obtain ⟨recovered,three⟩ := List.mem_filter.mp found
  rw [render_pack (beq_iff_eq.mp three)]
  exact recovered

def permutations (t : Trio) : List Trio :=
  let (a,b,c) := t
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def ones (t : Trio) (a : Nat → Bool) : Nat :=
  (Literal.eval a t.1).toNat + (Literal.eval a t.2.1).toNat + (Literal.eval a t.2.2).toNat

theorem permutation_ones {t u : Trio} (used : u ∈ permutations t) (a : Nat → Bool) : ones u a = ones t a := by
  rcases t with ⟨x,y,z⟩
  simp only [permutations,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ones,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def transpose (g : Grid) : Grid :=
  let ((a,b,c),(d,e,f),(g,h,i)) := g
  ((a,d,g),(b,e,h),(c,f,i))

def exclusivePair (o : GuardImplicationTable.Oracle) (l k : Lit) : Bool :=
  GuardImplicationTable.precedes o l k.negate

def exclusiveColumn (o : GuardImplicationTable.Oracle) (t : Trio) : Bool :=
  exclusivePair o t.1 t.2.1 && (exclusivePair o t.1 t.2.2 && exclusivePair o t.2.1 t.2.2)

def allowed (o : GuardImplicationTable.Oracle) (g : Grid) : Bool :=
  exclusiveColumn o g.1 && (exclusiveColumn o g.2.1 && exclusiveColumn o g.2.2)

def columnRows (g : Grid) : Equations :=
  [Signed.equation (render g.1),Signed.equation (render g.2.1),Signed.equation (render g.2.2)]

def emit (o : GuardImplicationTable.Oracle) (m : Grid) : Equations :=
  let g := transpose m
  if allowed o g then columnRows g else []

private theorem negated_eval_true {l : Lit} {a : Nat → Bool}
    (h : Literal.eval a l.negate = true) : Literal.eval a l = false := by
  rcases l with ⟨v,b⟩
  cases p : a v <;> cases b <;> simp_all [Std.Sat.Literal.negate,Literal.eval]

private theorem column_sparse {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) {t : Trio}
    (ok : exclusiveColumn (GuardImplicationTable.build f) t = true) {a : Nat → Bool}
    (body : f.eval a = true) : ones t a ≤ 1 := by
  obtain ⟨ab,both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ac,bc⟩ := Bool.and_eq_true_iff.mp both
  have ban (x y : Lit) (edge : exclusivePair (GuardImplicationTable.build f) x y = true)
      (on : Literal.eval a x = true) : Literal.eval a y = false :=
    negated_eval_true ((GuardImplicationTable.precedes_exact thin x y.negate).mp edge a body on)
  have offB := ban t.1 t.2.1 ab
  have offC := ban t.1 t.2.2 ac
  have offCB := ban t.2.1 t.2.2 bc
  unfold ones
  cases ha : Literal.eval a t.1 <;> cases hb : Literal.eval a t.2.1 <;> cases hc : Literal.eval a t.2.2 <;>
    simp_all

private theorem ones_parity {t : Trio} {a : Nat → Bool} (h : ones t a = 1) :
    (Signed.equation (render t)).Holds a := by
  rw [Signed.equation_exact]
  change ([Literal.eval a t.1,Literal.eval a t.2.1,Literal.eval a t.2.2] : List Bool).sum = true
  unfold ones at h
  cases ha : Literal.eval a t.1 <;> cases hb : Literal.eval a t.2.1 <;> cases hc : Literal.eval a t.2.2 <;>
    simp_all [Bool.add_eq_xor]

theorem transpose_count (m : Grid) (a : Nat → Bool) :
    ones m.1 a + ones m.2.1 a + ones m.2.2 a =
      ones (transpose m).1 a + ones (transpose m).2.1 a + ones (transpose m).2.2 a := by
  rcases m with ⟨⟨a₁,a₂,a₃⟩,⟨b₁,b₂,b₃⟩,⟨c₁,c₂,c₃⟩⟩
  simp only [ones,transpose]
  omega

theorem columns_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) {m : Grid} {a : Nat → Bool}
    (body : f.eval a = true) (safe : allowed (GuardImplicationTable.build f) (transpose m) = true)
    (h₁ : ones m.1 a = 1) (h₂ : ones m.2.1 a = 1) (h₃ : ones m.2.2 a = 1) :
    (columnRows (transpose m)).Holds a := by
  let g := transpose m
  obtain ⟨s₁,both⟩ := Bool.and_eq_true_iff.mp safe
  obtain ⟨s₂,s₃⟩ := Bool.and_eq_true_iff.mp both
  have c₁ := column_sparse thin s₁ body
  have c₂ := column_sparse thin s₂ body
  have c₃ := column_sparse thin s₃ body
  have total := transpose_count m a
  have e₁ : ones g.1 a = 1 := by dsimp [g]; omega
  have e₂ : ones g.2.1 a = 1 := by dsimp [g]; omega
  have e₃ : ones g.2.2 a = 1 := by dsimp [g]; omega
  intro e used
  simp only [columnRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ones_parity e₁
  · exact ones_parity e₂
  · exact ones_parity e₃

private theorem recovered_ones {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2)
    {t : Trio} (used : t ∈ rows s) {a : Nat → Bool} (board : s.1.Holds a) (body : s.2.eval a = true) :
    ones t a = 1 := by
  have h := render_mem used
  obtain ⟨e,inScope,hit⟩ := List.mem_filterMap.mp h
  have shape := Signed.nominate_sound inScope hit
  have support : ((render t).map Prod.fst).Nodup := by
    change (Signed.equation (render t)).vars.Nodup
    rw [shape.1]
    exact (Recovery.bank_spec.mp shape.2.1.1).2.2.2.nodup
  have nodup := support.of_map
  have ok : Signed.fits (Recovery.prepare s).1 e (render t) = true :=
    List.find?_some (Option.filter_eq_some_iff.mp hit).1
  have mutex := (Signed.exclusive_iff thin (render t)).mp (Bool.and_eq_true_iff.mp ok).2
  have par := (Signed.equation_exact _ _).mp (shape.1.symm ▸ shape.2.2 a board)
  rcases t with ⟨x,y,z⟩
  have apart : x ≠ y := fun eq => (List.nodup_cons.mp nodup).1 (by simp [eq])
  have offY := mutex x (by simp [render]) y (by simp [render]) apart a body
  change ([Literal.eval a x,Literal.eval a y,Literal.eval a z] : List Bool).sum = true at par
  change (Literal.eval a x).toNat + (Literal.eval a y).toNat + (Literal.eval a z).toNat = 1
  cases hx : Literal.eval a x <;> cases hy : Literal.eval a y <;> cases hz : Literal.eval a z <;>
    simp_all [Bool.add_eq_xor]

def chooseRows (ds : List Trio) : List Grid :=
  let xs := ds.zipIdx
  xs.flatMap fun a => xs.flatMap fun b =>
    (xs.filter fun c => a.2 < b.2 && b.2 < c.2).map fun c => (a.1,b.1,c.1)

private theorem chosen_rows {ds : List Trio} {g : Grid} (used : g ∈ chooseRows ds) :
    g.1 ∈ ds ∧ g.2.1 ∈ ds ∧ g.2.2 ∈ ds := by
  obtain ⟨a,ha,inner⟩ := List.mem_flatMap.mp used
  obtain ⟨b,hb,tail⟩ := List.mem_flatMap.mp inner
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
  exact ⟨List.fst_mem_of_mem_zipIdx ha,List.fst_mem_of_mem_zipIdx hb,
    List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hc).1⟩

def alternatives (g : Grid) : List Grid :=
  (permutations g.2.1).flatMap fun b => (permutations g.2.2).map fun c => (g.1,b,c)

def scan (o : GuardImplicationTable.Oracle) (ds : List Trio) : Equations :=
  ((chooseRows ds).flatMap fun g => (alternatives g).flatMap (emit o)).dedup

def learned (s : State) : Equations := scan (GuardImplicationTable.build s.2) (rows s)

theorem learned_sound {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {a : Nat → Bool}
    (board : s.1.Holds a) (body : s.2.eval a = true) : (learned s).Holds a := by
  intro e used
  have used' := List.mem_dedup.mp used
  obtain ⟨g,chosen,seen⟩ := List.mem_flatMap.mp used'
  obtain ⟨m,variant,emitted⟩ := List.mem_flatMap.mp seen
  obtain ⟨b,hb,tail⟩ := List.mem_flatMap.mp variant
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
  let m : Grid := (g.1,b,c)
  have listed := chosen_rows chosen
  have onA := recovered_ones thin listed.1 board body
  have onB := (permutation_ones hb a).trans (recovered_ones thin listed.2.1 board body)
  have onC := (permutation_ones hc a).trans (recovered_ones thin listed.2.2 board body)
  by_cases safe : allowed (GuardImplicationTable.build s.2) (transpose m) = true
  · exact columns_exact thin body safe onA onB onC e (by simpa [emit,m,safe] using emitted)
  · simp [emit,m,safe] at emitted

def enrich (s : State) : State := (s.1 ++ learned s,s.2)

theorem enrich_exact {s : State} (thin : ∀ c ∈ s.2,c.length ≤ 2) {a : Nat → Bool} :
    (enrich s).1.Holds a ∧ (enrich s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  change (s.1 ++ learned s).Holds a ∧ s.2.eval a = true ↔ _
  rw [AffineRelativeBasis.holds_append]
  exact ⟨fun ⟨⟨g,_⟩,f⟩ => ⟨g,f⟩,fun ⟨g,f⟩ => ⟨⟨g,learned_sound thin g f⟩,f⟩⟩

#print axioms transpose_count
#print axioms columns_exact
#print axioms learned_sound
#print axioms enrich_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed
