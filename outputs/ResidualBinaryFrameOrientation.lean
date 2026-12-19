import ResidualBinaryFrameSharedProjectionNative
import ResidualTransversalOrientationNative

/-! Decode disjoint odd triples with negative binary constraints as an independent transversal. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open ConflictTransversal (Instance HasTransversal)

def readEdge (r : Clause Nat) : Nat × Nat := ((r.headD (0,false)).1,(r.tail.headD (0,false)).1)

def graph (s : State) : Instance Nat := (s.1.map AffineEquation.vars,s.2.map readEdge)

def oddTriple (e : Eqn) : Bool := decide (e.vars.length = 3) && e.rhs

def negativePair (r : Clause Nat) : Bool := decide (r.length = 2) && r.all (fun l => !l.2)

def partition (g : Instance Nat) : Bool := decide (g.1.flatten.dedup.length = g.1.flatten.length)

def ready (s : State) : Bool := (s.1.all oddTriple && partition (graph s)) && s.2.all negativePair

structure Ready (s : State) : Prop where
  triples : ∀ e ∈ s.1, e.vars.length = 3 ∧ e.rhs = true
  disjoint : (graph s).1.flatten.Nodup
  rows : ∀ r ∈ s.2, ∃ u v : Nat, r = [(u,false),(v,false)]

theorem negativePair_iff (r : Clause Nat) : negativePair r = true ↔ ∃ u v : Nat, r = [(u,false),(v,false)] := by
  simp only [negativePair,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨two,all⟩
    obtain ⟨⟨u,a⟩,⟨v,b⟩,rfl⟩ := List.length_eq_two.mp two
    cases a <;> cases b <;> simp_all
  · rintro ⟨u,v,rfl⟩
    exact ⟨rfl,rfl⟩

theorem ready_iff (s : State) : ready s = true ↔ Ready s := by
  unfold ready
  simp only [Bool.and_eq_true,List.all_eq_true,oddTriple,decide_eq_true_eq,partition,negativePair_iff]
  rw [← List.nodup_iff_length_dedup_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.triples,h.disjoint⟩,h.rows⟩⟩

private theorem three_names {xs : List Nat} (three : xs.length = 3) : ∃ x y z, xs = [x,y,z] := by
  rw [List.eq_getElem_of_length_eq_three xs three]
  exact ⟨_,_,_,rfl⟩

private theorem deny_eval (a : Assignment) (u v : Nat) : Clause.eval a [(u,false),(v,false)] = true ↔
    (a u = true → a v = false) := by
  cases hu : a u <;> cases hv : a v <;> simp [Clause.eval_cons,Literal.eval,hu,hv]

theorem ordinary_exact {s : State} (sound : Ready s) (a : Assignment) :
    s.2.eval a = true ↔ ConflictTransversal.Independent a (graph s).2 := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all edge used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    obtain ⟨u,v,rfl⟩ := sound.rows c hc
    exact (deny_eval a u v).mp (all _ hc)
  · intro all c hc
    obtain ⟨u,v,rfl⟩ := sound.rows c hc
    exact (deny_eval a u v).mpr (all _ (List.mem_map_of_mem hc))

private theorem board_meets {s : State} (sound : Ready s) {a : Assignment} (board : s.1.Holds a) :
    ConflictTransversal.Meets a (graph s).1 := by
  intro B hB
  obtain ⟨⟨names,rhs⟩,he,rfl⟩ := List.mem_map.mp hB
  obtain ⟨three,sign⟩ := sound.triples _ he
  change rhs = true at sign
  subst rhs
  obtain ⟨x,y,z,shape⟩ := three_names three
  change names = [x,y,z] at shape
  have parity := board _ he
  change ((names.map a).sum = true) at parity
  change ∃ v ∈ names, a v = true
  rw [shape] at parity ⊢
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp_all [Bool.add_eq_xor]

private theorem block_unique {bs : List (List Nat)} (nd : bs.flatten.Nodup)
    {B D : List Nat} (hb : B ∈ bs) (hd : D ∈ bs) {v : Nat} (hv : v ∈ B) (hw : v ∈ D) : B = D := by
  induction bs with
  | nil => simp at hb
  | cons head tail ih =>
    obtain ⟨_,small,apart⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hb with rfl | oldB <;> rcases List.mem_cons.mp hd with rfl | oldD
    · rfl
    · exact (apart v hv v (List.mem_flatten.mpr ⟨D,oldD,hw⟩) rfl).elim
    · exact (apart v hw v (List.mem_flatten.mpr ⟨B,oldB,hv⟩) rfl).elim
    · exact ih small oldB oldD

private def firstChoices (bs : List (List Nat)) (pick : Assignment) (v : Nat) : Bool :=
  bs.any fun B => B.find? pick == some v

private theorem firstChoices_subset (bs : List (List Nat)) (pick : Assignment) {v : Nat}
    (chosen : firstChoices bs pick v = true) : pick v = true := by
  obtain ⟨B,_,found⟩ := List.any_eq_true.mp chosen
  exact List.find?_some (beq_iff_eq.mp found)

private theorem firstChoices_at {bs : List (List Nat)} (nd : bs.flatten.Nodup) {B : List Nat} (hb : B ∈ bs)
    {v : Nat} (hv : v ∈ B) (pick : Assignment) : firstChoices bs pick v = true ↔ B.find? pick = some v := by
  constructor
  · intro chosen
    obtain ⟨D,hd,hit⟩ := List.any_eq_true.mp chosen
    have found := beq_iff_eq.mp hit
    have same := block_unique nd hb hd hv (List.mem_of_find?_eq_some found)
    exact same.symm ▸ found
  · exact fun hit => List.any_eq_true.mpr ⟨B,hb,beq_iff_eq.mpr hit⟩

private theorem chosen_board {s : State} (sound : Ready s) {pick : Assignment}
    (meets : ConflictTransversal.Meets pick (graph s).1) : s.1.Holds (firstChoices (graph s).1 pick) := by
  intro e he
  let B := e.vars
  have hB : B ∈ (graph s).1 := List.mem_map_of_mem he
  have own := (sound.triples e he).2
  obtain ⟨x,y,z,shape⟩ := three_names (sound.triples e he).1
  have shape' : B = [x,y,z] := shape
  have nd := (List.nodup_flatten.mp sound.disjoint).1 B hB
  rw [shape'] at nd
  obtain ⟨v,hv,found⟩ : ∃ v ∈ B, B.find? pick = some v := by
    cases hit : B.find? pick with
    | none =>
      obtain ⟨v,hv,picked⟩ := meets B hB
      exact ((List.find?_eq_none.mp hit) v hv picked).elim
    | some v => exact ⟨v,List.mem_of_find?_eq_some hit,rfl⟩
  let a := firstChoices (graph s).1 pick
  have atName (w : Nat) (hw : w ∈ [x,y,z]) : a w = true ↔ w = v := by
    rw [firstChoices_at sound.disjoint hB (shape'.symm ▸ hw),found,Option.some.injEq]
    exact eq_comm
  have read (w : Nat) (hw : w ∈ [x,y,z]) : a w = decide (w = v) :=
    Bool.eq_iff_iff.mpr ((atName w hw).trans ⟨decide_eq_true,of_decide_eq_true⟩)
  have xRead := read x (by simp)
  have yRead := read y (by simp)
  have zRead := read z (by simp)
  change (B.map a).sum = e.rhs
  rw [shape',own]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,xRead,yRead,zRead,add_zero]
  simp only [shape',List.mem_cons,List.not_mem_nil,or_false] at hv
  obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
  have xy : x ≠ y := fun h => head (by simp [h])
  have xz : x ≠ z := fun h => head (by simp [h])
  have yz : y ≠ z := fun h => (List.nodup_cons.mp tail).1 (by simp [h])
  rcases hv with rfl | rfl | rfl
  · simp [xy.symm,xz.symm,Bool.add_eq_xor]
  · simp [xy,yz.symm,Bool.add_eq_xor]
  · simp [xz,yz,Bool.add_eq_xor]

theorem graph_exact {s : State} (sound : Ready s) : HasTransversal (graph s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨pick,meets,independent⟩
    let a := firstChoices (graph s).1 pick
    refine ⟨a,chosen_board sound meets,(ordinary_exact sound a).mpr ?_⟩
    intro edge he left
    apply Bool.eq_false_iff.mpr
    intro right
    have miss := independent edge he (firstChoices_subset _ _ left)
    exact Bool.false_ne_true (miss.symm.trans (firstChoices_subset _ _ right))
  · rintro ⟨a,board,ordinary⟩
    exact ⟨a,board_meets sound board,(ordinary_exact sound a).mp ordinary⟩

def solve (s : State) : Option Bool := if ready s then ConflictTransversal.Orientation.tryGraph (graph s) else none

theorem solve_exact {s : State} {b : Bool} (found : solve s = some b) : b = true ↔ Satisfiable s := by
  by_cases h : ready s = true
  · have answer : ConflictTransversal.Orientation.tryGraph (graph s) = some b := by simpa [solve,h] using found
    exact (ConflictTransversal.Orientation.tryGraph_exact answer).trans (graph_exact ((ready_iff s).mp h))
  · simp [solve,h] at found

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation
