import ResidualFourChoiceTransportQuotient
import ResidualGuardedPrivateEnvelope

/-! Exact extension through a whole bank of two-choice blocks. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

open Cslib.Logic.PL
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

abbrev Menus (n : Nat) := Vector (List Choice) n

def menu {n : Nat} (edges : Edges n) (i : Fin n) : List Choice :=
  choices.filter fun x => edges i i x x

def menus {n : Nat} (edges : Edges n) : Menus n := Vector.ofFn (menu edges)

@[local simp] private theorem get_vector {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

theorem menu_contains {n : Nat} (edges : Edges n) (i : Fin n) (x : Choice) :
    x ∈ (menus edges).get i ↔ edges i i x x = true := by
  simp only [menus,get_vector,menu,List.mem_filter,mem_choices,true_and]

def inner {n : Nat} (ds : Menus n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide ((ds.get i).length ≤ 2)

theorem inner_exact {n : Nat} (ds : Menus n) (i : Fin n) :
    i ∈ inner ds ↔ (ds.get i).length ≤ 2 := by simp [inner]

def choiceAt {n : Nat} (ds : Menus n) (i : Fin n) (b : Bool) : Choice :=
  let first := (ds.get i).headD (false,false)
  if b then (ds.get i)[1]?.getD first else first

theorem choiceAt_covers {n : Nat} {ds : Menus n} {i : Fin n} (near : i ∈ inner ds)
    {x : Choice} (used : x ∈ ds.get i) : ∃ b, choiceAt ds i b = x := by
  have small := (inner_exact ds i).mp near
  rcases h : ds.get i with _ | ⟨first, _ | ⟨second, _ | ⟨other,tail⟩⟩⟩
  · simp [h] at used
  · have eq : x = first := by simpa [h] using used
    exact ⟨false,by simp [choiceAt,h,eq]⟩
  · have eq : x = first ∨ x = second := by simpa [h] using used
    rcases eq with eq | eq
    · exact ⟨false,by simp [choiceAt,h,eq]⟩
    · exact ⟨true,by simp [choiceAt,h,eq]⟩
  · simp [h] at small

def bits : List Bool := [false,true]

theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> simp [bits]

private def deny (i j : Nat) (a b : Bool) : Clause Nat := [(i,!a),(j,!b)]

private theorem deny_eval (i j : Nat) (a b : Bool) (v : Nat → Bool) :
    (deny i j a b).eval v = true ↔ ¬ (v i = a ∧ v j = b) := by
  simp [deny,Clause.eval_cons,Bool.or_eq_true]
  cases a <;> cases b <;> cases v i <;> cases v j <;> decide

def frame {n : Nat} (edges : Edges n) (ds : Menus n) : CNF Nat :=
  let is := inner ds
  is.flatMap fun i => is.flatMap fun j => bits.flatMap fun a =>
    (bits.filter fun b => !(edges i j (choiceAt ds i a) (choiceAt ds j b))).map (deny i.val j.val a)

theorem frame_width {n : Nat} (edges : Edges n) (ds : Menus n) :
    ∀ r ∈ frame edges ds, r.length ≤ 2 := by
  intro r used
  obtain ⟨i,_,steps⟩ := List.mem_flatMap.mp used
  obtain ⟨j,_,steps⟩ := List.mem_flatMap.mp steps
  obtain ⟨a,_,steps⟩ := List.mem_flatMap.mp steps
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp steps
  simp [deny]

theorem frame_eval {n : Nat} (edges : Edges n) (ds : Menus n) (v : Nat → Bool) :
    (frame edges ds).eval v = true ↔
      ∀ i ∈ inner ds, ∀ j ∈ inner ds,
        edges i j (choiceAt ds i (v i.val)) (choiceAt ds j (v j.val)) = true := by
  constructor
  · intro model i hi j hj
    apply Bool.eq_true_of_not_eq_false
    intro off
    have row : deny i.val j.val (v i.val) (v j.val) ∈ frame edges ds :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr
        ⟨v i.val,mem_bits _,List.mem_map.mpr ⟨v j.val,
        List.mem_filter.mpr ⟨mem_bits _,by simp [off]⟩,rfl⟩⟩⟩⟩
    exact (deny_eval ..).mp ((CNF.eval_eq_true_iff ..).mp model _ row) ⟨rfl,rfl⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,hi,steps⟩ := List.mem_flatMap.mp used
    obtain ⟨j,hj,steps⟩ := List.mem_flatMap.mp steps
    obtain ⟨a,_,steps⟩ := List.mem_flatMap.mp steps
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp steps
    have off : edges i j (choiceAt ds i a) (choiceAt ds j b) = false := by
      simpa using (List.mem_filter.mp hb).2
    apply (deny_eval ..).mpr
    rintro ⟨ra,rb⟩
    exact Bool.false_ne_true (off.symm.trans (by simpa only [ra,rb] using model i hi j hj))

def permits {n : Nat} (edges : Edges n) (ds : Menus n) (i : Fin n) (x : Choice)
    (j : Fin n) (b : Bool) : Bool :=
  edges i j x (choiceAt ds j b) && edges j i (choiceAt ds j b) x

def packet {n : Nat} (edges : Edges n) (ds : Menus n) (i : Fin n) (x : Choice) : Clause Nat :=
  (inner ds).flatMap fun j => (bits.filter fun b => !(permits edges ds i x j b)).map (fun b => (j.val,!b))

def fits (v : Nat → Bool) (ps : Clause Nat) : Prop := ∀ l ∈ ps, v l.1 = l.2

theorem packet_fits {n : Nat} (edges : Edges n) (ds : Menus n) (i : Fin n) (x : Choice) (v : Nat → Bool) :
    fits v (packet edges ds i x) ↔ ∀ j ∈ inner ds, permits edges ds i x j (v j.val) = true := by
  constructor
  · intro all j seen
    apply Bool.eq_true_of_not_eq_false
    intro off
    have used : (j.val,!(v j.val)) ∈ packet edges ds i x :=
      List.mem_flatMap.mpr ⟨j,seen,List.mem_map.mpr
        ⟨v j.val,List.mem_filter.mpr ⟨mem_bits _,by simp [off]⟩,rfl⟩⟩
    have impossible := all _ used
    cases h : v j.val <;> simp [h] at impossible
  · intro allowed l used
    obtain ⟨j,hj,steps⟩ := List.mem_flatMap.mp used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp steps
    have off : permits edges ds i x j b = false := by simpa using (List.mem_filter.mp hb).2
    have different : v j.val ≠ b := fun eq =>
      Bool.false_ne_true (off.symm.trans (by simpa only [eq] using allowed j hj))
    cases equal : v j.val <;> cases b <;> simp_all

theorem fits_frame {n : Nat} (edges : Edges n) (ds : Menus n) (ps : Clause Nat) :
    ProjectedPins.Shared.check (build (frame edges ds)) ps = true ↔
      ∃ v, (frame edges ds).eval v = true ∧ fits v ps :=
  GuardedPrivateEnvelope.pins_exact (frame_width edges ds) ps

def cross (o : Oracle) (ps qs : Clause Nat) : Bool :=
  ps.all (fun l => qs.all (ProjectedPins.Shared.compatible o l)) &&
    qs.all (fun l => ps.all (ProjectedPins.Shared.compatible o l))

theorem check_components (o : Oracle) (ps qs : Clause Nat) :
    ProjectedPins.Shared.check o (ps ++ qs) = true ↔
      ProjectedPins.Shared.check o ps = true ∧ ProjectedPins.Shared.check o qs = true ∧ cross o ps qs = true := by
  simp only [ProjectedPins.Shared.check,cross,Bool.and_eq_true,List.all_eq_true,List.mem_append]
  constructor
  · rintro ⟨stable,edges⟩
    have pp (l) (hl : l ∈ ps) (r) (hr : r ∈ ps) := edges l (Or.inl hl) r (Or.inl hr)
    have pq (l) (hl : l ∈ ps) (r) (hr : r ∈ qs) := edges l (Or.inl hl) r (Or.inr hr)
    have qp (l) (hl : l ∈ qs) (r) (hr : r ∈ ps) := edges l (Or.inr hl) r (Or.inl hr)
    have qq (l) (hl : l ∈ qs) (r) (hr : r ∈ qs) := edges l (Or.inr hl) r (Or.inr hr)
    exact ⟨⟨stable,pp⟩,⟨stable,qq⟩,pq,qp⟩
  · rintro ⟨⟨stable,pp⟩,⟨_,qq⟩,pq,qp⟩
    refine ⟨stable,fun l hl r hr => ?_⟩
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · exact pp l hl r hr
    · exact pq l hl r hr
    · exact qp l hl r hr
    · exact qq l hl r hr

theorem check_packets (o : Oracle) (packets : List (Clause Nat)) :
    ProjectedPins.Shared.check o packets.flatten = true ↔
      ProjectedPins.Shared.check o [] = true ∧
        ∀ p ∈ packets, ∀ q ∈ packets, ProjectedPins.Shared.check o (p ++ q) = true := by
  simp only [ProjectedPins.Shared.check,Bool.and_eq_true,List.all_eq_true,List.mem_append,List.mem_flatten]
  constructor
  · rintro ⟨stable,edges⟩
    refine ⟨⟨stable,by simp⟩,fun p hp q hq => ⟨stable,fun l hl r hr => edges l ?_ r ?_⟩⟩
    · exact hl.elim (fun h => ⟨p,hp,h⟩) (fun h => ⟨q,hq,h⟩)
    · exact hr.elim (fun h => ⟨p,hp,h⟩) (fun h => ⟨q,hq,h⟩)
  · rintro ⟨⟨stable,_⟩,links⟩
    refine ⟨stable,?_⟩
    rintro l ⟨p,hp,hl⟩ r ⟨q,hq,hr⟩
    exact (links p hp q hq).2 l (Or.inl hl) r (Or.inr hr)

private theorem flattenBound {A B : Type} (xs : List A) (f : A → List B) (cap : Nat)
    (fits : ∀ x ∈ xs, (f x).length ≤ cap) : (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (fits x (by simp)) (ih (fun y h => fits y (by simp [h])))).trans_eq (Nat.add_comm ..)

theorem frame_count {n : Nat} (edges : Edges n) (ds : Menus n) :
    (frame edges ds).length ≤ (inner ds).length * ((inner ds).length * 4) := by
  unfold frame
  apply flattenBound _ _ (_ * 4)
  intro i _
  apply flattenBound _ _ 4
  intro j _
  have count : bits.length = 2 := rfl
  simpa only [count] using flattenBound bits _ 2 (fun a _ => by
    simpa only [List.length_map,count] using
      (List.length_filter_le (p := fun b => !(edges i j (choiceAt ds i a) (choiceAt ds j b))) (l := bits)))

theorem packet_count {n : Nat} (edges : Edges n) (ds : Menus n) (i : Fin n) (x : Choice) :
    (packet edges ds i x).length ≤ (inner ds).length * 2 := by
  unfold packet
  apply flattenBound _ _ 2
  intro j _
  simpa only [List.length_map,show bits.length = 2 from rfl] using
    (List.length_filter_le (p := fun b => !(permits edges ds i x j b)) (l := bits))

theorem cross_pair_count {n : Nat} (edges : Edges n) (ds : Menus n) (i j : Fin n) (a b : Choice) :
    let p := packet edges ds i a
    let q := packet edges ds j b
    (p.flatMap (fun x => q.map fun y => (x,y))).length +
      (q.flatMap (fun y => p.map fun x => (y,x))).length ≤ 8 * (inner ds).length ^ 2 := by
  dsimp only
  have size (ps qs : Clause Nat) :
      (ps.flatMap (fun x => qs.map fun y => (x,y))).length = ps.length * qs.length := by
    simp [List.length_flatMap,List.map_const',List.sum_replicate]
  rw [size,size]
  let m := (inner ds).length
  have hi : (packet edges ds i a).length ≤ m * 2 := packet_count edges ds i a
  have hj : (packet edges ds j b).length ≤ m * 2 := packet_count edges ds j b
  calc
    _ ≤ (m*2)*(m*2) + (m*2)*(m*2) :=
      Nat.add_le_add (Nat.mul_le_mul hi hj) (Nat.mul_le_mul hj hi)
    _ = 8 * m^2 := by ring

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

