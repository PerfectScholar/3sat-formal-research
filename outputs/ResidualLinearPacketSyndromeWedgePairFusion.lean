import ResidualLinearPacketSyndromeWedgeClosure

/-! Wedges on the same three representatives exclude complementary pairs
of colourings. Two distinct exclusions leave a single parity equation. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion

open Cslib.Logic.PL Cslib.Complexity
open Contraction (Entry)
open PairBatch.SignSplit.Graph (MenuModel menuModel_exact)

set_option maxHeartbeats 1950000
set_option maxRecDepth 11000

abbrev Code := Bool × Bool
abbrev Tag := Wedge × Code
abbrev Pin := Edge × Bool

def swap12 (r : Row) : Row := (r.2.1,r.1,r.2.2)
def swap23 (r : Row) : Row := (r.1,r.2.2,r.2.1)

def order12 (r : Row) : Row := if r.1.1 ≤ r.2.1.1 then r else swap12 r
def order23 (r : Row) : Row := if r.2.1.1 ≤ r.2.2.1 then r else swap23 r
def ordered (r : Row) : Row := order12 (order23 (order12 r))

private theorem nae_swap (a b c : Bool) :
    ((a ^^ b) = true ∨ (a ^^ c) = true) ↔ ((b ^^ a) = true ∨ (b ^^ c) = true) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem order12_exact (r : Row) (p : Potential) : RowHolds (order12 r) p ↔ RowHolds r p := by
  unfold order12
  split
  · rfl
  · exact (nae_swap _ _ _).symm

private theorem order23_exact (r : Row) (p : Potential) : RowHolds (order23 r) p ↔ RowHolds r p := by
  unfold order23
  split
  · rfl
  · exact or_comm

theorem ordered_exact (r : Row) (p : Potential) : RowHolds (ordered r) p ↔ RowHolds r p :=
  (order12_exact _ _).trans ((order23_exact _ _).trans (order12_exact _ _))

def frame (r : Row) : Wedge := (r.1.1,r.2.1.1,r.2.2.1)
def vertices (r : Row) : List Nat := wedgeNames (frame r)

private theorem perm12 (r : Row) : (vertices (order12 r)).Perm (vertices r) := by
  unfold order12
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

private theorem perm23 (r : Row) : (vertices (order23 r)).Perm (vertices r) := by
  unfold order23
  split
  · exact List.Perm.refl _
  · exact (List.Perm.swap _ _ _).cons _

theorem order_perm (r : Row) : (vertices (ordered r)).Perm (vertices r) :=
  (perm12 _).trans ((perm23 _).trans (perm12 _))

theorem ordered_sorted (r : Row) :
    (ordered r).1.1 ≤ (ordered r).2.1.1 ∧ (ordered r).2.1.1 ≤ (ordered r).2.2.1 := by
  let s := order12 r
  have left : s.1.1 ≤ s.2.1.1 := by
    dsimp only [s,order12]
    split
    · assumption
    · change r.2.1.1 ≤ r.1.1
      omega
  let out := order12 (order23 s)
  change out.1.1 ≤ out.2.1.1 ∧ out.2.1.1 ≤ out.2.2.1
  dsimp only [out]
  by_cases right : s.2.1.1 ≤ s.2.2.1
  · rw [show order23 s = s from ite_eq_left right,show order12 s = s from ite_eq_left left]
    exact ⟨left,right⟩
  · rw [show order23 s = swap23 s from ite_eq_right right]
    by_cases h : s.1.1 ≤ s.2.2.1
    · rw [show order12 (swap23 s) = swap23 s from ite_eq_left h]
      exact ⟨h,by change s.2.2.1 ≤ s.2.1.1; omega⟩
    · rw [show order12 (swap23 s) = swap12 (swap23 s) from ite_eq_right h]
      exact ⟨by change s.2.2.1 ≤ s.1.1; omega,left⟩

def normalize (r : Row) : Tag :=
  let s := ordered r
  (frame s,(s.1.2 ^^ s.2.1.2,s.1.2 ^^ s.2.2.2))

private theorem vertices_sorted (r : Row) : (vertices (ordered r)).Pairwise (· ≤ ·) := by
  obtain ⟨left,right⟩ := ordered_sorted r
  simp [vertices,wedgeNames,frame,left,right,left.trans right]

theorem normalized_frame_exact (r s : Row) :
    (normalize r).1 = (normalize s).1 ↔ (vertices r).Perm (vertices s) := by
  constructor
  · intro same
    have eq : vertices (ordered r) = vertices (ordered s) := congrArg wedgeNames same
    exact (order_perm r).symm.trans ((List.Perm.of_eq eq).trans (order_perm s))
  · intro perm
    have normalizePerm := (order_perm r).trans (perm.trans (order_perm s).symm)
    have eq := normalizePerm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (vertices_sorted r) (vertices_sorted s)
    have reads : wedgeNames (normalize r).1 = wedgeNames (normalize s).1 := eq
    have fstEq := congrArg (fun ns : List Nat => ns[0]?) reads
    have sndEq := congrArg (fun ns : List Nat => ns[1]?) reads
    have thirdEq := congrArg (fun ns : List Nat => ns[2]?) reads
    exact Prod.ext (Option.some.inj fstEq) (Prod.ext (Option.some.inj sndEq) (Option.some.inj thirdEq))

def Accepts (t : Tag) (p : Potential) : Prop :=
  edgeBit p (t.1.1,t.1.2.1) ≠ t.2.1 ∨ edgeBit p (t.1.1,t.1.2.2) ≠ t.2.2

private theorem xor_ne (a b u v : Bool) :
    ((a ^^ u) ^^ (b ^^ v)) = true ↔ (a ^^ b) ≠ (u ^^ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

theorem normalize_exact (r : Row) (p : Potential) : Accepts (normalize r) p ↔ RowHolds r p := by
  rw [← ordered_exact]
  simp only [Accepts,normalize,frame,edgeBit,RowHolds,colour,xor_ne]

def newPin (w : Wedge) (u v : Code) : Pin :=
  if u.1 == v.1 then ((w.1,w.2.1),!u.1)
  else if u.2 == v.2 then ((w.1,w.2.2),!u.2)
  else ((w.2.1,w.2.2),!(u.1 ^^ u.2))

def fuse (a b : Tag) : Option Pin :=
  if a.1 == b.1 && !(a.2 == b.2) then some (newPin a.1 a.2 b.2) else none

private theorem part_eq {a b : Tag} {pin : Pin} (hit : fuse a b = some pin) :
    a.1 = b.1 ∧ a.2 ≠ b.2 ∧ pin = newPin a.1 a.2 b.2 := by
  unfold fuse at hit
  split at hit
  · rename_i h
    have checked : (a.1 == b.1) = true ∧ (!(a.2 == b.2)) = true := by
      simpa only [Bool.and_eq_true] using h
    refine ⟨beq_iff_eq.mp checked.1,?_,(Option.some.inj hit).symm⟩
    intro same
    simp [same] at checked
  · contradiction

private theorem code_equiv (a b x y u v : Bool) (apart : (x,y) ≠ (u,v)) :
    ((a ≠ x ∨ b ≠ y) ∧ (a ≠ u ∨ b ≠ v)) ↔
      (if x == u then a = !x else if y == v then b = !y else (a ^^ b) = !(x ^^ y)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases u <;> cases v <;> simp_all

private theorem edge_cycle (p : Potential) (x y z : Nat) :
    edgeBit p (y,z) = (edgeBit p (x,y) ^^ edgeBit p (x,z)) := by
  unfold edgeBit
  cases p x <;> cases p y <;> cases p z <;> rfl

theorem fuse_exact {a b : Tag} {pin : Pin} (hit : fuse a b = some pin) (p : Potential) :
    (Accepts a p ∧ Accepts b p) ↔ edgeBit p pin.1 = pin.2 := by
  obtain ⟨same,apart,rfl⟩ := part_eq hit
  let x := edgeBit p (a.1.1,a.1.2.1)
  let y := edgeBit p (a.1.1,a.1.2.2)
  have h := code_equiv x y a.2.1 a.2.2 b.2.1 b.2.2 apart
  have later : (Accepts a p ∧ Accepts b p) ↔
      (if a.2.1 == b.2.1 then x = !a.2.1
        else if a.2.2 == b.2.2 then y = !a.2.2 else (x ^^ y) = !(a.2.1 ^^ a.2.2)) := by
    simpa only [Accepts,← same,x,y] using h
  rw [later]
  simp only [newPin]
  split <;> rename_i eu
  · rfl
  · split
    · rfl
    · rw [edge_cycle p a.1.1]

theorem fuse_names {a b : Tag} {pin : Pin} (hit : fuse a b = some pin) :
    pin.1.1 ∈ wedgeNames a.1 ∧ pin.1.2 ∈ wedgeNames a.1 ∧
    pin.1.1 ∈ wedgeNames b.1 ∧ pin.1.2 ∈ wedgeNames b.1 := by
  obtain ⟨same,_,rfl⟩ := part_eq hit
  rw [← same]
  unfold newPin
  split
  · simp [wedgeNames]
  · split <;> simp [wedgeNames]

def oneScan (a : Tag) (ts : List Tag) : Board :=
  ts.flatMap (fun b => (fuse a b).toList)

def pairs (ts : List Tag) : Board := ts.flatMap (fun a => oneScan a ts)

def learn (q : Query) : Board := (pairs ((signatures q).map normalize).dedup).dedup

def add (q : Query) : Query := (q.1 ++ learn q,q.2)

theorem pairs_spec {ts : List Tag} {pin : Pin} :
    pin ∈ pairs ts ↔ ∃ a ∈ ts, ∃ b ∈ ts, fuse a b = some pin := by
  simp only [pairs,oneScan,List.mem_flatMap,Option.mem_toList]

theorem add_exact (q : Query) : Models (add q) ↔ Models q := by
  constructor
  · rintro ⟨p,pins,rows⟩
    exact ⟨p,fun e he => pins e (List.mem_append_left _ he),rows⟩
  · rintro ⟨p,pins,rows⟩
    refine ⟨p,?_,rows⟩
    intro e he
    rcases List.mem_append.mp he with old | new
    · exact pins e old
    obtain ⟨a,ha,b,hb,hit⟩ := pairs_spec.mp (List.mem_dedup.mp new)
    apply (fuse_exact hit p).mp
    have tag (t : Tag) (used : t ∈ (signatures q).map normalize) : Accepts t p := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
      exact (normalize_exact _ _).mpr ((Feedback.signature_on_pins pins hw).mpr (rows w hw))
    exact ⟨tag a (List.mem_dedup.mp ha),tag b (List.mem_dedup.mp hb)⟩

def prepare (q : Query) : Query := Feedback.close (add (Feedback.close q))

theorem prepare_exact (q : Query) : Models (prepare q) ↔ Models q :=
  (Feedback.close_exact _).trans ((add_exact _).trans (Feedback.close_exact _))

def solve (q : Query) : Option Bool := WedgeContraction.attempt (prepare q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Models q :=
  (attempt_exact hit).trans (prepare_exact q)

def solveCNF (q : CNF Nat × Board) : Option Bool := solve (Feedback.fromCNF q)

attribute [local irreducible] solve menusFor in
theorem solveCNF_exact {f : CNF Nat} {pins : Board} {b : Bool} (hit : solveCNF (f,pins) = some b) :
    b = true ↔ ∃ p : Potential, (∀ e ∈ pins,edgeBit p e.1 = e.2) ∧ MenuModel (menusFor f) p := by
  unfold solveCNF at hit
  have meaning := solve_exact (q := Feedback.fromCNF (f,pins)) hit
  dsimp only [Feedback.fromCNF,Models] at meaning
  exact meaning.trans (exists_congr (fun p => and_congr Iff.rfl (cnf_models f p)))

theorem solveCNF_unconditioned {f : CNF Nat} {b : Bool} (hit : solveCNF (f,[]) = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  rw [solveCNF_exact hit]
  simp only [List.not_mem_nil,false_implies,implies_true,true_and,menuModel_exact]
  rw [exists_comm]
  exact ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion
