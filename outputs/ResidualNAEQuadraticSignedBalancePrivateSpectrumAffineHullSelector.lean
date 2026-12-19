import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredRestrictionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow TallyRows TallyState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open Period (Mask)
set_option maxHeartbeats 2200000

def source (v : Nat) : Nat := Nat.pair 0 v

def selector (i j : Nat) : Nat := Nat.pair 1 (Nat.pair i j)

def anchor : Nat := Nat.pair 2 0

def readOld (a : Nat→Bool) (v : Nat) : Bool := Centered.decode anchor a (source v)

def paint (a : Nat→Bool) (choice : Nat→Nat) (x : Nat) : Bool :=
  let p := Nat.unpair x
  if p.1=0 then a p.2
  else if p.1=1 then (Nat.unpair p.2).2==choice (Nat.unpair p.2).1
  else true

theorem paint_source (a : Nat→Bool) (choice : Nat→Nat) (v : Nat) : paint a choice (source v)=a v := by
  simp [paint,source,Nat.unpair_pair]

theorem paint_selector (a : Nat→Bool) (choice : Nat→Nat) (i j : Nat) : paint a choice (selector i j)=(j==choice i) := by
  simp [paint,selector,Nat.unpair_pair]

theorem paint_anchor (a : Nat→Bool) (choice : Nat→Nat) : paint a choice anchor=true := by
  simp [paint,anchor,Nat.unpair_pair]

theorem paint_decode (a : Nat→Bool) (choice : Nat→Nat) (x : Nat) :
    Centered.decode anchor (paint a choice) x=paint a choice x := by
  simp [Centered.decode,paint_anchor]

def parityRow (e : Eqn) : TallyRow :=
  let v := AffineObservation.unitVector e.vars
  (v,(TallyProject.box e.vars.length).filter (TallyAffine.residue v e.rhs))

theorem parity_row_exact (e : Eqn) (a : Nat→Bool) : Direction.Holds a (parityRow e)↔e.Holds a := by
  let v := AffineObservation.unitVector e.vars
  have bound : |Gram.read a v|≤(e.vars.length:Int) := by
    simpa only [v,AffineObservation.unit_mass] using TallyProject.read_bound v a
  have inside := (TallyProject.box_exact e.vars.length _).mpr bound
  change Gram.read a v∈(TallyProject.box e.vars.length).filter (TallyAffine.residue v e.rhs)↔_
  rw [List.mem_filter,TallyAffine.residue_exact,AffineObservation.unit_equation]
  exact ⟨And.right,fun h=>⟨inside,h⟩⟩

def baseRows (s : TallyState) : TallyRows := s.2++s.1.map parityRow

theorem base_exact (s : TallyState) (a : Nat→Bool) :
    (∀ r∈baseRows s,Direction.Holds a r)↔Direction.Models s a := by
  constructor
  · intro fit
    refine ⟨?_,fun r rm=>fit r (List.mem_append_left _ rm)⟩
    intro e em
    exact (parity_row_exact e a).mp (fit _ (List.mem_append_right _ (List.mem_map_of_mem em)))
  · intro fit r rm
    rcases List.mem_append.mp rm with original|extra
    · exact fit.2 r original
    · obtain ⟨e,em,rfl⟩ := List.mem_map.mp extra
      exact (parity_row_exact e a).mpr (fit.1 e em)

def entries (i start : Nat) (ds : List Int) : Vector :=
  (ds.zipIdx start).map fun p=>(selector i p.2,p.1)

def countWeights (i start : Nat) (ds : List Int) : Vector :=
  (entries i start ds).map fun p=>(p.1,1)

def picked (i : Nat) (b : Nat→Bool) : Nat→List Int→List Int
  | _,[]=>[]
  | start,z::zs=>if b (selector i start) then z::picked i b (start+1) zs else picked i b (start+1) zs

theorem picked_sublist (i start : Nat) (ds : List Int) (b : Nat→Bool) : (picked i b start ds).Sublist ds := by
  induction ds generalizing start with
  | nil => exact List.Sublist.refl _
  | cons z zs ih =>
    cases h : b (selector i start) with
    | false => simpa [picked,h] using (ih (start+1)).cons z
    | true => simpa [picked,h] using (ih (start+1)).cons_cons z

theorem picked_count_read (i start : Nat) (ds : List Int) (b : Nat→Bool) :
    Gram.read b (countWeights i start ds)=2*((picked i b start ds).length:Int)-(ds.length:Int) := by
  induction ds generalizing start with
  | nil => rfl
  | cons z zs ih =>
    have shape : countWeights i start (z::zs)=(selector i start,1)::countWeights i (start+1) zs := by
      simp [countWeights,entries]
    rw [shape]
    change Gram.entryValue b (selector i start,1)+Gram.read b (countWeights i (start+1) zs)=_
    rw [ih]
    cases h : b (selector i start) <;> simp [picked,Gram.entryValue,Gram.spinVal,h] <;> omega

theorem picked_value_read (i start : Nat) (ds : List Int) (b : Nat→Bool) :
    Gram.read b (entries i start ds)=2*(picked i b start ds).sum-ds.sum := by
  induction ds generalizing start with
  | nil => rfl
  | cons z zs ih =>
    have shape : entries i start (z::zs)=(selector i start,z)::entries i (start+1) zs := by
      simp [entries]
    rw [shape]
    change Gram.entryValue b (selector i start,z)+Gram.read b (entries i (start+1) zs)=_
    rw [ih]
    cases h : b (selector i start) <;> simp [picked,Gram.entryValue,Gram.spinVal,h] <;> omega

theorem picked_empty_below (i start chosen : Nat) (ds : List Int) (b : Nat→Bool)
    (bits : ∀ k,b (selector i k)=(k==chosen)) (below : chosen<start) :
    picked i b start ds=[] := by
  induction ds generalizing start with
  | nil => rfl
  | cons z zs ih =>
    have off : b (selector i start)=false := by
      rw [bits]
      exact beq_eq_false_iff_ne.mpr (by omega)
    simp only [picked,off,Bool.false_eq_true,ite_false]
    exact ih _ (by omega)

theorem picked_one (i start : Nat) (ds : List Int) (b : Nat→Bool)
    (j : Nat) (hj : j<ds.length) (bits : ∀ k,b (selector i k)=(k==(start+j))) :
    picked i b start ds=[ds[j]] := by
  induction ds generalizing start j with
  | nil => simp at hj
  | cons z zs ih =>
    cases j with
    | zero =>
      have on : b (selector i start)=true := by simp [bits]
      simp only [picked,on,ite_true,List.getElem_cons_zero]
      rw [picked_empty_below i (start+1) start zs b (by simpa using bits) (by omega)]
    | succ j =>
      have off : b (selector i start)=false := by
        rw [bits]
        exact beq_eq_false_iff_ne.mpr (by omega)
      simp only [picked,off,Bool.false_eq_true,ite_false,List.getElem_cons_succ]
      apply ih _ j (by simpa using hj)
      intro k
      rw [bits,show start+(j+1)=start+1+j by omega]

def sourceWeights (r : TallyRow) : Vector := r.1.map fun w=>(source w.1,2*w.2)

def negativeWeights (v : Vector) : Vector := v.map fun w=>(w.1,-w.2)

theorem source_read (r : TallyRow) (a : Nat→Bool) :
    Gram.read (Centered.decode anchor a) (sourceWeights r)=2*Gram.read (readOld a) r.1 := by
  unfold sourceWeights
  have general (v : Vector) : Gram.read (Centered.decode anchor a) (v.map fun w=>(source w.1,2*w.2))=
      2*Gram.read (readOld a) v := by
    induction v with
    | nil => rfl
    | cons x xs ih =>
      change Gram.entryValue (Centered.decode anchor a) (source x.1,2*x.2)+
        Gram.read (Centered.decode anchor a) (xs.map fun w=>(source w.1,2*w.2))=
        2*(Gram.entryValue (readOld a) x+Gram.read (readOld a) xs)
      rw [ih]
      unfold Gram.entryValue readOld
      ring
  exact general r.1

theorem negative_read (v : Vector) (a : Nat→Bool) :
    Gram.read a (negativeWeights v)= -Gram.read a v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    change Gram.entryValue a (w.1,-w.2)+Gram.read a (negativeWeights ws)=
      -(Gram.entryValue a w+Gram.read a ws)
    rw [ih]
    unfold Gram.entryValue
    ring

theorem read_append (a : Nat→Bool) (v w : Vector) :
    Gram.read a (v++w)=Gram.read a v+Gram.read a w := by
  simp [Gram.read,List.map_append,List.sum_append]

def fixedVector (v : Vector) (target : Int) : Vector := v++[(anchor,-target)]

theorem fixed_read (v : Vector) (t : Int) (a : Nat→Bool) :
    Gram.read a (fixedVector v t)=0↔Gram.read (Centered.decode anchor a) v=t := by
  have eq := Centered.decoded_read anchor a v
  have single : Gram.read a [(anchor,-t)]=Gram.entryValue a (anchor,-t) := by simp [Gram.read]
  rw [fixedVector,read_append,single,eq]
  unfold Gram.entryValue
  cases a anchor <;> simp [Gram.spinVal] <;> omega

def rowVectors (i : Nat) (r : TallyRow) : List Vector :=
  let ds := r.2.dedup
  [fixedVector (countWeights i 0 ds) (2-(ds.length:Int)),
   fixedVector (sourceWeights r++negativeWeights (entries i 0 ds)) ds.sum]

theorem row_vectors_sound (i : Nat) (r : TallyRow) (a : Nat→Bool)
    (fit : ∀ v∈rowVectors i r,Gram.read a v=0) :
    Direction.Holds (readOld a) r := by
  let ds := r.2.dedup
  let b := Centered.decode anchor a
  have first := (fixed_read (countWeights i 0 ds) (2-(ds.length:Int)) a).mp
    (fit _ List.mem_cons_self)
  have second := (fixed_read (sourceWeights r++negativeWeights (entries i 0 ds)) ds.sum a).mp
    (fit _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [picked_count_read] at first
  change 2*((picked i b 0 ds).length:Int)-(ds.length:Int)=2-(ds.length:Int) at first
  have len : (picked i b 0 ds).length=1 := by omega
  rw [read_append,negative_read,source_read,picked_value_read] at second
  change 2*Gram.read (readOld a) r.1-(2*(picked i b 0 ds).sum-ds.sum)=ds.sum at second
  have value : Gram.read (readOld a) r.1=(picked i b 0 ds).sum := by omega
  obtain ⟨z,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq] at value
  have member : z∈ds := (picked_sublist i 0 ds b).subset (eq.symm ▸ List.mem_cons_self)
  change Gram.read (readOld a) r.1∈r.2
  rw [value]
  simpa using (List.mem_dedup.mp member)

theorem row_vectors_complete (i : Nat) (r : TallyRow) (a : Nat→Bool) (choice : Nat→Nat)
    (fit : Direction.Holds a r)
    (correct : choice i=(r.2.dedup).idxOf (Gram.read a r.1)) :
    ∀ v∈rowVectors i r,Gram.read (paint a choice) v=0 := by
  let ds := r.2.dedup
  let b := Centered.decode anchor (paint a choice)
  let j := choice i
  have member : Gram.read a r.1∈ds := List.mem_dedup.mpr fit
  have index : j<ds.length := by
    change choice i<ds.length
    rw [correct]
    exact List.idxOf_lt_length_of_mem member
  have read : ds[j]=Gram.read a r.1 := by
    simp only [j,correct]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem member)
  have bits (k : Nat) : b (selector i k)=(k==(0+j)) := by
    change Centered.decode anchor (paint a choice) (selector i k)=_
    rw [paint_decode,paint_selector]
    simp [j]
  have pickedEq := picked_one i 0 ds b j index bits
  have oldEq : readOld (paint a choice)=a := by
    funext x
    rw [readOld,paint_decode,paint_source]
  intro v vm
  rcases List.mem_cons.mp vm with rfl|tail
  · apply (fixed_read _ _ _).mpr
    rw [picked_count_read,pickedEq]
    simp
  · obtain rfl := List.mem_singleton.mp tail
    apply (fixed_read _ _ _).mpr
    rw [read_append,negative_read,source_read,picked_value_read,oldEq,pickedEq,read]
    simp

#print axioms parity_row_exact
#print axioms base_exact
#print axioms picked_count_read
#print axioms picked_value_read
#print axioms fixed_read
#print axioms row_vectors_sound
#print axioms row_vectors_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector
