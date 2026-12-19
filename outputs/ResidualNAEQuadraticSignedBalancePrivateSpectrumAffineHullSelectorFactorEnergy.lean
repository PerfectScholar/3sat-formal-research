import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactor

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Gram (Vector)
open Iteration (Feasible evalInteger evalInteger_exact)
set_option maxHeartbeats 3000000

def selection : Domain→(Nat→Bool)→Int
  | [],_=>0
  | w::ws,bits=>(if bits 0 then w else 0)+selection ws (fun j=>bits (j+1))

theorem sums_exact (b : Int) (ws : Domain) (z : Int) :
    z∈sums b ws↔∃ bits : Nat→Bool,z=b+selection ws bits := by
  induction ws generalizing z with
  | nil => simp [sums,selection]
  | cons w ws ih =>
    constructor
    · intro m
      rcases List.mem_append.mp m with old|new
      · obtain ⟨bits,eq⟩ := (ih z).mp old
        refine ⟨fun | 0=>false | k+1=>bits k,?_⟩
        simpa [selection] using eq
      · obtain ⟨t,tm,rfl⟩ := List.mem_map.mp new
        obtain ⟨bits,eq⟩ := (ih t).mp tm
        refine ⟨fun | 0=>true | k+1=>bits k,?_⟩
        change t+w=b+(w+selection ws bits)
        omega
    · rintro ⟨bits,eq⟩
      let tail := fun j=>bits (j+1)
      have tailMem := (ih (b+selection ws tail)).mpr ⟨tail,rfl⟩
      cases h : bits 0
      · apply List.mem_append_left _ 
        rw [eq]
        simpa [selection,h,tail] using tailMem
      · apply List.mem_append_right _
        refine List.mem_map.mpr ⟨b+selection ws tail,tailMem,?_⟩
        simp [selection,h] at eq
        change b+selection ws (fun j=>bits (j+1))+w=z
        omega

theorem selection_picked (i start : Nat) (ws : Domain) (a : Nat→Bool) :
    selection ws (fun j=>a (selector i (start+j)))=(picked i a start ws).sum := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    have align : (fun j=>a (selector i (start+(j+1))))=(fun j=>a (selector i (start+1+j))) := by
      funext j
      rw [show start+(j+1)=start+1+j by omega]
    simp only [selection,Nat.add_zero,align,ih]
    by_cases h : a (selector i start)=true
    · simp [picked,h]
    · have off : a (selector i start)=false := Bool.eq_false_iff.mpr h
      simp [picked,off]

def paintBits (a : Nat→Bool) (choice : Nat→Nat→Bool) (x : Nat) : Bool :=
  let p := Nat.unpair x
  if p.1=0 then a p.2
  else if p.1=1 then choice (Nat.unpair p.2).1 (Nat.unpair p.2).2
  else true

theorem paint_bits_source (a : Nat→Bool) (g : Nat→Nat→Bool) (v : Nat) :
    paintBits a g (source v)=a v := by simp [paintBits,source,Nat.unpair_pair]

theorem paint_bits_selector (a : Nat→Bool) (g : Nat→Nat→Bool) (i j : Nat) :
    paintBits a g (selector i j)=g i j := by simp [paintBits,selector,Nat.unpair_pair]

theorem paint_bits_anchor (a : Nat→Bool) (g : Nat→Nat→Bool) : paintBits a g anchor=true := by
  simp [paintBits,anchor,Nat.unpair_pair]

theorem paint_bits_decode (a : Nat→Bool) (g : Nat→Nat→Bool) (x : Nat) :
    Centered.decode anchor (paintBits a g) x=paintBits a g x := by
  simp [Centered.decode,paint_bits_anchor]

theorem paint_bits_old (a : Nat→Bool) (g : Nat→Nat→Bool) : readOld (paintBits a g)=a := by
  funext x
  rw [readOld,paint_bits_decode,paint_bits_source]

def factoredVector (i : Nat) (r : TallyRow) (c : Code) : Vector :=
  fixedVector (sourceWeights r++negativeWeights (entries i 0 c.2)) (2*c.1+c.2.sum)

theorem factored_read (i : Nat) (r : TallyRow) (b : Int) (ws : Domain) (a : Nat→Bool) :
    Gram.read a (factoredVector i r (b,ws))=0↔
      Gram.read (readOld a) r.1=b+selection ws (fun j=>Centered.decode anchor a (selector i j)) := by
  unfold factoredVector
  rw [fixed_read,read_append,negative_read,source_read,picked_value_read]
  rw [←selection_picked i 0 ws (Centered.decode anchor a)]
  simp only [Nat.zero_add]
  omega

def compactRow (i : Nat) (r : TallyRow) : List Vector :=
  match recognize r.2 with
  | none=>rowVectors i r
  | some code=>[factoredVector i r code]

theorem compact_row_sound (i : Nat) (r : TallyRow) (a : Nat→Bool)
    (fit : ∀ v∈compactRow i r,Gram.read a v=0) : Direction.Holds (readOld a) r := by
  cases h : recognize r.2 with
  | none => exact row_vectors_sound i r a (by simpa [compactRow,h] using fit)
  | some code =>
    obtain ⟨b,ws⟩ := code
    have zero := fit (factoredVector i r (b,ws)) (by simp [compactRow,h])
    have eq := (factored_read i r b ws a).mp zero
    exact ((recognize_exact r.2 b ws h).1 _).mpr ((sums_exact b ws _).mpr ⟨_,eq⟩)

theorem compact_row_complete (i : Nat) (r : TallyRow) (a : Nat→Bool) (fit : Direction.Holds a r) :
    ∃ bits : Nat→Bool,∀ g : Nat→Nat→Bool,g i=bits→
      ∀ v∈compactRow i r,Gram.read (paintBits a g) v=0 := by
  cases h : recognize r.2 with
  | some code =>
    obtain ⟨b,ws⟩ := code
    obtain ⟨bits,eq⟩ := (sums_exact b ws _).mp (((recognize_exact r.2 b ws h).1 _).mp fit)
    refine ⟨bits,fun g chosen v vm=>?_⟩
    have same : v=factoredVector i r (b,ws) := by simpa [compactRow,h] using vm
    rw [same,factored_read,paint_bits_old]
    simpa [paint_bits_decode,paint_bits_selector,chosen] using eq
  | none =>
    let ds := r.2.dedup
    let j := ds.idxOf (Gram.read a r.1)
    have member : Gram.read a r.1∈ds := List.mem_dedup.mpr fit
    have index : j<ds.length := List.idxOf_lt_length_of_mem member
    have value : ds[j]=Gram.read a r.1 := List.getElem_idxOf index
    refine ⟨fun k=>k==j,fun g chosen v vm=>?_⟩
    have bits (k : Nat) : Centered.decode anchor (paintBits a g) (selector i k)=(k==(0+j)) := by
      simp [paint_bits_decode,paint_bits_selector,chosen]
    have pickedEq := picked_one i 0 ds (Centered.decode anchor (paintBits a g)) j index bits
    have vm' : v∈rowVectors i r := by simpa [compactRow,h] using vm
    rcases List.mem_cons.mp vm' with rfl|rest
    · apply (fixed_read _ _ _).mpr
      rw [picked_count_read,pickedEq]
      simp
    · obtain rfl := List.mem_singleton.mp rest
      apply (fixed_read _ _ _).mpr
      rw [read_append,negative_read,source_read,picked_value_read,paint_bits_old,pickedEq,value]
      simp

def compactVectors (s : TallyState) : List Vector :=
  (baseRows s).zipIdx.flatMap fun p=>compactRow p.2 p.1

theorem compact_vectors_exact (s : TallyState) :
    (∃ a : Nat→Bool,∀ v∈compactVectors s,Gram.read a v=0)↔∃ a,Direction.Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨readOld a,(base_exact s _).mp ?_⟩
    intro r rm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp rm
    apply compact_row_sound i r a
    intro v vm
    exact fit v (List.mem_flatMap.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hi,vm⟩)
  · rintro ⟨a,fit⟩
    have rowChoice (i : Nat) : ∃ bits : Nat→Bool,∀ g : Nat→Nat→Bool,g i=bits→
        ∀ r : TallyRow,(r,i)∈(baseRows s).zipIdx→
        ∀ v∈compactRow i r,Gram.read (paintBits a g) v=0 := by
      cases hi : (baseRows s)[i]? with
      | none =>
        refine ⟨fun _=>false,fun g chosen r rm=>?_⟩
        have eq := List.mem_zipIdx_iff_getElem?.mp rm
        rw [hi] at eq
        contradiction
      | some r =>
        have rm := List.mem_iff_getElem?.mpr ⟨i,hi⟩
        obtain ⟨bits,proof⟩ := compact_row_complete i r a ((base_exact s a).mpr fit r rm)
        refine ⟨bits,fun g chosen r' used=>?_⟩
        have same := List.mem_zipIdx_iff_getElem?.mp used
        rw [hi] at same
        obtain rfl := Option.some.inj same
        exact proof g chosen
    classical
    let g : Nat→Nat→Bool := fun i=>Classical.choose (rowChoice i)
    refine ⟨paintBits a g,fun v vm=>?_⟩
    obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp vm
    exact Classical.choose_spec (rowChoice p.2) g rfl p.1 pm v inside

def compactRaw (s : TallyState) : Energy := (-diagonal (compactVectors s),edges (compactVectors s))

def compactEnergy (s : TallyState) : Energy := Budget.normalize (compactRaw s)

theorem compact_raw_exact (s : TallyState) : Feasible (compactRaw s)↔∃ a,Direction.Models s a := by
  have pointwise (a : Nat→Bool) : energyCost a (compactRaw s).2≤((compactRaw s).1:ℚ)↔
      ∀ v∈compactVectors s,Gram.read a v=0 := by
    rw [←evalInteger_exact,←squares_zero]
    have eq := total_read (compactVectors s) a
    change (evalInteger (edges (compactVectors s)) a:ℚ)≤((-diagonal (compactVectors s):Int):ℚ)↔_
    exact_mod_cast (show evalInteger (edges (compactVectors s)) a≤-diagonal (compactVectors s)↔_ by omega)
  exact (exists_congr pointwise).trans (compact_vectors_exact s)

theorem compact_energy_exact (s : TallyState) : Feasible (compactEnergy s)↔∃ a,Direction.Models s a :=
  (exists_congr (fun a=>Budget.normalize_exact a (compactRaw s))).trans (compact_raw_exact s)

theorem compact_count (i : Nat) (r : TallyRow) (b : Int) (ws : Domain) (h : recognize r.2=some (b,ws)) :
    (compactRow i r).length=1 ∧
    ((compactRow i r).map List.length).sum=r.1.length+ws.length+1 := by
  simp [compactRow,h,factoredVector,fixedVector,sourceWeights,negativeWeights,entries,Nat.add_assoc]

def decideCompact (k : Nat) (s : TallyState) : Option Bool :=
  AffineHull.Centered.Restriction.oracle k (compactEnergy s)

theorem decide_compact_exact (k : Nat) (s : TallyState) (b : Bool) (hit : decideCompact k s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (AffineHull.Centered.Restriction.oracle_exact k _ b hit).trans (compact_energy_exact s)

#print axioms sums_exact
#print axioms factored_read
#print axioms compact_row_sound
#print axioms compact_row_complete
#print axioms compact_vectors_exact
#print axioms compact_energy_exact
#print axioms compact_count
#print axioms decide_compact_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

