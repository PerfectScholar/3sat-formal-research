import ResidualAffineDenialOrbitTwoKernelKeys

/-! A nonzero translation preserving an occupied table can be quotiented out
using its zero-pivot transversal, before any intersections are computed. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffineRows (Eqn Equations)

set_option maxHeartbeats 3100000
set_option maxRecDepth 16000

abbrev Choice := Word × Nat

def bit (w : Word) (i : Nat) : Bool := w.getD i false

def stable (ws : List Word) (v : Word) : Bool :=
  ws.all fun w => ws.contains (addWord w v)

def offer (t : Table) (w : Word) : Option Choice :=
  let v := addWord w (t.2.headD [])
  if stable t.2 v then
    ((List.range t.1.length).find? (bit v)).map fun k => (v,k)
  else none

def pick (t : Table) : Option Choice := t.2.findSome? (offer t)

def coords (n k : Nat) : List Nat := (List.range n).filter (· != k)

def low (ws : List Word) (k : Nat) : List Word := ws.filter fun w => !bit w k

def high (ws : List Word) (k : Nat) : List Word := ws.filter fun w => bit w k

def cutWord (n k : Nat) (w : Word) : Word := (coords n k).map (bit w)

def rowAt (key : Equations) (i : Nat) : Eqn := key.getD i ⟨[],false⟩

def cutRow (key : Equations) (p : Choice) (i : Nat) : Eqn :=
  let e := rowAt key i
  if bit p.1 i then ⟨e.vars ++ (rowAt key p.2).vars,false⟩ else e

def reduce (t : Table) (p : Choice) : Table :=
  ((coords t.1.length p.2).map (cutRow t.1 p),
    (low t.2 p.2).map (cutWord t.1.length p.2))

def step (t : Table) : Table := (pick t).elim t (reduce t)

def tidy (t : Table) : Table :=
  (t.1, (t.2.filter fun w => w.length == t.1.length).dedup)

def compress (t : Table) : Table := (step^[t.1.length]) (tidy t)

def Good (t : Table) : Prop := t.2.Nodup ∧ ∀ w ∈ t.2, w.length = t.1.length

def Period (n : Nat) (ws : List Word) (v : Word) : Prop :=
  v.length = n ∧ (∃ i < n, bit v i = true) ∧ ∀ w ∈ ws, addWord w v ∈ ws

theorem tidy_good (t : Table) : Good (tidy t) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro w h
  exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_dedup.mp h)).2

theorem tidy_exact {t : Table} (good : Good t) (w : Word) : w ∈ (tidy t).2 ↔ w ∈ t.2 := by
  simp only [tidy,List.mem_dedup,List.mem_filter,beq_iff_eq]
  exact ⟨And.left,fun hw => ⟨hw,good.2 _ hw⟩⟩

theorem add_len {w v : Word} (size : w.length = v.length) :
    (addWord w v).length = w.length := by simp [addWord,size]

private theorem bit_get {w : Word} {i : Nat} (hi : i < w.length) : bit w i = w[i] := by
  simp [bit,List.getD_eq_getElem?_getD,hi]

theorem bit_add {w v : Word} {i : Nat} (lengths : w.length = v.length) (hi : i < w.length) :
    bit (addWord w v) i = bit w i + bit v i := by
  have bound := lengths ▸ hi
  have valid : i < (addWord w v).length := by rw [add_len lengths]; exact hi
  rw [bit_get valid,bit_get hi,bit_get bound]
  exact List.getElem_zipWith ..

theorem word_ext {w v : Word} (same : w.length = v.length)
    (read : ∀ i < w.length, bit w i = bit v i) : w = v := by
  apply List.ext_getElem same
  intro i hi hj
  simpa only [bit_get hi,bit_get hj] using read i hi

theorem add_twice {w v : Word} (same : w.length = v.length) :
    addWord (addWord w v) v = w := by
  have hl := add_len same
  have hs : (addWord w v).length = v.length := hl.trans same
  apply word_ext ((add_len hs).trans hl)
  intro i hi
  rw [add_len hs,hl] at hi
  rw [bit_add hs (hl.symm ▸ hi),bit_add same hi]
  cases bit w i <;> cases bit v i <;> rfl

private theorem delta_for {u v : Word} (same : u.length = v.length) :
    addWord (addWord u v) u = v := by
  have hl := add_len same
  apply word_ext ((add_len hl).trans (hl.trans same))
  intro i hi
  have within : i < u.length := by simpa only [add_len hl,hl] using hi
  rw [bit_add hl (hl.symm ▸ within),bit_add same within]
  cases bit u i <;> cases bit v i <;> rfl

private theorem members_stable {ws : List Word} {v : Word} :
    stable ws v = true ↔ ∀ w ∈ ws, addWord w v ∈ ws := by
  simp [stable,List.all_eq_true]

theorem pick_spec {t : Table} (good : Good t) {p : Choice} (hit : pick t = some p) :
    p.1.length = t.1.length ∧ p.2 < t.1.length ∧ bit p.1 p.2 = true ∧
      ∀ w ∈ t.2, addWord w p.1 ∈ t.2 := by
  obtain ⟨before,w,after,layout,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  have hw : w ∈ t.2 := layout.symm ▸ List.mem_append_right before List.mem_cons_self
  let v := addWord w (t.2.headD [])
  have headMem : t.2.headD [] ∈ t.2 := by
    cases ht : t.2 with
    | nil => simp [ht] at hw
    | cons u us => simp
  have width : v.length = t.1.length :=
    (add_len ((good.2 w hw).trans (good.2 _ headMem).symm)).trans (good.2 w hw)
  change (if stable t.2 v then
    ((List.range t.1.length).find? (bit v)).map (fun k => (v,k)) else none) = some p at found
  have st : stable t.2 v = true := by
    by_contra no
    simp only [no,ite_false] at found
    cases found
  have extract : ((List.range t.1.length).find? (bit v)).map (fun i => (v,i)) = some p := by
    simpa only [st,ite_true] using found
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp extract
  exact ⟨width,List.mem_range.mp (List.mem_of_find?_eq_some hi),List.find?_some hi,members_stable.mp st⟩

theorem pick_complete {t : Table} (good : Good t) (nonempty : t.2 ≠ []) {v : Word}
    (period : Period t.1.length t.2 v) : (pick t).isSome = true := by
  obtain ⟨wide,⟨i,hi,hbit⟩,steady⟩ := period
  let head := t.2.headD []
  have headMem : head ∈ t.2 := by
    cases seen : t.2 with
    | nil => exact (nonempty seen).elim
    | cons w ws => simp [head,seen]
  let w := addWord head v
  have hw := steady head headMem
  have recover : addWord w head = v := delta_for ((good.2 head headMem).trans wide.symm)
  have ready : stable t.2 v = true := members_stable.mpr steady
  have some : ((List.range t.1.length).find? (bit v)).isSome = true :=
    List.isSome_find?.trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,hbit⟩)
  have found : (offer t w).isSome = true := by
    unfold offer
    change (if stable t.2 (addWord w head) then
      ((List.range t.1.length).find? (bit (addWord w head))).map _ else none).isSome = true
    simp [recover,ready,some]
  exact List.isSome_findSome?.trans (List.any_eq_true.mpr ⟨w,hw,found⟩)

private theorem coord_mem {n k i : Nat} : i ∈ coords n k ↔ i < n ∧ i ≠ k := by
  simp [coords]

private theorem cut_injective {n k : Nat} {x y : Word}
    (lx : x.length = n) (ly : y.length = n) (kx : bit x k = false) (ky : bit y k = false)
    (same : cutWord n k x = cutWord n k y) : x = y := by
  apply word_ext (lx.trans ly.symm)
  intro i hi
  by_cases skip : i = k
  · rw [skip,kx,ky]
  · exact List.map_inj_left.mp same i (coord_mem.mpr ⟨lx ▸ hi,skip⟩)

private theorem translate_bit {t : Table} {p : Choice}
    (wide : p.1.length = t.1.length) (pivot : p.2 < t.1.length) (on : bit p.1 p.2 = true)
    {w : Word} (len : w.length = t.1.length) :
    bit (addWord w p.1) p.2 = !bit w p.2 := by
  rw [bit_add (len.trans wide.symm) (len.symm ▸ pivot),on]
  cases bit w p.2 <;> rfl

theorem half_words {t : Table} (good : Good t) {p : Choice} (hit : pick t = some p) :
    2 * (reduce t p).2.length = t.2.length := by
  obtain ⟨wide,pivot,on,stay⟩ := pick_spec good hit
  have lowND : (low t.2 p.2).Nodup := good.1.filter _
  have highND : (high t.2 p.2).Nodup := good.1.filter _
  have sliceLow (w : Word) : w ∈ low t.2 p.2 ↔ w ∈ t.2 ∧ bit w p.2 = false := by simp [low]
  have sliceHigh (w : Word) : w ∈ high t.2 p.2 ↔ w ∈ t.2 ∧ bit w p.2 = true := by simp [high]
  have paired : (low t.2 p.2).toFinset.card = (high t.2 p.2).toFinset.card := by
    classical
    apply Finset.card_bij (fun w _ => addWord w p.1)
    · intro w hw
      obtain ⟨mem,lowBit⟩ := (sliceLow w).mp (List.mem_toFinset.mp hw)
      exact List.mem_toFinset.mpr ((sliceHigh _).mpr ⟨stay _ mem,by simp [translate_bit wide pivot on (good.2 _ mem),lowBit]⟩)
    · intro w hw u hu eq
      have wf := (sliceLow w).mp (List.mem_toFinset.mp hw)
      have uf := (sliceLow u).mp (List.mem_toFinset.mp hu)
      simpa only [add_twice ((good.2 _ wf.1).trans wide.symm),add_twice ((good.2 _ uf.1).trans wide.symm)]
        using congrArg (fun x => addWord x p.1) eq
    · intro w hw
      obtain ⟨mem,highBit⟩ := (sliceHigh w).mp (List.mem_toFinset.mp hw)
      refine ⟨addWord w p.1,List.mem_toFinset.mpr ((sliceLow _).mpr ⟨stay _ mem,?_⟩),
        add_twice ((good.2 _ mem).trans wide.symm)⟩
      simp [translate_bit wide pivot on (good.2 _ mem),highBit]
  rw [List.toFinset_card_of_nodup lowND,List.toFinset_card_of_nodup highND] at paired
  have divide : t.2.length = (high t.2 p.2).length + (low t.2 p.2).length :=
    List.length_eq_length_filter_add (bit · p.2)
  change 2 * ((low t.2 p.2).map _).length = _
  rw [List.length_map]
  omega

theorem reduce_good {t : Table} (good : Good t) {p : Choice} :
    Good (reduce t p) := by
  refine ⟨?_,?_⟩
  · apply (List.nodup_map_iff_inj_on (good.1.filter _)).mpr
    intro w hw v hv equal
    obtain ⟨mw,bw⟩ := List.mem_filter.mp hw
    obtain ⟨mv,bv⟩ := List.mem_filter.mp hv
    exact cut_injective (good.2 _ mw) (good.2 _ mv) (by simpa using bw) (by simpa using bv) equal
  · intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    simp [reduce,cutWord]

theorem reduce_width_lt {t : Table} (good : Good t) {p : Choice} (hit : pick t = some p) :
    (reduce t p).1.length < t.1.length := by
  have pivot := (pick_spec good hit).2.1
  have shrinks : ((List.range t.1.length).filter (fun i => i != p.2)).length < (List.range t.1.length).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.2,List.mem_range.mpr pivot,by simp⟩
  simpa [reduce,coords] using shrinks

private theorem reading_get {key : Equations} (a : Assignment) {i : Nat} (hi : i < key.length) :
    bit (signature key a) i = reading a (rowAt key i) := by
  simp [signature,bit,rowAt,List.getD_eq_getElem?_getD,hi]

theorem reduce_exact {t : Table} (good : Good t) {p : Choice} (hit : pick t = some p) (a : Assignment) :
    signature (reduce t p).1 a ∈ (reduce t p).2 ↔ signature t.1 a ∈ t.2 := by
  let w := signature t.1 a
  let v := if bit w p.2 then addWord w p.1 else w
  obtain ⟨wide,pivot,on,stay⟩ := pick_spec good hit
  have len : w.length = t.1.length := signature_length ..
  have lenV : v.length = t.1.length := by
    dsimp only [v]
    split
    · exact (add_len (len.trans wide.symm)).trans len
    · exact len
  have lowV : bit v p.2 = false := by
    cases sel : bit w p.2 with
    | false => simp [v,sel]
    | true => simp [v,sel,translate_bit wide pivot on len]
  have exactMem : v ∈ t.2 ↔ w ∈ t.2 := by
    by_cases sel : bit w p.2 = true
    · simp only [v,sel,ite_true]
      exact ⟨fun h => (add_twice (len.trans wide.symm)) ▸ stay _ h,stay _⟩
    · simp [v,sel]
  have sig : signature (reduce t p).1 a = cutWord t.1.length p.2 v := by
    simp only [reduce,signature,List.map_map,cutWord]
    apply List.map_inj_left.mpr
    intro i hi
    have inside := (coord_mem.mp hi).1
    change reading a (cutRow t.1 p i) = bit v i
    have value (i : Nat) (hi : i < t.1.length) := reading_get a hi
    have wp : bit w p.2 = reading a (rowAt t.1 p.2) := value _ pivot
    have wi : bit w i = reading a (rowAt t.1 i) := value _ inside
    have appRead : reading a ⟨(rowAt t.1 i).vars ++ (rowAt t.1 p.2).vars,false⟩ =
        reading a (rowAt t.1 i) + reading a (rowAt t.1 p.2) := by simp [reading,List.map_append]
    cases changeBit : bit p.1 i <;> cases sel : bit w p.2 <;>
      simp [cutRow,changeBit,appRead,v,bit_add (len.trans wide.symm) (len.symm ▸ inside),← wp,← wi,sel,Bool.zero_eq_false]
  rw [sig,← exactMem]
  constructor
  · intro found
    obtain ⟨x,xl,eq⟩ := List.mem_map.mp found
    obtain ⟨xm,zero⟩ := List.mem_filter.mp xl
    exact (cut_injective (good.2 _ xm) lenV (by simpa using zero) lowV eq) ▸ xm
  · intro used
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨used,by simp [lowV]⟩)

theorem step_good {t : Table} (good : Good t) : Good (step t) := by
  cases hit : pick t with
  | none => simpa [step,hit] using good
  | some p => simpa [step,hit] using reduce_good (p := p) good

theorem step_exact {t : Table} (good : Good t) (a : Assignment) :
    signature (step t).1 a ∈ (step t).2 ↔ signature t.1 a ∈ t.2 := by
  cases h : pick t with
  | none => simp [step,h]
  | some p => simpa [step,h] using reduce_exact good h a

theorem iterate_good {t : Table} (good : Good t) (n : Nat) : Good ((step^[n]) t) := by
  induction n with
  | zero => exact good
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_good ih

theorem iterate_exact {t : Table} (good : Good t) (a : Assignment) (n : Nat) :
    signature ((step^[n]) t).1 a ∈ ((step^[n]) t).2 ↔ signature t.1 a ∈ t.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact (iterate_good good n) a).trans ih

theorem no_period_at_fixed {t : Table} (good : Good t) {n : Nat} (enough : t.1.length ≤ n) :
    pick ((step^[n]) t) = none := by
  induction n generalizing t with
  | zero =>
    have no : t.1.length = 0 := Nat.eq_zero_of_le_zero enough
    cases found : pick t with
    | none => exact found
    | some p => exact (Nat.not_lt_zero _ (no ▸ (pick_spec good found).2.1)).elim
  | succ n ih =>
    cases hit : pick t with
    | none =>
      have fixed : step t = t := by simp [step,hit]
      rw [Function.iterate_fixed fixed]
      exact hit
    | some p =>
      have progress := reduce_width_lt good hit
      have k : (step t).1.length ≤ n := by simp only [step,hit,Option.elim_some]; omega
      rw [Function.iterate_succ_apply]
      exact ih (step_good good) k

theorem compress_good (t : Table) : Good (compress t) :=
  iterate_good (tidy_good t) _

theorem compress_exact {t : Table} (good : Good t) (a : Assignment) :
    signature (compress t).1 a ∈ (compress t).2 ↔ signature t.1 a ∈ t.2 :=
  (iterate_exact (tidy_good t) a _).trans (tidy_exact good _)

theorem compress_period_free (t : Table) (nonempty : (compress t).2 ≠ []) {v : Word} :
    ¬ Period (compress t).1.length (compress t).2 v := by
  intro hp
  have none : pick (compress t) = none := no_period_at_fixed (tidy_good t) le_rfl
  have yes := pick_complete (compress_good t) nonempty hp
  simp [none] at yes

#print axioms pick_complete
#print axioms half_words
#print axioms compress_exact
#print axioms compress_period_free
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient
