import ResidualAffineDenialOrbitAffineComplementLearningBounds

/-! A parity is forced on unoccupied words exactly when its opposite
hyperplane is full. Candidate masks are generated only at density at least
one half, so their number is bounded by the explicit occupied list. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (enumList enumList_succ mem_enumList length_enumList)
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered)
open CollectiveCover (Fiber conditioned)
open PeriodQuotient (Good)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def parity (w mask : Word) : Bool := (List.zipWith Bool.and w mask).sum

def count (ws : List Word) (mask : Word) (sign : Bool) : Nat :=
  (ws.filter fun w => parity w mask == sign).length

def liftVars (key : Equations) (mask : Word) : List Nat :=
  ((key.zip mask).filter Prod.snd).flatMap fun p => p.1.vars

def row (key : Equations) (mask : Word) (sign : Bool) : Eqn := ⟨liftVars key mask,sign⟩

def width (t : Table) : Nat :=
  if 2^t.1.length ≤ 2 * t.2.length then t.1.length else 0

def masks (t : Table) : List Word := enumList (width t)

def offer (t : Table) (mask : Word) : Option Eqn :=
  if mask.contains true then
    if count t.2 mask false == 2^(t.1.length-1) then some (row t.1 mask true)
    else if count t.2 mask true == 2^(t.1.length-1) then some (row t.1 mask false)
    else none
  else none

def constraints (t : Table) : Equations := (masks t).filterMap (offer t)

def necessary (p : Fiber × Table) : Equations := constraints (prepare p)

private theorem parity_cons (b c : Bool) (w mask : Word) :
    parity (b :: w) (c :: mask) = (b && c) + parity w mask := by simp [parity]

private theorem count_append (xs ys : List Word) (m : Word) (b : Bool) :
    count (xs ++ ys) m b = count xs m b + count ys m b := by
  simp only [count,List.filter_append,List.length_append]

private theorem count_double (ws : List Word) (m : Word) (h b : Bool) :
    count (ws.flatMap fun w => [false :: w,true :: w]) (h :: m) b =
      if h then ws.length else 2 * count ws m b := by
  induction ws with
  | nil => cases h <;> rfl
  | cons w ws ih =>
    have both : count [false :: w,true :: w] (h :: m) b =
        if h then 1 else 2 * count [w] m b := by
      cases h <;> cases b <;> cases bit : parity w m <;>
        simp [count,parity_cons,Bool.add_eq_xor,bit]
    rw [List.flatMap_cons,count_append,both,ih]
    cases h
    · simp only [Bool.false_eq_true,ite_false]
      rw [show w::ws = [w] ++ ws from rfl,count_append,Nat.mul_add]
    · simp only [ite_true,List.length_cons]
      exact Nat.add_comm ..

private theorem count_balanced {m : Word} (nz : true ∈ m) (b : Bool) :
    count (enumList m.length) m b = 2^(m.length-1) := by
  induction m with
  | nil => simp at nz
  | cons h m ih =>
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [enumList_succ,count_double]
    cases h with
    | true => simp
    | false =>
      have used : true ∈ m := by simpa using nz
      have positive : 0 < m.length := List.length_pos_of_mem used
      simp only [Bool.false_eq_true,ite_false,ih used]
      have exp : m.length = m.length-1+1 := by omega
      conv_rhs => rw [exp,Nat.pow_succ,Nat.mul_comm]

private theorem count_card (ws : List Word) (nd : ws.Nodup) (m : Word) (b : Bool) :
    (ws.toFinset.filter fun w => parity w m = b).card = count ws m b := by
  have eq : (ws.toFinset.filter fun w => parity w m = b) =
      (ws.filter fun w => parity w m == b).toFinset := by ext; simp
  rw [eq,List.toFinset_card_of_nodup (nd.filter _)]
  rfl

theorem full_side_exact {t : Table} (shape : Good t) {m : Word}
    (fits : m.length = t.1.length) (nz : true ∈ m) (b : Bool) :
    count t.2 m b = 2^(t.1.length-1) ↔
      ∀ w : Word, w.length = t.1.length → parity w m = b → w ∈ t.2 := by
  classical
  let all := (enumList t.1.length).toFinset.filter fun w => parity w m = b
  let listed := t.2.toFinset.filter fun w => parity w m = b
  have size : all.card = 2^(t.1.length-1) := by
    rw [count_card _ (enum_nodup _)]; exact fits ▸ count_balanced nz b
  have sub : listed ⊆ all := by
    intro w hw
    obtain ⟨present,side⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨words_in_cube shape present,side⟩
  have listedSize : listed.card = count t.2 m b := count_card _ shape.1 _ _
  constructor
  · intro enough w wd side
    have equal := Finset.eq_of_subset_of_card_le sub (by rw [size,listedSize,enough])
    have inAll : w ∈ all := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_enumList.mpr wd),side⟩
    rw [← equal] at inAll
    exact List.mem_toFinset.mp (Finset.mem_filter.mp inAll).1
  · intro covers
    have back : all ⊆ listed := by
      intro w hw
      obtain ⟨present,side⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (covers w (mem_enumList.mp (List.mem_toFinset.mp present)) side),side⟩
    exact listedSize.symm.trans ((congrArg Finset.card (Finset.Subset.antisymm sub back)).trans size)

theorem row_exact (key : Equations) (mask : Word) (b : Bool) (a : Assignment) :
    (row key mask b).Holds a ↔ parity (signature key a) mask = b := by
  have same : (List.map a (liftVars key mask)).sum = parity (signature key a) mask := by
    induction key generalizing mask with
    | nil => simp [liftVars,signature,parity]
    | cons k ks ih =>
      cases mask with
      | nil => simp [liftVars,parity]
      | cons c cs =>
        have sig : signature (k::ks) a = reading a k :: signature ks a := rfl
        cases c with
        | false =>
          have drop : liftVars (k::ks) (false::cs) = liftVars ks cs := by simp [liftVars]
          rw [drop,sig,parity_cons,ih]
          simp [Bool.add_eq_xor]
        | true =>
          have keep : liftVars (k::ks) (true::cs) = k.vars ++ liftVars ks cs := by simp [liftVars]
          rw [keep,sig,parity_cons,List.map_append,List.sum_append,ih]
          simp [reading]
  exact Eq.congr_left same

private theorem offer_shape {t : Table} {m : Word} {e : Eqn} (hit : offer t m = some e) :
    true ∈ m ∧ ∃ b, count t.2 m b = 2^(t.1.length-1) ∧ e = row t.1 m (!b) := by
  unfold offer at hit
  split at hit
  · rename_i nz
    refine ⟨List.contains_iff_mem.mp nz,?_⟩
    split at hit
    · rename_i all
      exact ⟨false,beq_iff_eq.mp all,(Option.some.inj hit).symm⟩
    · split at hit
      · rename_i all
        exact ⟨true,beq_iff_eq.mp all,(Option.some.inj hit).symm⟩
      · contradiction
  · contradiction

private theorem mask_length {t : Table} {m : Word}
    (used : m ∈ masks t) (nz : true ∈ m) : m.length = t.1.length := by
  have len := mem_enumList.mp used
  unfold width at len
  split at len
  · exact len
  · exact (Nat.not_lt_zero _ (len ▸ List.length_pos_of_mem nz)).elim

theorem constraints_sound {t : Table} (shape : Good t) {a : Assignment}
    (outside : signature t.1 a ∉ t.2) : (constraints t).Holds a := by
  intro e he
  obtain ⟨m,hm,found⟩ := List.mem_filterMap.mp he
  obtain ⟨nz,b,filled,rfl⟩ := offer_shape found
  have bound := mask_length hm nz
  have side := (full_side_exact shape bound nz b).mp filled
  have missing : parity (signature t.1 a) m ≠ b :=
    fun atB => outside (side _ (signature_length ..) atB)
  exact (row_exact ..).mpr (Bool.eq_not_of_ne missing)

theorem constraints_complete {t : Table} (shape : Good t) {m : Word}
    (fits : m.length = t.1.length) (nz : true ∈ m) {b : Bool}
    (someOutside : ∃ w : Word, w.length = t.1.length ∧ w ∉ t.2)
    (entails : ∀ w : Word, w.length = t.1.length → w ∉ t.2 → parity w m = b) :
    row t.1 m b ∈ constraints t := by
  classical
  have other : count t.2 m (!b) = 2^(t.1.length-1) := by
    apply (full_side_exact shape fits nz (!b)).mpr
    intro w len parity
    by_contra excluded
    have h := (entails w len excluded).symm.trans parity
    cases b <;> contradiction
  have enough : 2^(t.1.length-1) ≤ t.2.length :=
    other ▸ List.length_filter_le ..
  have exp : t.1.length = t.1.length-1+1 := by
    have := List.length_pos_of_mem nz
    omega
  have power : 2^t.1.length ≤ 2*t.2.length := by
    conv_lhs => rw [exp,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 enough
  have candidate : m ∈ masks t := by
    simpa [masks,width,power] using (mem_enumList.mpr fits : m ∈ enumList t.1.length)
  apply List.mem_filterMap.mpr
  refine ⟨m,candidate,?_⟩
  cases b with
  | true =>
    have cf : count t.2 m false = 2^(t.1.length-1) := other
    simp [offer,nz,cf]
  | false =>
    have falseNotFull : count t.2 m false ≠ 2^(t.1.length-1) := by
      intro filled
      obtain ⟨w,wd,outside⟩ := someOutside
      exact outside ((full_side_exact shape fits nz false).mp filled w wd (entails w wd outside))
    have ct : count t.2 m true = 2^(t.1.length-1) := other
    simp [offer,nz,ct,falseNotFull]

theorem constraints_scope {s : Finset Nat} {t : Table} (scope : Covered s t.1) :
    Covered s (constraints t) := by
  intro e he v hv
  obtain ⟨m,_,found⟩ := List.mem_filterMap.mp he
  obtain ⟨_,b,_,rfl⟩ := offer_shape found
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hv
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hr).1
  have range : i < t.1.length := by rw [List.length_zip] at hi; omega
  have source : r.1 = t.1[i] := by
    have h := congrArg Prod.fst eq
    rw [List.getElem_zip] at h
    exact h.symm
  exact scope r.1 (source.symm ▸ List.getElem_mem range) v used

theorem necessary_sound {p : Fiber} {t : Table}
    (size : p.2.length = p.1.2.length) (shape : Good t) {a : Assignment}
    (base : (conditioned p).Holds a) (avoid : signature t.1 a ∉ t.2) :
    (necessary (p,t)).Holds a :=
  constraints_sound (PeriodQuotient.compress_good _) (fun hit => avoid ((prepare_models size shape base).mp hit))

theorem necessary_scope {s : Finset Nat} (p : Fiber) {t : Table} (scope : Covered s t.1) :
    Covered s (necessary (p,t)) :=
  constraints_scope (prepare_scope p scope)

#print axioms full_side_exact
#print axioms constraints_complete
#print axioms necessary_sound
#print axioms necessary_scope
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial
