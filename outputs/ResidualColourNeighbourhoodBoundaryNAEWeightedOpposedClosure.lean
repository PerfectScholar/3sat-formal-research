import ResidualColourNeighbourhoodBoundaryNAEWeightedOpposedTransferNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (start_good start_names start_weight start_length names_iff prepare_names prepare_weight prepare_good prepare_length)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem raw_length (f out : WeightedFormula) (v : Nat) (hit : rawAt f v=some out) : out.length=f.length := by
  obtain ⟨r,rm,s,sm,_,_,_,rfl⟩ := raw_data f out v hit
  have a := (List.perm_cons_erase rm).length_eq
  have b := (List.perm_cons_erase sm).length_eq
  rw [List.length_append]
  have c : (transfer v (orient v r) (orient v s)).length=2 := by
    unfold transfer
    split <;> rfl
  simp only [List.length_cons] at a b
  omega

def next (f : WeightedFormula) : Option WeightedFormula :=
  (names f).findSome? (rawAt f)

theorem next_some (f out : WeightedFormula) (hit : next f=some out) : ∃ v∈names f,rawAt f v=some out :=
  List.exists_of_findSome?_eq_some hit

theorem next_none_iff (f : WeightedFormula) : next f=none↔∀ v,rawAt f v=none := by
  rw [next,List.findSome?_eq_none_iff]
  constructor
  · intro h v
    cases e : rawAt f v with
    | none => rfl
    | some out =>
      obtain ⟨r,rm,s,sm,rh,sh,opp,eq⟩ := raw_data f out v e
      have mem : v∈names f := (names_iff _ _).mpr ⟨r,rm,rh⟩
      have no := h v mem
      rw [e] at no
      contradiction
  · intro h v _
    exact h v

def tick (f : WeightedFormula) : WeightedFormula :=
  match next f with
  | some out=>prepare out
  | none=>f

def core (f : WeightedFormula) : WeightedFormula :=
  tick^[positions f] (Closure.start f)

theorem tick_cost (f : WeightedFormula) (g : Good f) (a : Nat→Bool) : cost (tick f) a=cost f a := by
  unfold tick
  cases h : next f with
  | none => rfl
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out h
    exact (prepare_cost out a).trans (raw_cost f out v g hit a)

theorem tick_good (f : WeightedFormula) (g : Good f) : Good (tick f) := by
  let K := (f.map Prod.snd).sum
  have upper : ∀ r∈f,r.2≤K := by
    intro r rm
    exact List.single_le_sum (fun w wm=>by
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp wm
      exact (g q qm).2.2) r.2 (List.mem_map_of_mem rm)
  unfold tick
  cases h : next f with
  | none => exact g
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out h
    exact prepare_good out (fun r rm=>(raw_weight f out v g hit K upper r rm).1)

theorem tick_names (f : WeightedFormula) (x : Nat) (h : x∈names (tick f)) : x∈names f := by
  unfold tick at h
  cases e : next f with
  | none => simpa only [e] using h
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out e
    simp only [e] at h
    exact Classical.byContradiction (fun no=>raw_names f out v x hit no (prepare_names out x h))

theorem tick_weight (f : WeightedFormula) (g : Good f) (K : Int) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈tick f,q.2≤K := by
  intro q qm
  unfold tick at qm
  cases e : next f with
  | none => exact upper q (by simpa only [e] using qm)
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out e
    simp only [e] at qm
    obtain ⟨r,rm,eq⟩ := prepare_weight out q qm
    rw [eq]
    exact (raw_weight f out v g hit K upper r rm).2

theorem tick_length (f : WeightedFormula) : (tick f).length≤f.length := by
  unfold tick
  cases h : next f with
  | none => exact le_rfl
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out h
    exact (prepare_length out).trans_eq (raw_length f out v hit)

theorem tick_positions (f : WeightedFormula) : positions (tick f)≤positions f := by
  unfold tick
  cases h : next f with
  | none => exact le_rfl
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out h
    exact (prepare_positions out).trans (Nat.le_of_lt (raw_positions_strict f out v hit))

theorem tick_strict (f : WeightedFormula) (h : next f≠none) : positions (tick f)<positions f := by
  unfold tick
  cases e : next f with
  | none => contradiction
  | some out =>
    obtain ⟨v,_,hit⟩ := next_some f out e
    exact (prepare_positions out).trans_lt (raw_positions_strict f out v hit)

theorem empty_fixed (f : WeightedFormula) (h : positions f=0) : next f=none := by
  have e : names f=[] := List.length_eq_zero_iff.mp h
  simp [next,e]

theorem iterate_fixed (f : WeightedFormula) (i : Nat) (fuel : positions f ≤ i) : next (tick^[i] f)=none := by
  induction i generalizing f with
  | zero => exact empty_fixed f (by omega)
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : next f=none
    · have stable : tick f=f := by simp [tick,h]
      rw [stable]
      have all (j : Nat) : tick^[j] f=f := by
        induction j with
        | zero => rfl
        | succ j ind => rw [Function.iterate_succ_apply',ind,stable]
      rw [all]
      exact h
    · exact ih (tick f) (by have strict := tick_strict f h; omega)

theorem start_positions (f : WeightedFormula) : positions (Closure.start f)≤positions f := by
  unfold Closure.start
  split
  · exact prepare_positions f
  · exact Nat.zero_le _

theorem core_fixed (f : WeightedFormula) : next (core f)=none :=
  iterate_fixed _ _ (start_positions f)

theorem rounds_good (f : WeightedFormula) (i : Nat) : Good (tick^[i] (Closure.start f)) := by
  induction i with
  | zero => exact start_good f
  | succ i ih => simpa only [Function.iterate_succ_apply'] using tick_good _ ih

theorem rounds_names (f : WeightedFormula) (i : Nat) (x : Nat) (h : x∈names (tick^[i] (Closure.start f))) :
    x∈names f := by
  induction i with
  | zero => exact start_names f x h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (tick_names _ x h)

theorem rounds_weight (f : WeightedFormula) (i : Nat) (K : Int) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈tick^[i] (Closure.start f),q.2≤K := by
  induction i with
  | zero => exact start_weight f K upper
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tick_weight _ (rounds_good f i) K ih

theorem rounds_length (f : WeightedFormula) (i : Nat) : (tick^[i] (Closure.start f)).length≤f.length := by
  induction i with
  | zero => exact start_length f
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_length _).trans ih

theorem width_bound (f : WeightedFormula) (i : Nat) (r : WeightedRow) (rm : r∈tick^[i] (Closure.start f)) :
    r.1.length≤positions f := by
  have nd := (rounds_good f i r rm).1
  have sub : r.1.map Prod.fst⊆names f := by
    intro x xm
    obtain ⟨l,lm,e⟩ := List.mem_map.mp xm
    exact rounds_names f i x ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,e⟩⟩)
  simpa only [List.length_map,positions] using nd.length_le_of_subset sub

theorem core_cost (f : WeightedFormula) (ok : valid f=true) (a : Nat→Bool) :
    cost (core f) a=cost f a := by
  have eq (i : Nat) : cost (tick^[i] (Closure.start f)) a=cost (Closure.start f) a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',tick_cost _ (rounds_good f i) a,ih]
  exact (eq _).trans (by simp [Closure.start,ok,prepare_cost])

def solveOpposed (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then Sharing.solveCompacted k (core f) t else none

theorem solve_opposed_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveOpposed k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · have answer : Sharing.solveCompacted k (core f) t=some b := by simpa [solveOpposed,ok] using hit
    exact (Sharing.solve_compacted_exact k _ _ _ answer).trans (exists_congr (fun a=>by rw [core_cost f ok a]))
  · simp [solveOpposed,ok] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev V := encList N
private abbrev O := encOption Ws

attribute [local irreducible] ComputableInPolyTime

theorem next_poly : ComputableInPolyTime next Ws O :=
  findSome_poly names_poly raw_at_poly

theorem tick_poly : ComputableInPolyTime tick Ws Ws := by
  refine (optionElimWithInput (body:=fun (_ : WeightedFormula) out=>prepare out)
    next_poly (id' (encIn:=Ws)) (prepare_poly.comp (snd Ws Ws))).of_enc_eq ?_
  intro f
  cases h : next f <;> simp [tick,h]

private def sourceSize (f : WeightedFormula) : Nat := (Ws f).length+(V (names f)).length

private theorem input_positions (f : WeightedFormula) : positions f ≤ sourceSize f :=
  (length_le_length_encList N (names f)).trans (Nat.le_add_left ..)

private theorem input_rows (f : WeightedFormula) : f.length ≤ sourceSize f :=
  (length_le_length_encList W f).trans (Nat.le_add_right ..)

private theorem input_weight (f : WeightedFormula) : ∀ r∈f,r.2≤((2^sourceSize f:Nat):Int) := by
  intro r rm
  have enc : (I r.2).length ≤ sourceSize f :=
    ((length_le_encPair_right R I r).trans (length_le_encList_of_mem W rm)).trans (Nat.le_add_right ..)
  rw [length_encIntBin] at enc
  have fit : r.2.natAbs<2^sourceSize f := Nat.size_le.mp (by omega)
  have cast : (r.2.natAbs:Int)≤((2^sourceSize f:Nat):Int) := by exact_mod_cast fit.le
  have abs : r.2≤(r.2.natAbs:Int) := by
    by_cases h : 0≤r.2
    · rw [Int.ofNat_natAbs_of_nonneg h]
    · omega
  exact abs.trans cast

private theorem weight_bits (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (Closure.start f)) : (I r.2).length ≤ sourceSize f+2 := by
  have bound := rounds_weight f i _ (input_weight f) r rm
  have nn := (rounds_good f i r rm).2.2
  have fit : r.2.natAbs≤2^sourceSize f := by
    have eq := Int.ofNat_natAbs_of_nonneg nn
    rw [←eq] at bound
    exact_mod_cast bound
  have size := Nat.size_le_size fit
  rw [Nat.size_pow] at size
  rw [length_encIntBin]
  omega

private theorem name_bits (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (Closure.start f)) (l : Lit) (lm : l∈r.1) :
    (L l).length≤2*sourceSize f+2 := by
  have input := rounds_names f i l.1 ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,rfl⟩⟩)
  have length := (length_le_encList_of_mem N input).trans (Nat.le_add_left (V (names f)).length (Ws f).length)
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  unfold sourceSize
  omega

private def rowCap (n : Nat) : Nat := 2*(n*(2*(2*n+2)+1))+1+(n+2)
private def storageCap (n : Nat) : Nat := n*(2*rowCap n+1)

private theorem encoded_row_bound (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (Closure.start f)) : (W r).length≤rowCap (sourceSize f) := by
  have count := (width_bound f i r rm).trans (input_positions f)
  have each := name_bits f i r rm
  have row := (length_encList_le L r.1 each).trans (Nat.mul_le_mul_right _ count)
  change (R r.1).length ≤ sourceSize f*(2*(2*sourceSize f+2)+1) at row
  have weight := weight_bits f i r rm
  rw [length_encPair]
  unfold rowCap
  omega

theorem storage_bound (f : WeightedFormula) (i : Nat) :
    (Ws (tick^[i] (Closure.start f))).length ≤ storageCap (sourceSize f) :=
  (length_encList_le W _ (encoded_row_bound f i)).trans
    (Nat.mul_le_mul_right _ ((rounds_length f i).trans (input_rows f)))

theorem core_poly : ComputableInPolyTime core Ws Ws := by
  let n : PolyBounded (fun f : WeightedFormula=>(Ws f).length) sourceSize :=
    PolyBounded.self.add names_poly.polyBounded_length
  have row : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>rowCap (sourceSize f)) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul n).add (.const 2))).add (.const 1)))).add
      (.const 1)).add (n.add (.const 2))
  have cap : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>storageCap (sourceSize f)) :=
    n.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (step:=fun (_ : WeightedFormula) g=>tick g)
    (id' (encIn:=Ws)) ((length_list N).comp names_poly) Closure.start_poly (tick_poly.comp (snd Ws Ws))
    cap (fun f i _=>storage_bound f i)

theorem solve_opposed_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solveOpposed k p.1 p.2)
    (encPair Ws I) (encOption B) := by
  let f := fst Ws I
  let t := snd Ws I
  exact (valid_poly.comp f).ite ((Sharing.solve_compacted_poly k).comp ((core_poly.comp f).prod t)) (const none)

#print axioms next_none_iff
#print axioms tick_cost
#print axioms tick_strict
#print axioms core_fixed
#print axioms core_cost
#print axioms core_poly
#print axioms solve_opposed_exact
#print axioms solve_opposed_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

