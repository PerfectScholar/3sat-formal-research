import ModThreeCoordinateMasksSolve

/-! Realize an arbitrary table of affine coordinate readings by giving
each reading its own leading pivot in the raw system. -/
namespace CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift

open Signatures (Trace trace normal signature signature_exact)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
  (basis basis_width basis_value)

set_option maxHeartbeats 6100000
set_option maxRecDepth 22000

def pad (k : Nat) (r : Row) : Row := ⟨List.replicate k 0 ++ r.coeffs,r.rhs⟩

private def head (x : F) (r : Row) : Row := ⟨x :: r.coeffs,r.rhs⟩

private def zeroRow (n : Nat) : Row := ⟨List.replicate n 0,0⟩

def rawRow (m : Nat) (p : Row × Nat) : Row :=
  ⟨List.replicate p.2 0 ++ (1 :: List.replicate (m - p.2 - 1) 0) ++ p.1.coeffs.map Neg.neg,-p.1.rhs⟩

def rawRows (rs : System) : System := rs.zipIdx.map (rawRow rs.length)

def input (n : Nat) (rs : System) : Input := ⟨rs.length+n,rawRows rs⟩

def prepared (n : Nat) (rs : System) : System :=
  rs.map (pad rs.length) ++ (List.range n).map (fun i => pad rs.length (basis n i))

private def firstRow (m : Nat) (r : Row) : Row :=
  ⟨1 :: (List.replicate m 0 ++ r.coeffs.map Neg.neg),-r.rhs⟩

private theorem pad_succ (k : Nat) (r : Row) : pad (k+1) r = head 0 (pad k r) := by
  simp [pad,head,List.replicate_succ]

private theorem pad_zero (r : Row) : pad 0 r = r := by cases r; rfl

private theorem raw_cons (r : Row) (rs : System) :
    rawRows (r :: rs) = firstRow rs.length r :: (rawRows rs).map (head 0) := by
  simp [rawRows,List.zipIdx_cons,List.zipIdx_succ,List.map_map,Function.comp_def,rawRow,firstRow,head,
    List.replicate_succ]

theorem raw_width {n : Nat} {rs : System} (w : Width n rs) : Width (rs.length+n) (rawRows rs) := by
  induction rs with
  | nil => simp [rawRows,Width]
  | cons r rs ih =>
    rw [raw_cons]
    intro e he
    rcases List.mem_cons.mp he with rfl | other
    · simp [firstRow,w r List.mem_cons_self,Nat.add_assoc,Nat.add_comm]
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp other
      have len := ih (fun y hy => w y (List.mem_cons_of_mem _ hy)) z hz
      simp [head,len,Nat.add_assoc,Nat.add_comm]

private theorem map_zip_left (xs ys : List F) (same : xs.length = ys.length) :
    ((xs.zip ys).map (combine 1 0)) = xs := by
  rw [show combine 1 0 = Prod.fst from by funext p; simp [combine],List.map_fst_zip same.le]

private theorem clear_zero_lead (p e : Row) (same : p.coeffs.length = e.coeffs.length)
    (unit : lead p = 1) (zero : lead e = 0) : clear p e = drop e := by
  have tail : e.coeffs.tail.length = p.coeffs.tail.length := by simp [same]
  simp [clear,drop,unit,zero,map_zip_left _ _ tail,combine]

private theorem sub_zero_lead (p e : Row) (same : p.coeffs.length = e.coeffs.length)
    (zero : lead e = 0) : substitute p e = drop e := by
  have tail : e.coeffs.tail.length = p.coeffs.tail.length := by simp [same]
  simp [substitute,drop,zero,map_zip_left _ _ tail,combine]

private theorem clear_self_unit (p : Row) (unit : lead p = 1) :
    clear p p = zeroRow p.coeffs.tail.length := by
  have all (l : List F) : (l.zip l).map (combine 1 1) = List.replicate l.length 0 := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [List.zip_cons_cons,List.replicate_succ,ih,combine]
  simp [clear,unit,all,zeroRow,combine]

private theorem trace_zero (n k : Nat) (sys : System) :
    trace n (zeroRow k :: sys) = trace n sys := by
  induction n generalizing k sys with
  | zero => rfl
  | succ n ih =>
    have leadZero : lead (zeroRow k) = 0 := by cases k <;> rfl
    have find : pivotOf (zeroRow k :: sys) = pivotOf sys := by
      unfold pivotOf
      simp [leadZero]
    change pivotOf (zeroRow k :: sys) :: trace n (step (zeroRow k :: sys)) =
      pivotOf sys :: trace n (step sys)
    rw [find]
    apply congrArg (pivotOf sys :: ·)
    unfold pivotOf at find
    simp only [step,find]
    cases sys.find? (fun e => lead e != 0) with
    | none =>
      change trace n (drop (zeroRow k) :: sys.map drop) = trace n (sys.map drop)
      have zeroDrop : drop (zeroRow k) = zeroRow (k-1) := by cases k <;> rfl
      rw [zeroDrop,ih]
    | some p =>
      change trace n (clear p (zeroRow k) :: sys.map (clear p)) = trace n (sys.map (clear p))
      have cleared : clear p (zeroRow k) = zeroRow (min (k-1) p.coeffs.tail.length) := by
        have all (z : Nat) (cs : List F) :
            (((List.replicate z 0).zip cs).map (combine (lead p) 0)) =
              List.replicate (min z cs.length) 0 := by
          induction z generalizing cs with
          | zero => rfl
          | succ z ih =>
            cases cs with
            | nil => simp
            | cons c cs =>
              rw [List.length_cons,show min (z+1) (cs.length+1) = min z cs.length+1 by omega]
              simp [List.replicate_succ,List.zip_cons_cons,ih,combine]
        have tail : (List.replicate k (0 : F)).tail = List.replicate (k-1) 0 := by cases k <;> rfl
        unfold clear
        rw [leadZero]
        simpa [zeroRow,tail,combine] using all (k-1) p.coeffs.tail
      rw [cleared,ih]

private theorem raw_firstP (r : Row) (rs : System) : pivotOf (rawRows (r :: rs)) = some (firstRow rs.length r) := by
  rw [raw_cons]
  have unit : lead (firstRow rs.length r) != 0 := by
    change ((1 : F) != 0) = true
    decide
  simp [pivotOf,unit]

private theorem raw_step {n : Nat} {r : Row} {rs : System} (w : Width n (r :: rs)) :
    step (rawRows (r :: rs)) = zeroRow (rs.length+n) :: rawRows rs := by
  have pLen : (firstRow rs.length r).coeffs.length = rs.length+n+1 := by
    simp [firstRow,w r List.mem_cons_self,Nat.add_assoc,Nat.add_comm]
  have pLead : lead (firstRow rs.length r) = 1 := rfl
  have found := raw_firstP r rs
  unfold pivotOf at found
  rw [step,found]
  change (rawRows (r :: rs)).map (clear (firstRow rs.length r)) = _
  rw [raw_cons,List.map_cons,clear_self_unit _ pLead]
  have tailLen : (firstRow rs.length r).coeffs.tail.length = rs.length+n := by
    simp [List.length_tail,pLen]
  rw [tailLen]
  congr 1
  rw [List.map_map]
  trans (rawRows rs).map id
  · apply List.map_congr_left
    intro e used
    have tail : Width n rs := fun z hz => w z (List.mem_cons_of_mem _ hz)
    have len : e.coeffs.length = rs.length+n := raw_width tail e used
    exact clear_zero_lead (firstRow rs.length r) (head 0 e) (by simp [head,len,pLen]) pLead (by rfl)
  · exact List.map_id _

theorem raw_trace_cons {n : Nat} {r : Row} {rs : System} (w : Width n (r :: rs)) :
    trace ((r :: rs).length+n) (rawRows (r :: rs)) =
      some (firstRow rs.length r) :: trace (rs.length+n) (rawRows rs) := by
  rw [show (r :: rs).length+n = (rs.length+n)+1 by simp; omega]
  rw [trace,raw_firstP,raw_step w,trace_zero]

private theorem normal_empty {n : Nat} {e : Row} (w : e.coeffs.length = n) :
    normal (trace n []) e = e := by
  induction n generalizing e with
  | zero =>
    obtain ⟨cs,b⟩ := e
    have nil : cs = [] := List.eq_nil_of_length_eq_zero w
    subst cs
    rfl
  | succ n ih =>
    obtain ⟨cs,b⟩ := e
    cases cs with
    | nil => simp at w
    | cons c cs =>
      have len : cs.length = n := by simpa using w
      have tail := ih (e := ⟨cs,b⟩) len
      change (⟨c :: (normal (trace n []) ⟨cs,b⟩).coeffs,(normal (trace n []) ⟨cs,b⟩).rhs⟩ : Row) = _
      rw [tail]

theorem normal_free {n : Nat} {rs : System} {r : Row} (w : Width n rs) (len : r.coeffs.length = n) :
    normal (trace (rs.length+n) (rawRows rs)) (pad rs.length r) = pad rs.length r := by
  induction rs with
  | nil => simpa [rawRows,pad_zero] using normal_empty len
  | cons p rs ih =>
    rw [raw_trace_cons w,List.length_cons,pad_succ]
    have tail : Width n rs := fun e used => w e (List.mem_cons_of_mem _ used)
    have drop_eq : substitute (firstRow rs.length p) (head 0 (pad rs.length r)) = pad rs.length r :=
      sub_zero_lead _ _ (by simp [firstRow,head,pad,w p List.mem_cons_self,len]) rfl
    change head 0 (normal (trace (rs.length+n) (rawRows rs))
      (substitute (firstRow rs.length p) (head 0 (pad rs.length r)))) = _
    rw [drop_eq,ih tail]

private theorem basis_zero (n : Nat) : basis (n+1) 0 = head 1 (zeroRow n) := by
  simp [basis,head,zeroRow,List.range_succ_eq_map,List.map_map,Function.comp_def]

private theorem basis_succ (n i : Nat) : basis (n+1) (i+1) = head 0 (basis n i) := by
  simp [basis,head,List.range_succ_eq_map,List.map_map,Function.comp_def]

private theorem substitute_first {r : Row} {m n : Nat} (w : r.coeffs.length = n) :
    substitute (firstRow m r) (head 1 (zeroRow (m+n))) = pad m r := by
  have zs (cs : List F) : ((List.replicate cs.length 0).zip cs).map (combine 1 1) = cs.map Neg.neg := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [List.replicate_succ,List.zip_cons_cons,ih,combine]
  have len : (List.replicate m (0 : F) ++ r.coeffs.map Neg.neg).length = m+n := by simp [w]
  have rew := zs (List.replicate m (0 : F) ++ r.coeffs.map Neg.neg)
  rw [len] at rew
  simp only [substitute,head,zeroRow,firstRow,lead,List.headD_cons,div_self (by decide : (1 : F) ≠ 0),
    List.tail_cons,rew,List.map_append,List.map_replicate,neg_zero,List.map_map,Function.comp_def,
    neg_neg,List.map_id',combine,one_mul,zero_sub,pad]

theorem prepares {n : Nat} {rs : System} (w : Width n rs) :
    coordinates (input n rs).width (trace (input n rs).width (input n rs).rows) = prepared n rs := by
  induction rs with
  | nil =>
    have each (i : Nat) : signature (trace n []) (basis n i) = basis n i :=
      (signature_exact ..).trans (normal_empty (basis_width ..))
    simp [input,rawRows,coordinates,prepared,pad_zero,each]
  | cons r rs ih =>
    have tail : Width n rs := fun e used => w e (List.mem_cons_of_mem _ used)
    have hrec := ih tail
    let t := trace (rs.length+n) (rawRows rs)
    let p := firstRow rs.length r
    have height : (r :: rs).length+n = (rs.length+n)+1 := by simp; omega
    have first : signature (some p :: t) (basis ((rs.length+n)+1) 0) = pad ((r :: rs).length) r := by
      rw [signature_exact,basis_zero]
      change head 0 (normal t (substitute p (head 1 (zeroRow (rs.length+n))))) = _
      rw [substitute_first (w r List.mem_cons_self),normal_free tail (w r List.mem_cons_self),
        List.length_cons,pad_succ]
    have later (i : Nat) : signature (some p :: t) (basis ((rs.length+n)+1) (i+1)) =
        head 0 (signature t (basis (rs.length+n) i)) := by
      rw [signature_exact,basis_succ,signature_exact]
      have same : p.coeffs.length = (head 0 (basis (rs.length+n) i)).coeffs.length := by
        simp [p,firstRow,head,basis_width,w r List.mem_cons_self,Nat.add_assoc,Nat.add_comm]
      change head 0 (normal t (substitute p (head 0 (basis (rs.length+n) i)))) = _
      rw [sub_zero_lead _ _ same rfl]
      rfl
    change coordinates ((r :: rs).length+n) (trace ((r :: rs).length+n) (rawRows (r :: rs))) = _
    rw [raw_trace_cons w,height,coordinates,List.range_succ_eq_map,List.map_cons,first]
    have next :
        ((List.range (rs.length+n)).map Nat.succ).map (fun i => signature (some p :: t) (basis (rs.length+n+1) i)) =
          (coordinates (rs.length+n) t).map (head 0) := by
      simp only [coordinates,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro i _
      exact later i
    rw [next]
    change pad (r :: rs).length r :: (coordinates (rs.length+n) t).map (head 0) = _
    change coordinates (rs.length+n) t = _ at hrec
    rw [hrec]
    simp [prepared,List.map_map,Function.comp_def,pad_succ]

private theorem zeroRow_holds (n : Nat) (a : List F) : dot (zeroRow n).coeffs a = 0 := by
  change dot (List.replicate n 0) a = 0
  induction n generalizing a with
  | zero => rfl
  | succ n ih => cases a <;> simp [List.replicate_succ,dot,ih]

theorem input_feasible {n : Nat} {rs : System} (w : Width n rs) : Satisfiable (input n rs).width (input n rs).rows := by
  induction rs with
  | nil => exact ⟨List.replicate n 0,by simp [input],by simp [input,rawRows,Holds]⟩
  | cons r rs ih =>
    have tail : Width n rs := fun e used => w e (List.mem_cons_of_mem _ used)
    obtain ⟨a,len,model⟩ := ih tail
    have stepWidth : Width ((rs.length+n)+1) (rawRows (r::rs)) := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using raw_width w
    change Satisfiable ((r::rs).length+n) (rawRows (r::rs))
    rw [show (r :: rs).length+n = (rs.length+n)+1 by simp; omega]
    apply (step_exact stepWidth).mp
    rw [raw_step w]
    refine ⟨a,len,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact zeroRow_holds _ _
    · exact model e old

theorem input_prepares {n : Nat} {rs : System} (w : Width n rs) :
    Signatures.prepare (input n rs) = some (trace (input n rs).width (input n rs).rows) := by
  have width : Width (input n rs).width (input n rs).rows := raw_width w
  have ok : ModThreeDense.decide (input n rs) = true :=
    (ModThreeDense.decide_exact _).mpr ⟨width,input_feasible w⟩
  rw [Signatures.prepare_exact _ width,ok]
  rfl

theorem normalize_exact {n : Nat} {rs : System} (w : Width n rs) :
    (Signatures.prepare (input n rs)).map (coordinates (input n rs).width) = some (prepared n rs) := by
  rw [input_prepares w,Option.map_some,prepares w]

theorem value_pad (k : Nat) (r : Row) (a : List F) :
    value (pad k r) a = value r (a.drop k) := by
  induction k generalizing a with
  | zero => rw [pad_zero,List.drop_zero]
  | succ k ih =>
    cases a with
    | nil => cases r with | mk cs rhs => cases cs <;> rfl
    | cons b a =>
      have first : lead (head 0 (pad k r)) = 0 := rfl
      rw [pad_succ,value_cons,first,zero_mul,zero_add]
      exact ih a

theorem boolean_input_exact {n : Nat} {rs : System} (w : Width n rs) :
    BooleanSat (input n rs) ↔ ∃ a : List F,a.length = n ∧ (∀ x ∈ a,x ≠ 2) ∧
      ∀ r ∈ rs,value r a ≠ 2 := by
  rw [← coordinateValues_exact (raw_width w) (input_feasible w),prepares w]
  let m := rs.length
  have table (a : List F) (ha : a.length = n) :
      (∀ i ∈ List.range n,value (basis n i) a ≠ 2) ↔ ∀ x ∈ a,x ≠ 2 := by
    constructor
    · intro yes x used
      obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp used
      have read := yes i (List.mem_range.mpr (ha ▸ inside))
      rw [← ha,basis_value a i inside] at read
      exact read
    · intro allowed i hi
      have inside : i < a.length := ha.symm ▸ List.mem_range.mp hi
      rw [← ha,basis_value a i inside]
      exact allowed _ (List.getElem_mem _)
  have check (a : List F) (ha : a.length = m+n) :
      (∀ r ∈ prepared n rs,value r a ≠ 2) ↔
        (∀ x ∈ a.drop m,x ≠ 2) ∧ ∀ r ∈ rs,value r (a.drop m) ≠ 2 := by
    have tail : (a.drop m).length = n := by simp [ha]
    simp only [prepared,List.forall_mem_append,List.forall_mem_map,value_pad]
    exact and_comm.trans (and_congr (table _ tail) Iff.rfl)
  constructor
  · rintro ⟨a,len,good⟩
    exact ⟨a.drop m,by simp [len,input,m],(check a len).mp good⟩
  · rintro ⟨a,len,bits,good⟩
    let extended := List.replicate m (0 : F) ++ a
    have size : extended.length = m+n := by simp [extended,len]
    have back : extended.drop m = a := by simp [extended]
    exact ⟨extended,size,(check extended size).mpr (by rw [back]; exact ⟨bits,good⟩)⟩

end CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift
