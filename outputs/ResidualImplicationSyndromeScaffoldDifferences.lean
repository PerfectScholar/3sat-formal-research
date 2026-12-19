import ModThreeSignatures
import ResidualImplicationSyndromeScaffoldCountingNative

/-! Equal free coefficient words expose fixed offsets between Boolean coordinates. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences

open Cslib.Logic.PL Cslib.Complexity
open ModThreeDense (F)
open ModThreeDense.Signatures (Trace signature)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Barrier (Triple)

set_option maxHeartbeats 1760000
set_option maxRecDepth 14500

abbrev Entry := Nat × ModThreeDense.Row

def basis (n i : Nat) : ModThreeDense.Row :=
  ⟨(List.range n).map (fun j => if j = i then 1 else 0),0⟩

theorem basis_width (n i : Nat) : (basis n i).coeffs.length = n := by simp [basis]

private theorem dot_zeros (n : Nat) (a : List F) :
    ModThreeDense.dot (List.replicate n 0) a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => cases a <;> simp [List.replicate_succ,ModThreeDense.dot,ih]

theorem basis_value (a : List F) (i : Nat) (hi : i < a.length) :
    ModThreeDense.value (basis a.length i) a = a[i] := by
  induction a generalizing i with
  | nil => simp at hi
  | cons v body ih =>
    cases i with
    | zero =>
      simp [basis,ModThreeDense.value,List.range_succ_eq_map,List.map_map,Function.comp_def,
        ModThreeDense.dot,dot_zeros]
    | succ i =>
      have fits : i < body.length := Nat.lt_of_succ_lt_succ hi
      simpa [basis,ModThreeDense.value,List.range_succ_eq_map,List.map_map,Function.comp_def,
        ModThreeDense.dot] using ih i fits

def entries (cs : List Nat) (ps : Trace) : List Entry :=
  cs.zipIdx.map fun p => (p.1,signature ps (basis cs.length p.2))

def offset (x y : Entry) : F := y.2.rhs - x.2.rhs

def report (x y : Entry) : Clause Nat :=
  let d := offset x y
  if x.2.coeffs == y.2.coeffs && d != 0 then [(x.1,d == 1),(y.1,d == 2)] else []

def units (bank : List Entry) : Clause Nat :=
  (bank.flatMap fun x => bank.flatMap (report x)).dedup

def learn (f : CNF Nat) : Option (Clause Nat) :=
  let ts := recover f
  (ModThreeDense.Signatures.prepare (compile ts)).map fun ps => units (entries (columns ts) ps)

private theorem compile_width (ts : List Triple) :
    ModThreeDense.Width (compile ts).width (compile ts).rows := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  exact List.length_map _

theorem learn_none {f : CNF Nat} (hit : learn f = none) : ¬ f.Satisfiable := by
  have no : compatible (recover f) = false := by
    cases h : compatible (recover f)
    · rfl
    · change ModThreeDense.decide (compile (recover f)) = true at h
      simp [learn,ModThreeDense.Signatures.prepare_exact _ (compile_width _),h] at hit
  exact reject_sound (by simp [reject,no])

private theorem boolean_pair : ∀ x y : Bool, ∀ d : F,
    d ≠ 0 → fromBool x - fromBool y = d → x = (d == 1) ∧ y = (d == 2) := by
  decide +kernel

theorem report_sound {ts : List Triple} {a : Nat → Bool} (model : Models ts (fromBool ∘ a))
    {x y : Entry}
    (hx : x ∈ entries (columns ts) (ModThreeDense.Signatures.trace (compile ts).width (compile ts).rows))
    (hy : y ∈ entries (columns ts) (ModThreeDense.Signatures.trace (compile ts).width (compile ts).rows))
    {l : Literal Nat} (used : l ∈ report x y) : a l.1 = l.2 := by
  let cs := columns ts
  let q := compile ts
  let ps := ModThreeDense.Signatures.trace q.width q.rows
  let values := cs.map (fromBool ∘ a)
  have len : values.length = q.width := List.length_map _
  have holds : ModThreeDense.Holds q.rows values := (holds_compile ts _).mpr model
  obtain ⟨⟨vx,i⟩,whereX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨vy,j⟩,whereY,rfl⟩ := List.mem_map.mp hy
  have atX := List.mem_zipIdx_iff_getElem?.mp whereX
  have atY := List.mem_zipIdx_iff_getElem?.mp whereY
  obtain ⟨ii,xi⟩ := List.getElem?_eq_some_iff.mp atX
  obtain ⟨jj,yj⟩ := List.getElem?_eq_some_iff.mp atY
  change i < cs.length at ii
  change j < cs.length at jj
  change cs[i] = vx at xi
  change cs[j] = vy at yj
  have vi : ModThreeDense.value (basis cs.length i) values = fromBool (a vx) := by
    have hi : i < values.length := by simpa [values] using ii
    simpa [values,List.getElem_map,xi] using basis_value values i hi
  have vj : ModThreeDense.value (basis cs.length j) values = fromBool (a vy) := by
    have hj : j < values.length := by simpa [values] using jj
    simpa [values,List.getElem_map,yj] using basis_value values j hj
  let u := (vx,signature ps (basis cs.length i))
  let v := (vy,signature ps (basis cs.length j))
  change l ∈ report u v at used
  by_cases accepted : (u.2.coeffs == v.2.coeffs && offset u v != 0) = true
  · have ⟨words,nonzero⟩ : u.2.coeffs = v.2.coeffs ∧ offset u v ≠ 0 := by simpa using accepted
    have feasible : ModThreeDense.Satisfiable q.width q.rows := ⟨values,len,holds⟩
    have forced := (ModThreeDense.Signatures.difference_exact (compile_width ts) feasible
      (basis_width _ _) (basis_width _ _) (offset u v)).mpr ⟨words,rfl⟩ values len holds
    change ModThreeDense.value (basis cs.length i) values -
      ModThreeDense.value (basis cs.length j) values = offset u v at forced
    rw [vi,vj] at forced
    have pins := boolean_pair _ _ _ nonzero forced
    rcases (show l = (vx,offset u v == 1) ∨ l = (vy,offset u v == 2) by
      simpa [report,accepted,u,v] using used) with rfl | rfl
    · exact pins.1
    · exact pins.2
  · simp [report,accepted] at used

theorem learn_sound {f : CNF Nat} {pins : Clause Nat} (hit : learn f = some pins)
    {a : Nat → Bool} (model : f.eval a = true) :
    LeafMessages.Pins pins a := by
  let ts := recover f
  have mixed : Models ts (fromBool ∘ a) := recover_sound model
  have h : compatible ts = true := (compatible_exact ts).mpr ⟨_,mixed⟩
  have prepared : ModThreeDense.Signatures.prepare (compile ts) =
      some (ModThreeDense.Signatures.trace (compile ts).width (compile ts).rows) := by
    change ModThreeDense.decide (compile ts) = true at h
    simp [ModThreeDense.Signatures.prepare_exact _ (compile_width ts),h]
  have eq : units (entries (columns ts)
      (ModThreeDense.Signatures.trace (compile ts).width (compile ts).rows)) = pins := by
    simpa [learn,ts,prepared] using hit
  subst pins
  intro l hl
  obtain ⟨x,hx,inner⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hl)
  obtain ⟨y,hy,inReport⟩ := List.mem_flatMap.mp inner
  exact report_sound mixed hx hy inReport

def clash (pins : Clause Nat) : Bool := pins.any fun l => pins.contains l.negate

theorem clash_sound {pins : Clause Nat} (dead : clash pins = true) (a : Nat → Bool) :
    ¬ LeafMessages.Pins pins a := by
  intro valid
  obtain ⟨l,hl,opposite⟩ := List.any_eq_true.mp dead
  have on := valid l hl
  have off := valid l.negate (List.contains_iff_mem.mp opposite)
  rcases l with ⟨v,bit⟩
  change a v = bit at on
  change a v = !bit at off
  cases bit <;> simp_all

private theorem opposite_bits : ∀ d e : F, d ≠ 0 → e ≠ 0 → d ≠ e →
    Bool.not (d == 1) = (e == 1) := by decide +kernel

theorem three_offsets_clash {bank : List Entry} {x y z : Entry}
    (hx : x ∈ bank) (hy : y ∈ bank) (hz : z ∈ bank)
    (xy : x.2.coeffs = y.2.coeffs) (xz : x.2.coeffs = z.2.coeffs)
    (dy : offset x y ≠ 0) (dz : offset x z ≠ 0)
    (different : y.2.rhs ≠ z.2.rhs) :
    clash (units bank) = true := by
  have included {q : Entry} (hq : q ∈ bank) (same : x.2.coeffs = q.2.coeffs) (nz : offset x q ≠ 0) :
      (x.1,offset x q == 1) ∈ units bank := by
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨q,hq,by simp [report,same,nz]⟩⟩
  have offsets : offset x y ≠ offset x z := by
    intro eq
    apply different
    have h : y.2.rhs - x.2.rhs = z.2.rhs - x.2.rhs := eq
    linear_combination h
  let l : Literal Nat := (x.1,offset x y == 1)
  have opposite : l.negate = (x.1,offset x z == 1) :=
    Prod.ext rfl (opposite_bits _ _ dy dz offsets)
  apply List.any_eq_true.mpr
  refine ⟨l,included hy xy dy,List.contains_iff_mem.mpr ?_⟩
  rw [opposite]
  exact included hz xz dz

theorem augment_exact {f : CNF Nat} {pins : Clause Nat} (hit : learn f = some pins) :
    (f ++ ProjectedPins.units pins).Satisfiable ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact]
  exact ⟨And.left,fun h => ⟨h,learn_sound hit h⟩⟩

def finish (k cap : Nat) (f : CNF Nat) (pins : Clause Nat) : Option Bool :=
  if clash pins then some false
  else if pins.isEmpty then Periods.decideCNF k cap f
  else (Periods.decideCNF k cap (f ++ ProjectedPins.units pins)).orElse fun _ =>
    Periods.decideCNF k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (learn f).elim (some false) (finish k cap f)

theorem finish_exact {k cap : Nat} {f : CNF Nat} {pins : Clause Nat} {b : Bool}
    (known : learn f = some pins) (hit : finish k cap f pins = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases dead : clash pins = true
  · have bit : false = b := by simpa [finish,dead] using hit
    subst b
    exact iff_of_false Bool.false_ne_true fun ⟨a,model⟩ => clash_sound dead a (learn_sound known model)
  · by_cases empty : pins.isEmpty = true
    · exact Periods.decideCNF_exact (by simpa [finish,dead,empty] using hit)
    · cases next : Periods.decideCNF k cap (f ++ ProjectedPins.units pins) with
      | none => exact Periods.decideCNF_exact (by simpa [finish,dead,empty,next] using hit)
      | some c =>
        have same : c = b := by simpa [finish,dead,empty,next] using hit
        subst b
        exact (Periods.decideCNF_exact next).trans (augment_exact known)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : learn f with
  | none =>
    have bit : false = b := by simpa [decideCNF,h] using hit
    subst b
    exact iff_of_false Bool.false_ne_true (learn_none h)
  | some pins => exact finish_exact h (by simpa [decideCNF,h] using hit)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Counting.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases info : learn f with
  | none =>
    have bit : b = false := Bool.eq_false_iff.mpr fun truth =>
      learn_none info ((Counting.decideCNF_exact old).mp truth)
    simp [decideCNF,info,bit]
  | some pins =>
    have passes : reject f = false := by
      cases h : reject f
      · rfl
      · have no : compatible (recover f) = false := by simpa [reject] using h
        change ModThreeDense.decide (compile (recover f)) = false at no
        simp [learn,ModThreeDense.Signatures.prepare_exact _ (compile_width _),no] at info
    have oldAnswer : Periods.decideCNF k cap f = some b := by simpa [Counting.decideCNF,passes] using old
    by_cases dead : clash pins = true
    · have bit : b = false := Bool.eq_false_iff.mpr fun yes => by
        obtain ⟨a,model⟩ := (Counting.decideCNF_exact old).mp yes
        exact clash_sound dead a (learn_sound info model)
      simp [decideCNF,info,finish,dead,bit]
    · by_cases empty : pins.isEmpty = true
      · simp [decideCNF,info,finish,dead,empty,oldAnswer]
      · cases next : Periods.decideCNF k cap (f ++ ProjectedPins.units pins) with
        | none => simp [decideCNF,info,finish,dead,empty,next,oldAnswer]
        | some c =>
          have equal : c = b := Bool.eq_iff_iff.mpr
            (((Periods.decideCNF_exact next).trans (augment_exact info)).trans
              (Counting.decideCNF_exact old).symm)
          simp [decideCNF,info,finish,dead,empty,next,equal]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
