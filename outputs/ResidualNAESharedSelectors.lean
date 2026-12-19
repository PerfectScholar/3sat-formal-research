import ResidualNAEGlobalCut

/-! One selector per signed literal pair, shared by all uncovered ternary rows using that pair. -/
namespace CanonicalResidual.NAE.SharedSelectors

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth

abbrev Lit := Literal Nat
abbrev Key := Lit × Lit

def lift (l : Lit) : Lit := (2*l.1,l.2)
def anchor : Lit := (1,true)
def placeholder : Lit := (0,false)

def code (l : Lit) : Nat := 2*l.1 + if l.2 then 1 else 0

def key (l m : Lit) : Key := if code l ≤ code m then (l,m) else (m,l)

theorem code_injective : Function.Injective code := by
  rintro ⟨x,b⟩ ⟨y,c⟩ same
  cases b <;> cases c <;> simp [code] at same ⊢ <;> omega

theorem key_comm (l m : Lit) : key l m = key m l := by
  by_cases equal : code l = code m
  · have same := code_injective equal
    simp [same]
  · rcases lt_or_gt_of_ne equal with before | after
    · simp [key,before.le,not_le_of_gt before]
    · simp [key,after.le,not_le_of_gt after]

def keyOf (r : Clause Nat) : Key := key (r.getD 0 placeholder) (r.getD 1 placeholder)

def paired (f : CNF Nat) (r : Clause Nat) : Bool :=
  AffineCertificate.covers f (GlobalCut.opposite r)

def needsGate (f : CNF Nat) (r : Clause Nat) : Bool :=
  decide (r.length = 3) && !(paired f r)

def keys (f : CNF Nat) : List Key := ((f.filter (needsGate f)).map keyOf).dedup

def gateName (ks : List Key) (p : Key) : Nat := 2 * ks.idxOf p + 3

def gateRow (ks : List Key) (p : Key) : Clause Nat :=
  [lift p.1,lift p.2,(gateName ks p,true)]

def slot (r : Clause Nat) (n : Nat) : Lit := (r.map lift).getD n anchor

def payload (f : CNF Nat) (ks : List Key) (r : Clause Nat) : Clause Nat :=
  if r.length = 3 then
    if paired f r then [slot r 0,slot r 1,slot r 2]
    else [(gateName ks (keyOf r),false),slot r 2,anchor]
  else [slot r 0,slot r 1,anchor]

private theorem payload_unpaired {f : CNF Nat} {ks : List Key} {x y z : Lit}
    (cover : paired f [x,y,z] = false) :
    payload f ks [x,y,z] = [(gateName ks (key x y),false),lift z,anchor] := by
  simp [payload,cover,slot,keyOf,List.getD]

private theorem payload_paired {f : CNF Nat} {ks : List Key} {x y z : Lit}
    (cover : paired f [x,y,z] = true) :
    payload f ks [x,y,z] = [lift x,lift y,lift z] := by
  simp [payload,cover,slot,List.getD]

def raw (f : CNF Nat) : CNF Nat :=
  let ks := keys f
  ks.map (gateRow ks) ++ f.map (payload f ks)

def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

def compile (f : CNF Nat) : CNF Nat :=
  if widthCheck f then raw f else [[anchor,anchor,anchor]]

theorem row_count (f : CNF Nat) : (raw f).length = f.length + (keys f).length := by
  simp [raw,Nat.add_comm]

theorem selector_count (f : CNF Nat) : (keys f).length ≤ (f.filter (needsGate f)).length := by
  unfold keys
  exact (List.dedup_sublist _).length_le.trans (by simp)

theorem gate_index_bound {ks : List Key} {p : Key} (used : p ∈ ks) :
    gateName ks p < 2*ks.length + 3 := by
  have index := List.idxOf_lt_length_of_mem used
  unfold gateName
  omega

theorem key_present {f : CNF Nat} {r : Clause Nat} (used : r ∈ f)
    (three : r.length = 3) (no : paired f r = false) : keyOf r ∈ keys f :=
  List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,by simp [needsGate,three,no]⟩))

theorem compile_width (f : CNF Nat) : ∀ r ∈ compile f, r.length = 3 := by
  intro r used
  unfold compile at used
  split at used
  · rcases List.mem_append.mp used with g | p
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
      unfold payload
      split
      · split <;> rfl
      · rfl
  · obtain rfl := List.mem_singleton.mp used
    rfl

def MixedRow (a : Nat → Bool) (r : Clause Nat) : Prop :=
  r.eval a = true ∧ r.eval (fun v => !a v) = true

instance (a : Nat → Bool) (r : Clause Nat) : Decidable (MixedRow a r) := by
  unfold MixedRow
  infer_instance

theorem all_mixed {a : Nat → Bool} {f : CNF Nat} :
    f.evalNAE a = true ↔ ∀ r ∈ f, MixedRow a r := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
  exact ⟨fun h r hr => ⟨h.1 r hr,h.2 r hr⟩,fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩⟩

def threeMixed (x y z : Bool) : Bool := (x || y || z) && (!x || !y || !z)

theorem mixed_three (a : Nat → Bool) (x y z : Lit) :
    MixedRow a [x,y,z] ↔ threeMixed (x.eval a) (y.eval a) (z.eval a) = true := by
  simp only [MixedRow,threeMixed,Clause.eval_cons,Literal.eval_complement,
    show Clause.eval a ([] : Clause Nat) = false from rfl,
    show Clause.eval (fun v => !a v) ([] : Clause Nat) = false from rfl,
    Bool.or_false,Bool.and_eq_true,Bool.or_assoc]

private theorem three_comm (x y z : Bool) :
    threeMixed x y z = threeMixed y x z := by
  simp only [threeMixed,Bool.or_comm x y,Bool.or_comm (!x) (!y)]

private theorem key_or (a : Nat → Bool) (l m : Lit) :
    ((key l m).1.eval a || (key l m).2.eval a) = (l.eval a || m.eval a) := by
  unfold key
  split <;> simp [Bool.or_comm]

private theorem key_flag (a : Nat → Bool) (l m : Lit) (w : Bool) :
    threeMixed ((key l m).1.eval a) ((key l m).2.eval a) w =
      threeMixed (l.eval a) (m.eval a) w := by
  unfold key
  split
  · rfl
  · exact three_comm _ _ _

private theorem encode_gate (x y : Bool) : threeMixed x y (!(x || y)) = true := by
  cases x <;> cases y <;> rfl

private theorem unpaired_value (x y z : Bool) : threeMixed (x || y) z false = (x || y || z) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem paired_entails (x y z w : Bool)
    (first : threeMixed x y w = true) (last : threeMixed (!w) z false = true) :
    (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all [threeMixed]

def lower (a : Nat → Bool) (v : Nat) : Bool := a (2*v)

private theorem eval_lift (a : Nat → Bool) (l : Lit) : (lift l).eval a = l.eval (lower a) := rfl

private theorem opposite_eval (a : Nat → Bool) (r : Clause Nat) :
    (GlobalCut.opposite r).eval a = r.eval (fun v => !a v) := by
  induction r with
  | nil => rfl
  | cons l rs ih =>
    simp only [GlobalCut.opposite,List.map_cons,Clause.eval_cons,Literal.eval_complement] at ih ⊢
    rw [ih]
    obtain ⟨v,b⟩ := l
    cases b <;> cases bit : a v <;> simp [Literal.eval,Unate.flip,bit]

private theorem raw_to_source {f : CNF Nat} {a : Nat → Bool}
    (width : widthCheck f = true) (phase : a 1 = false) (ok : (raw f).evalNAE a = true) :
    f.eval (lower a) = true := by
  have rows := all_mixed.mp ok
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have p := rows (payload f (keys f) r) (List.mem_append_right _ (List.mem_map_of_mem used))
  have short := of_decide_eq_true (List.all_eq_true.mp width r used)
  have anchorValue : anchor.eval a = false := by simp [anchor,Literal.eval,phase]
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · have check := (mixed_three ..).mp p
    simp [slot,anchorValue,threeMixed] at check
  · have check := (mixed_three ..).mp p
    simpa [payload,slot,anchorValue,threeMixed,eval_lift,Clause.eval_cons] using check
  · have check := (mixed_three ..).mp p
    simpa [payload,slot,anchorValue,threeMixed,eval_lift,Clause.eval_cons] using check
  · cases rest with
    | nil =>
      cases cover : paired f [x,y,z]
      · have hit := key_present used (by simp) cover
        have gate : gateRow (keys f) (key x y) ∈ raw f :=
          List.mem_append_left _ (List.mem_map_of_mem hit)
        have premise := rows _ gate
        have c₁ := (mixed_three ..).mp premise
        rw [payload_unpaired cover] at p
        have c₂ := (mixed_three ..).mp p
        let w := a (gateName (keys f) (key x y))
        have posVal : Literal.eval a (gateName (keys f) (key x y),true) = w := by
          change (w == true) = w
          cases w <;> rfl
        have left : threeMixed (x.eval (lower a)) (y.eval (lower a)) w = true := by
          simpa only [eval_lift,posVal,key_flag] using c₁
        have right : threeMixed (!w) (z.eval (lower a)) false = true := by
          have negVal : Literal.eval a (gateName (keys f) (key x y),false) = !w := by
            change (w == false) = !w
            cases w <;> rfl
          simpa only [anchorValue,eval_lift,negVal] using c₂
        simpa only [Clause.eval_cons, show Clause.eval (lower a) ([] : Clause Nat) = false from rfl,
          Bool.or_false,Bool.or_assoc] using paired_entails _ _ _ _ left right
      · rw [payload_paired cover] at p
        simpa [eval_lift,Clause.eval_cons] using p.1
    | cons _ _ => simp at short; omega

def extend (a : Nat → Bool) (ks : List Key) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v / 2) else
  if v = 1 then false else
    let p := ks.getD ((v-3)/2) (placeholder,placeholder)
    !(p.1.eval a || p.2.eval a)

theorem extend_original (a : Nat → Bool) (ks : List Key) (v : Nat) :
    extend a ks (2*v) = a v := by
  have m : (2*v)%2 = 0 := by omega
  have d : (2*v)/2 = v := by omega
  simp [extend,m,d]

private theorem extend_anchor (a : Nat → Bool) (ks : List Key) :
    (anchor.eval (extend a ks)) = false := by simp [anchor,extend,Literal.eval]

private theorem extend_gate (a : Nat → Bool) {ks : List Key} {p : Key}
    (used : p ∈ ks) : extend a ks (gateName ks p) = !(p.1.eval a || p.2.eval a) := by
  have index : ks.idxOf p < ks.length := List.idxOf_lt_length_of_mem used
  have m : (2*ks.idxOf p+3)%2 ≠ 0 := by omega
  have d : (2*ks.idxOf p+3-3)/2 = ks.idxOf p := by omega
  have hi : 2*ks.idxOf p+3 ≠ 1 := by omega
  have get : ks.getD (ks.idxOf p) (placeholder,placeholder) = p := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem index,List.getElem_idxOf]
    rfl
  unfold gateName extend
  rw [ite_eq_right m,ite_eq_right hi,d,get]

private theorem lifted_extension (a : Nat → Bool) (ks : List Key) (l : Lit) :
    (lift l).eval (extend a ks) = l.eval a := by
  simp [lift,Literal.eval,extend_original]

theorem source_to_raw {f : CNF Nat} {a : Nat → Bool}
    (width : widthCheck f = true) (yes : f.eval a = true) :
    (raw f).evalNAE (extend a (keys f)) = true := by
  apply all_mixed.mpr
  intro row used
  rcases List.mem_append.mp used with gate | localRow
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp gate
    apply (mixed_three ..).mpr
    have first : Literal.eval (extend a (keys f)) (gateName (keys f) p,true) =
        !(p.1.eval a || p.2.eval a) := by
      simp [Literal.eval,extend_gate a hp]
    simp only [lifted_extension,first,encode_gate]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp localRow
    have good := (CNF.eval_eq_true_iff ..).mp yes r hr
    have short := of_decide_eq_true (List.all_eq_true.mp width r hr)
    have zero := extend_anchor a (keys f)
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
    · simp at good
    · apply (mixed_three ..).mpr
      simpa [payload,slot,zero,threeMixed,lifted_extension,Clause.eval_cons] using good
    · apply (mixed_three ..).mpr
      simpa [payload,slot,zero,threeMixed,lifted_extension,Clause.eval_cons] using good
    · cases rest with
      | nil =>
        cases cover : paired f [x,y,z]
        · have hit := key_present hr (by simp) cover
          have value : Literal.eval (extend a (keys f)) (gateName (keys f) (key x y),false) =
              (x.eval a || y.eval a) := by
            have h := extend_gate a hit
            change extend a (keys f) (gateName (keys f) (key x y)) =
              !((key x y).1.eval a || (key x y).2.eval a) at h
            rw [key_or] at h
            simp [Literal.eval,h]
          rw [payload_unpaired cover]
          apply (mixed_three ..).mpr
          rw [value,lifted_extension,zero,unpaired_value]
          simpa only [Clause.eval_cons,show Clause.eval a ([] : Clause Nat) = false from rfl,Bool.or_false,Bool.or_assoc]
            using good
        · have other := AffineCertificate.covers_sound yes cover
          change (GlobalCut.opposite [x,y,z]).eval a = true at other
          rw [opposite_eval] at other
          rw [payload_paired cover]
          apply (mixed_three ..).mpr
          have both : threeMixed (x.eval a) (y.eval a) (z.eval a) = true :=
            (mixed_three ..).mp ⟨good,other⟩
          simpa only [lifted_extension] using both
      | cons _ _ => simp at short; omega

theorem compile_exact (f : CNF Nat) : (compile f).NAESatisfiable ↔ f ∈ ThreeSAT := by
  have shape : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [widthCheck,List.all_eq_true]
  change (compile f).NAESatisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  by_cases width : widthCheck f = true
  · rw [compile,ite_eq_left width]
    constructor
    · rintro ⟨a,model⟩
      refine ⟨shape.mp width,?_⟩
      cases phase : a 1
      · exact ⟨lower a,raw_to_source width phase model⟩
      · exact ⟨lower (fun v => !a v),raw_to_source width (by simp [phase]) (by simpa using model)⟩
    · rintro ⟨_,a,model⟩
      exact ⟨extend a (keys f),source_to_raw width model⟩
  · rw [compile,ite_eq_right width]
    refine ⟨?_,fun h => (width (shape.mpr h.1)).elim⟩
    rintro ⟨a,h⟩
    have good := (all_mixed.mp h) [anchor,anchor,anchor] List.mem_cons_self
    have mixed := (mixed_three ..).mp good
    cases Literal.eval a anchor <;> simp [threeMixed] at mixed


private theorem triple_score {r : Clause Nat} (width : r.length = 3) (a : Nat → Bool) :
    GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r) =
      if MixedRow a r then 4 else 0 := by
  classical
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp width
  simp only [mixed_three]
  cases hx : x.eval a <;> cases hy : y.eval a <;> cases hz : z.eval a <;>
    simp [GlobalCut.score,GlobalCut.pairs,GlobalCut.disagrees,threeMixed,hx,hy,hz]

private theorem signed_score_cap {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3)
    (a : Nat → Bool) : GlobalCut.score (fun l => l.eval a) (GlobalCut.litPairs f) ≤ 4 * f.length := by
  induction f with
  | nil => simp [GlobalCut.score,GlobalCut.litPairs]
  | cons r tail ih =>
    have cap := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
    have one := triple_score (width r List.mem_cons_self) a
    classical
    have bound : GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r) ≤ 4 := by
      rw [one]
      split <;> decide
    change GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r ++ GlobalCut.litPairs tail) ≤ _
    rw [show GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r ++ GlobalCut.litPairs tail) =
      GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r) +
        GlobalCut.score (fun l => l.eval a) (GlobalCut.litPairs tail) by simp [GlobalCut.score]]
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem signed_score_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3)
    (a : Nat → Bool) :
    GlobalCut.score (fun l => l.eval a) (GlobalCut.litPairs f) = 4*f.length ↔ f.evalNAE a = true := by
  rw [all_mixed]
  induction f with
  | nil => simp [GlobalCut.score,GlobalCut.litPairs]
  | cons r tail ih =>
    have wt : ∀ q ∈ tail, q.length = 3 := fun q hq => width q (List.mem_cons_of_mem _ hq)
    have cap := signed_score_cap wt a
    have one := triple_score (width r List.mem_cons_self) a
    rw [show GlobalCut.score (fun l => l.eval a) (GlobalCut.litPairs (r :: tail)) =
      GlobalCut.score (fun l => l.eval a) (GlobalCut.pairs r) +
        GlobalCut.score (fun l => l.eval a) (GlobalCut.litPairs tail) by
      simp [GlobalCut.score,GlobalCut.litPairs]]
    simp only [List.length_cons,Nat.mul_succ]
    classical
    by_cases good : MixedRow a r
    · rw [one,ite_eq_left good]
      constructor
      · intro h q hq
        rcases List.mem_cons.mp hq with rfl | ht
        · exact good
        · exact (ih wt).mp (by omega) q ht
      · intro h
        have eq := (ih wt).mpr (fun q hq => h q (List.mem_cons_of_mem _ hq))
        omega
    · rw [one,ite_eq_right good]
      exact ⟨fun h => (by omega : False).elim,fun h => (good (h r List.mem_cons_self)).elim⟩

abbrev CutInstance := List (Lit × Lit) × Nat

def CutSAT : Set CutInstance :=
  {p | ∃ a : Nat → Bool, GlobalCut.score (fun l => l.eval a) p.1 = p.2}

def cutInstance (f : CNF Nat) : CutInstance :=
  let q := compile f
  (GlobalCut.litPairs q,4*q.length)

theorem cut_exact (f : CNF Nat) : cutInstance f ∈ CutSAT ↔ f ∈ ThreeSAT :=
  (exists_congr (signed_score_exact (compile_width f))).trans (compile_exact f)

theorem cut_size {f : CNF Nat} (valid : widthCheck f = true) :
    (cutInstance f).1.length = 9*(f.length+(keys f).length) := by
  have pairs_size {g : CNF Nat} (width : ∀ r ∈ g, r.length = 3) :
      (GlobalCut.litPairs g).length = 9*g.length := by
    induction g with
    | nil => rfl
    | cons r tail ih =>
      have size := width r List.mem_cons_self
      have word := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
      change (GlobalCut.pairs r ++ GlobalCut.litPairs tail).length = _
      have nine : (GlobalCut.pairs r).length = 9 := by
        obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp size
        rfl
      simp [nine,word,Nat.mul_succ,Nat.add_comm]
  change (GlobalCut.litPairs (compile f)).length = _
  rw [pairs_size (compile_width f),compile,ite_eq_left valid,row_count]

end CanonicalResidual.NAE.SharedSelectors
