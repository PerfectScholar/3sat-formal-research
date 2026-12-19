import ModThreeDense
import ResidualImplicationSyndromeScaffoldPeriodBarrierNative
import Mathlib.Tactic.LinearCombination

/-! Recover exact-one constraints from raw mixed CNF and test their affine relaxation over F₃. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting

open Cslib.Logic.PL Cslib.Complexity
open Barrier (Triple triple gate edges render)
open ModThreeDense (F)

set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

def fromBool (b : Bool) : F := if b then 1 else 0

def sumAt (t : Triple) (a : Nat → F) : F := a t.1 + a t.2.1 + a t.2.2

def Models (ts : List Triple) (a : Nat → F) : Prop := ∀ t ∈ ts,sumAt t a = 1

private theorem local_count : ∀ x y z : Bool,
    ((x ^^ (y ^^ z)) = true ∧ (!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) ↔
      fromBool x + fromBool y + fromBool z = 1 := by decide +kernel

theorem block_exact (t : Triple) (a : Nat → Bool) :
    (Barrier.row t).Holds a ∧ (edges t).eval a = true ↔ sumAt t (fromBool ∘ a) = 1 := by
  rcases t with ⟨x,y,z⟩
  simpa [Barrier.row,gate,AffineCertificate.equation,AffineEquation.Holds,Bool.add_eq_xor,
    edges,CNF.eval_cons,sumAt,Function.comp_def,and_assoc] using local_count (a x) (a y) (a z)

theorem boolean_exact (ts : List Triple) (a : Nat → Bool) :
    (render ts).eval a = true ↔ Models ts (fromBool ∘ a) := by
  have combined : (render ts).eval a = true ↔
      ∀ t ∈ ts,(Barrier.row t).Holds a ∧ (edges t).eval a = true := by
    simp only [render,Barrier.parityPart,Barrier.binaryPart,CNF.eval_append,Bool.and_eq_true,
      CNF.eval_flatMap_eq_true_iff,AffineCertificate.rows_equation,Barrier.row,forall_and]
  exact combined.trans (forall_congr' fun t => forall_congr' fun _ => block_exact t a)

def confirmed (f : CNF Nat) (r : Clause Nat) : Bool :=
  (r.all Prod.snd && AffineCertificate.eligible f r) && (edges (triple r)).all f.contains

def recover (f : CNF Nat) : List Triple := ((f.filter (confirmed f)).map triple).dedup

theorem confirmed_sound {f : CNF Nat} {r : Clause Nat} (ok : confirmed f r = true)
    {a : Nat → Bool} (model : f.eval a = true) :
    sumAt (triple r) (fromBool ∘ a) = 1 := by
  simp only [confirmed,Bool.and_eq_true] at ok
  obtain ⟨⟨positive,eligible⟩,binary⟩ := ok
  simp only [AffineCertificate.eligible,Bool.and_eq_true,beq_iff_eq] at eligible
  obtain ⟨width,gates⟩ := eligible
  have matchGate : AffineCertificate.gateAt r = gate (triple r) := by
    obtain ⟨⟨x,sx⟩,⟨y,sy⟩,⟨z,sz⟩,rfl⟩ := List.length_eq_three.mp width
    have hx := List.all_eq_true.mp positive (x,sx) List.mem_cons_self
    have hy := List.all_eq_true.mp positive (y,sy) (by simp)
    have hz := List.all_eq_true.mp positive (z,sz) (by simp)
    change sx = true at hx
    change sy = true at hy
    change sz = true at hz
    subst sx
    subst sy
    subst sz
    rfl
  rw [matchGate] at gates
  have affine : (Barrier.row (triple r)).Holds a :=
    (AffineCertificate.rows_equation a _).mp ((CNF.eval_eq_true_iff ..).mpr fun c hc =>
      AffineCertificate.covers_sound model (List.all_eq_true.mp gates _ hc))
  have ordinary : (edges (triple r)).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp (List.all_eq_true.mp binary _ hc))
  exact (block_exact _ a).mp ⟨affine,ordinary⟩

theorem recover_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    Models (recover f) (fromBool ∘ a) := by
  intro t used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact confirmed_sound (List.mem_filter.mp seen).2 model

theorem recover_render (ts : List Triple) (t : Triple) :
    t ∈ recover (render ts) ↔ t ∈ ts := by
  constructor
  · intro h
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨hr,checked⟩ := List.mem_filter.mp seen
    have checked' : (r.all Prod.snd = true ∧ AffineCertificate.eligible (render ts) r = true) ∧
        (edges (triple r)).all (render ts).contains = true := by
      simpa only [confirmed,Bool.and_eq_true] using checked
    rcases List.mem_append.mp hr with parity | neg
    · obtain ⟨⟨x,y,z⟩,ht,present⟩ := List.mem_flatMap.mp parity
      simp [AffineCertificate.rows,gate] at present
      rcases present with h | h | h | h
      · simpa [h,triple] using ht
      · simp [h] at checked'
      · simp [h] at checked'
      · simp [h] at checked'
    · obtain ⟨u,_,present⟩ := List.mem_flatMap.mp neg
      obtain ⟨x,y,_,_,rfl⟩ := Barrier.edge_scope present
      simp [Barrier.edge] at checked'
  · rintro ht
    rcases t with ⟨x,y,z⟩
    let r : Clause Nat := [(x,true),(y,true),(z,true)]
    have packet : AffineCertificate.rows (gate (x,y,z)) ⊆ render ts :=
      fun _ hc => List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x,y,z),ht,hc⟩)
    have eligible : AffineCertificate.eligible (render ts) r = true := by
      have g : AffineCertificate.gateAt r = gate (x,y,z) := rfl
      simp only [AffineCertificate.eligible,g,r,List.length_cons,List.length_nil,
        Nat.reduceAdd,beq_self_eq_true,Bool.true_and]
      exact List.all_eq_true.mpr fun c hc => AffineCertificate.covers_of_mem (packet hc)
    have covered : (edges (x,y,z)).all (render ts).contains = true :=
      List.all_eq_true.mpr fun c hc => List.contains_iff_mem.mpr
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x,y,z),ht,hc⟩))
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨packet (by simp [r,AffineCertificate.rows,gate]),
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,eligible⟩,covered⟩⟩,rfl⟩

def columns (ts : List Triple) : List Nat := (ts.flatMap Barrier.names).dedup

def indicator (v w : Nat) : F := if v = w then 1 else 0

def coefficient (t : Triple) (v : Nat) : F :=
  indicator t.1 v + indicator t.2.1 v + indicator t.2.2 v

def compile (ts : List Triple) : ModThreeDense.Input :=
  let cs := columns ts
  ⟨cs.length,ts.map (fun t => ⟨cs.map (coefficient t),1⟩)⟩

private theorem dot_map (cs : List Nat) (c a : Nat → F) :
    ModThreeDense.dot (cs.map c) (cs.map a) = (cs.map fun v => c v * a v).sum := by
  induction cs with
  | nil => rfl
  | cons v tail ih => simp only [List.map_cons,ModThreeDense.dot,List.sum_cons,ih]

private theorem indicator_sum (cs : List Nat) (distinct : cs.Nodup) {v : Nat} (seen : v ∈ cs)
    (a : Nat → F) : (cs.map fun w => indicator v w * a w).sum = a v := by
  have same (w : Nat) : indicator v w * a w = if w = v then a w else 0 := by
    by_cases h : w = v
    · simp [indicator,h]
    · simp [indicator,h,Ne.symm h]
  simp_rw [same]
  rw [← List.sum_toFinset _ distinct]
  simp [seen]

theorem dot_row (ts : List Triple) {t : Triple} (ht : t ∈ ts) (a : Nat → F) :
    ModThreeDense.dot ((columns ts).map (coefficient t)) ((columns ts).map a) = sumAt t a := by
  rw [dot_map]
  have belongs (v : Nat) (hv : v ∈ Barrier.names t) : v ∈ columns ts :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,ht,hv⟩)
  have once : (columns ts).Nodup := List.nodup_dedup _
  simp only [coefficient,add_mul,List.sum_map_add,sumAt]
  rw [indicator_sum _ once (belongs t.1 (by simp [Barrier.names])),
    indicator_sum _ once (belongs t.2.1 (by simp [Barrier.names])),
    indicator_sum _ once (belongs t.2.2 (by simp [Barrier.names]))]

theorem holds_compile (ts : List Triple) (a : Nat → F) :
    ModThreeDense.Holds (compile ts).rows ((columns ts).map a) ↔ Models ts a := by
  unfold ModThreeDense.Holds Models compile
  simp only [List.forall_mem_map]
  exact forall_congr' fun t => forall_congr' fun ht => by rw [dot_row ts ht]

private theorem lift_list {cs : List Nat} (distinct : cs.Nodup) {row : List F}
    (same : row.length = cs.length) : ∃ a : Nat → F,cs.map a = row := by
  induction cs generalizing row with
  | nil => exact ⟨fun _ => 0,(List.eq_nil_of_length_eq_zero same).symm⟩
  | cons v tail ih =>
    cases row with
    | nil => simp at same
    | cons r rs =>
      obtain ⟨fresh,tailDistinct⟩ := List.nodup_cons.mp distinct
      obtain ⟨a,ha⟩ := ih tailDistinct (Nat.add_right_cancel same)
      refine ⟨Function.update a v r,?_⟩
      rw [List.map_cons,Function.update_self,← ha]
      congr 1
      apply List.map_congr_left
      intro w hw
      have hwv : w ≠ v := by rintro rfl; exact fresh hw
      exact Function.update_of_ne hwv _ _

def compatible (ts : List Triple) : Bool := ModThreeDense.decide (compile ts)

theorem compatible_exact (ts : List Triple) :
    compatible ts = true ↔ ∃ a,Models ts a := by
  rw [compatible,ModThreeDense.decide_exact]
  have width : ModThreeDense.Width (compile ts).width (compile ts).rows := by
    intro e he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact List.length_map _
  rw [and_iff_right width]
  constructor
  · rintro ⟨row,hr,holds⟩
    obtain ⟨a,ha⟩ := lift_list (List.nodup_dedup _) hr
    exact ⟨a,(holds_compile ts a).mp (ha.symm ▸ holds)⟩
  · rintro ⟨a,ha⟩
    exact ⟨(columns ts).map a,List.length_map _,(holds_compile ts a).mpr ha⟩

private theorem triple_zero : ∀ c : F,c + c + c = 0 := by decide +kernel

theorem translate_models (ts : List Triple) (a : Nat → F) (c : F) :
    Models ts (fun v => a v + c) ↔ Models ts a := by
  have unchanged (t : Triple) : sumAt t (fun v => a v + c) = sumAt t a := by
    calc
      _ = sumAt t a + (c + c + c) := by unfold sumAt; ring
      _ = _ := by rw [triple_zero,add_zero]
  simp only [Models,unchanged]

theorem any_coordinate (ts : List Triple) (live : compatible ts = true) (v : Nat) (r : F) :
    ∃ a, Models ts a ∧ a v = r := by
  obtain ⟨a,ha⟩ := (compatible_exact ts).mp live
  refine ⟨fun w => a w + (r - a v),(translate_models ts a _).mpr ha,?_⟩
  ring

private theorem boolean_representation :
    ∀ x : F,x ≠ 2 → fromBool (x == 1) = x := by decide +kernel

private theorem bit_not_two : ∀ b : Bool,fromBool b ≠ 2 := by decide +kernel

theorem omit_colour (ts : List Triple) :
    (render ts).Satisfiable ↔
      ∃ a c,Models ts a ∧ ∀ v ∈ columns ts,a v ≠ c := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨fromBool ∘ a,2,(boolean_exact ts a).mp ha,fun v _ => bit_not_two (a v)⟩
  · rintro ⟨a,c,ha,miss⟩
    let shifted (v : Nat) := a v + (2 - c)
    let b (v : Nat) := shifted v == 1
    have preserves := (translate_models ts a (2-c)).mpr ha
    have reads {v : Nat} (hv : v ∈ columns ts) : fromBool (b v) = shifted v := by
      apply boolean_representation
      intro h
      have k : a v + (2-c) = 2 := h
      apply miss v hv
      linear_combination k
    refine ⟨b,(boolean_exact ts b).mpr ?_⟩
    intro t ht
    have used (v : Nat) (hv : v ∈ Barrier.names t) : v ∈ columns ts :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,ht,hv⟩)
    change fromBool (b t.1) + fromBool (b t.2.1) + fromBool (b t.2.2) = 1
    rw [reads (used t.1 (by simp [Barrier.names])),reads (used t.2.1 (by simp [Barrier.names])),
      reads (used t.2.2 (by simp [Barrier.names]))]
    exact preserves t ht

def reject (f : CNF Nat) : Bool := !(compatible (recover f))

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  have ok := (compatible_exact (recover f)).mpr ⟨_,recover_sound ha⟩
  simp [reject,ok] at hit

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if reject f then some false else Periods.decideCNF k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases no : reject f = true
  · have bit : false = b := by simpa [decideCNF,no] using hit
    subst b
    exact iff_of_false Bool.false_ne_true (reject_sound no)
  · exact Periods.decideCNF_exact (by simpa [decideCNF,no] using hit)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Periods.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  by_cases bad : reject f = true
  · have bit : b = false := Bool.eq_false_iff.mpr fun yes =>
      reject_sound bad ((Periods.decideCNF_exact old).mp yes)
    simp [decideCNF,bad,bit]
  · simp [decideCNF,bad,old]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
