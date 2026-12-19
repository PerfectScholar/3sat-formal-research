import ResidualAffineSignalFreeProjection

/-! Eliminate the underlying variables once to compute all linear constraints
on the distinct signal labels. The independent coordinates are exactly the
labels omitted by the resulting affine system. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence

open Cslib Cslib.Logic.PL Cslib.Complexity
open FreeProjection (Formula UnitImage supports normalize number)
open PhaseJoin

set_option maxRecDepth 5800
set_option maxHeartbeats 2300000

abbrev Indexed := Signal × Nat
abbrev Equations := XORSAT.System
abbrev Mixed := Equations × CNF Nat

def axis (v : Nat) : Nat := 2*v
def label (i : Nat) : Nat := 2*i+1

def chartRow (p : Indexed) : AffineEquation Nat :=
  ⟨label p.2 :: p.1.map axis,false⟩

def chart (ss : List Signal) : Equations := ss.zipIdx.map chartRow
def hidden (ss : List Signal) : List Nat := ss.flatten.dedup.map axis
def relations (ss : List Signal) : Equations := AffineRows.project (chart ss) (hidden ss)

def Image (ss : List Signal) (b : Nat → Bool) : Prop :=
  ∃ a : Nat → Bool, ∀ p ∈ ss.zipIdx,b (label p.2) = value a p.1

private theorem label_not_hidden (ss : List Signal) (i : Nat) : label i ∉ hidden ss := by
  intro used
  obtain ⟨v,_,eq⟩ := List.mem_map.mp used
  unfold axis label at eq
  omega

private theorem axis_hidden {ss : List Signal} {s : Signal} (hs : s ∈ ss) {v : Nat} (hv : v ∈ s) :
    axis v ∈ hidden ss :=
  List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨s,hs,hv⟩))

private theorem axis_div (v : Nat) : axis v / 2 = v := by unfold axis; omega

private theorem label_inj : Function.Injective label := by
  intro i j same
  unfold label at same
  omega

private theorem eq_of_add_zero (x y : Bool) : x + y = false ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem chart_eval (ss : List Signal) (b : Nat → Bool) :
    (chart ss).Holds b ↔ ∀ p ∈ ss.zipIdx,b (label p.2) = value (b ∘ axis) p.1 := by
  simp only [chart,AffineSystem.Holds,List.forall_mem_map,chartRow,AffineEquation.Holds,
    List.map_cons,List.sum_cons,List.map_map,eq_of_add_zero,value]

theorem relations_exact (ss : List Signal) (b : Nat → Bool) :
    (relations ss).Holds b ↔ Image ss b := by
  rw [relations,AffineRows.project_exact]
  constructor
  · rintro ⟨combined,same,rows⟩
    refine ⟨combined ∘ axis,fun p hp => ?_⟩
    exact (same _ (label_not_hidden ss p.2)).symm.trans ((chart_eval ss combined).mp rows p hp)
  · rintro ⟨a,reads⟩
    let combined := fun n => if n ∈ hidden ss then a (n/2) else b n
    refine ⟨combined,fun n h => ite_eq_right h,(chart_eval ss combined).mpr ?_⟩
    intro p hp
    have input := List.fst_mem_of_mem_zipIdx hp
    have vals : value (combined ∘ axis) p.1 = value a p.1 := by
      unfold value
      congr 1
      apply List.map_congr_left
      intro v hv
      simp only [Function.comp_apply,combined,ite_eq_left (axis_hidden input hv),axis_div]
    rw [vals]
    simpa only [combined,ite_eq_right (label_not_hidden ss p.2)] using reads p hp

theorem relations_size (ss : List Signal) : (relations ss).length ≤ ss.length := by
  simpa only [relations,chart,List.length_map,List.length_zipIdx] using (AffineRows.project_length (chart ss) (hidden ss))

theorem relations_label_only {ss : List Signal} {e : AffineEquation Nat}
    (he : e ∈ relations ss) {n : Nat} (hn : n ∈ e.vars) :
    ∃ p ∈ ss.zipIdx,n = label p.2 := by
  have used : n ∈ XORSAT.labels (chart ss) := (AffineRows.project_board (chart ss) (hidden ss) e he).subset hn
  obtain ⟨r,hr,hrow⟩ := XORSAT.mem_labels.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_cons.mp hrow with named | axis
  · exact ⟨p,hp,named⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp axis
    exact (AffineRows.project_omits (chart ss) (hidden ss)
      (axis_hidden (List.fst_mem_of_mem_zipIdx hp) hv) e he hn).elim

private theorem zero_signal (s : Signal) : value (fun _ => false) s = false := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    change false + value (fun _ => false) xs = false
    rw [ih]
    rfl

theorem relations_homogeneous {ss : List Signal} {e : AffineEquation Nat} (he : e ∈ relations ss) :
    e.rhs = false := by
  have zero : Image ss (fun _ => false) :=
    ⟨fun _ => false,fun p _ => (zero_signal p.1).symm⟩
  have holds := ((relations_exact _ _).mpr zero) e he
  exact (zero_signal e.vars).symm.trans holds |>.symm

private theorem label_lone {ss : List Signal} {n : Nat} :
    (relations ss).Holds (fun v => decide (v = n)) ↔ n ∉ XORSAT.labels (relations ss) := by
  have row (e : AffineEquation Nat) (he : e ∈ relations ss) :
      e.Holds (fun v => decide (v = n)) ↔ n ∉ e.vars := by
    have board := AffineRows.project_board (chart ss) (hidden ss) e he
    have unique := (XORSAT.nodup_labels (chart ss)).sublist board
    change XORSAT.coefficient e.vars n = e.rhs ↔ _
    rw [AffineRows.coefficient_mem _ unique,relations_homogeneous he]
    exact Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)
  change (∀ e ∈ relations ss,e.Holds fun v => decide (v = n)) ↔ _
  simp only [XORSAT.mem_labels]
  exact ⟨fun no ⟨e,he,hn⟩ => (row e he).mp (no e he) hn,
    fun no e he => (row e he).mpr (fun hn => no ⟨e,he,hn⟩)⟩

private theorem number_at {ss : List Signal} (distinct : ss.Nodup) {p : Indexed}
    (hp : p ∈ ss.zipIdx) : number (ss,p.1) = p.2 := by
  have atIndex := List.mem_zipIdx_iff_getElem?.mp hp
  obtain ⟨h,same⟩ := List.getElem?_eq_some_iff.mp atIndex
  let : BEq Signal := instBEqOfDecidableEq
  have idx := distinct.idxOf_getElem p.2 h
  rw [same] at idx
  exact idx

private theorem getD_number {ss : List Signal} {s : Signal} (used : s ∈ ss) :
    ss.getD (number (ss,s)) [] = s := by
  have found : ss[@List.idxOf Signal instBEqOfDecidableEq s ss]? = some s := by
    let : BEq Signal := instBEqOfDecidableEq
    exact List.getElem?_idxOf used
  simp [number,List.getD_eq_getElem?_getD,found]

private theorem label_tests {ss : List Signal} (unique : ss.Nodup) {s : Signal} (hs : s ∈ ss)
    {p : Indexed} (hp : p ∈ ss.zipIdx) :
    decide (label p.2 = label (number (ss,s))) = (p.1 == s) := by
  have h : label p.2 = label (number (ss,s)) ↔ p.1 = s := by
    rw [← number_at unique hp]
    constructor
    · intro same
      have positions := label_inj same
      rw [← getD_number (List.fst_mem_of_mem_zipIdx hp),positions,getD_number hs]
    · exact fun same => congrArg (fun t => label (number (ss,t))) same
  by_cases eq : p.1 = s
  · simp [eq,h.mpr eq]
  have no : (p.1 == s) = false := Bool.eq_false_iff.mpr (fun yes => eq (beq_iff_eq.mp yes))
  have apart : label p.2 ≠ label (number (ss,s)) := fun same => eq (h.mp same)
  simp [no,apart]

theorem free_iff_omitted {ss : List Signal} (unique : ss.Nodup) {s : Signal} (hs : s ∈ ss) :
    UnitImage ss s ↔ label (number (ss,s)) ∉ XORSAT.labels (relations ss) := by
  rw [← label_lone,relations_exact]
  unfold UnitImage Image
  apply exists_congr
  intro a
  constructor
  · intro h p hp
    change decide (label p.2 = label (number (ss,s))) = value a p.1
    rw [label_tests unique hs hp,h p.1 (List.fst_mem_of_mem_zipIdx hp)]
  · intro h t ht
    obtain ⟨i,indexed⟩ := List.mem_iff_getElem?.mp ht
    have hit : (t,i) ∈ ss.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr indexed
    have read := h (t,i) hit
    change decide (label i = label (number (ss,s))) = value a t at read
    rw [label_tests unique hs hit] at read
    exact read.symm

def retained (ss : List Signal) : List Signal :=
  let active := XORSAT.labels (relations ss)
  ss.filter fun s => active.contains (label (number (ss,s)))

theorem retained_eq_residue {ss : List Signal} (unique : ss.Nodup) :
    retained ss = FreeProjection.residue ss := by
  apply List.filter_congr
  intro s hs
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,Bool.not_eq_true',Bool.eq_false_iff]
  have h := not_congr ((FreeProjection.free_exact ss s).trans (free_iff_omitted unique hs))
  simpa only [not_not] using h.symm

def prepareTogether (f : Formula) : Request :=
  let norm := normalize f
  let ss := supports norm
  (norm.relabel (fun s => number (ss,s)),(retained ss).map fun s => FreeProjection.binding (ss,s))

def stripTogether (f : Formula) : Option Formula := project (prepareTogether f)

theorem stripTogether_eq (f : Formula) : stripTogether f = FreeProjection.strip f := by
  have unique : (supports (normalize f)).Nodup := List.nodup_dedup _
  simp only [stripTogether,FreeProjection.strip,prepareTogether,FreeProjection.prepare,
    retained_eq_residue unique]

def indexedBody (p : List Signal × Formula) : CNF Nat :=
  p.2.relabel fun s => label (number (p.1,s))

def compile (f : Formula) : Mixed :=
  let norm := normalize f
  let ss := supports norm
  (relations ss,indexedBody (ss,norm))

def Satisfiable (q : Mixed) : Prop := ∃ b : Nat → Bool,q.1.Holds b ∧ q.2.eval b = true

private theorem agrees_indexed {ss : List Signal} (unique : ss.Nodup)
    {b a : Nat → Bool} (reads : ∀ p ∈ ss.zipIdx,b (label p.2) = value a p.1) {s : Signal} (used : s ∈ ss) :
    b (label (number (ss,s))) = value a s := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp used
  have hit : (s,i) ∈ ss.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  exact (congrArg (fun n => b (label n)) (number_at unique hit)).trans (reads (s,i) hit)

theorem compile_exact (f : Formula) : Satisfiable (compile f) ↔ ∃ a,f.eval (value a) = true := by
  let norm := normalize f
  let ss := supports norm
  have distinct : ss.Nodup := List.nodup_dedup _
  have used (s : Signal) (hs : s ∈ norm.vars) : s ∈ ss := List.mem_dedup.mpr hs
  change (∃ b : Nat → Bool,(relations ss).Holds b ∧ (indexedBody (ss,norm)).eval b = true) ↔ _
  constructor
  · rintro ⟨b,affine,body⟩
    obtain ⟨a,reads⟩ := (relations_exact ss b).mp affine
    refine ⟨a,?_⟩
    rw [indexedBody,CNF.eval_relabel] at body
    change norm.eval (fun s => b (label (number (ss,s)))) = true at body
    rw [CNF.eval_congr (τ := value a)
      (fun s hv => agrees_indexed distinct reads (used s hv)),FreeProjection.normalize_eval] at body
    exact body
  · rintro ⟨a,model⟩
    let b : Nat → Bool := fun n => value a (ss.getD (n/2) [])
    have reads (p : Indexed) (hp : p ∈ ss.zipIdx) : b (label p.2) = value a p.1 := by
      have hi : label p.2 / 2 = p.2 := by unfold label; omega
      simp [b,hi,List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp hp]
    refine ⟨b,(relations_exact ss b).mpr ⟨a,reads⟩,?_⟩
    rw [indexedBody,CNF.eval_relabel]
    change norm.eval (fun s => b (label (number (ss,s)))) = true
    rw [CNF.eval_congr (τ := value a)
      (fun s hv => agrees_indexed distinct reads (used s hv)),FreeProjection.normalize_eval]
    exact model

end CanonicalResidual.AffineSignalProjection.Dependence
