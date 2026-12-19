import ResidualCyclicWindowRelativeBinaryArmParityPairNative

/-! An implication matching with guard-activated equality links on a path. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open ParityHub (Repair)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def start (m : Nat) : Nat := m+2
def slot (m i j : Nat) : Nat := start m+3*i+j
def pad (m : Nat) : Nat := slot m m 0
def size (m : Nat) : Nat := pad m+1

def guardLink (k v : Nat) (l : Option (Literal Nat)) : AffineEquation Nat :=
  match l with
  | none => pin v false
  | some (w,b) => ⟨[v,sourceName k w],!b⟩

theorem guardLink_exact (k v : Nat) (l : Option (Literal Nat)) (a : Nat → Bool) :
    (guardLink k v l).Holds a ↔ a v = l.elim false (Literal.eval (a ∘ sourceName k)) := by
  cases l with
  | none => exact pin_exact ..
  | some l =>
    obtain ⟨w,b⟩ := l
    cases h : a v <;> cases hw : a (sourceName k w) <;> cases b <;>
      simp [guardLink,AffineEquation.Holds,Literal.eval,h,hw] <;> decide

def wire (k v w : Nat) : AffineEquation Nat := ⟨[k+v,k+(v+1),k+w],true⟩

def differ (k m : Nat) : AffineEquation Nat := ⟨[k,k+(m+1)],true⟩

private theorem wire_exact (k i v : Nat) (a : Nat → Bool) :
    (wire k i v).Holds a ↔ a (k+v) = !(a (k+i) ^^ a (k+(i+1))) := by
  cases h : a (k+i) <;> cases l : a (k+(i+1)) <;> cases t : a (k+v) <;>
    simp [wire,AffineEquation.Holds,h,l,t] <;> decide

private theorem differ_exact (k m : Nat) (a : Nat → Bool) :
    (differ k m).Holds a ↔ a k ≠ a (k+(m+1)) := by
  cases h : a k <;> cases t : a (k+(m+1)) <;> simp [differ,AffineEquation.Holds,h,t] <;> decide

def block (m : Nat) (r : Clause Nat) (i : Nat) : Rows :=
  ([0,1,2] : List Nat).flatMap fun j =>
    [guardLink (size m) (slot m i j) r[j]?,wire (size m) i (slot m i j)]

def rows (f : CNF Nat) : Rows :=
  let m := f.length
  (List.range (start m)).map (fun v => pin v false) ++
    (pin (pad m) true :: differ (size m) m :: wire (size m) m (pad m) ::
      f.zipIdx.flatMap (fun ri => block m ri.1 ri.2))

def encode (f : CNF Nat) : State := (rows f,board (size f.length))

private theorem slot_lt_pad {m i j : Nat} (inside : i < m) (hj : j < 3) :
    slot m i j < pad m := by unfold pad slot; omega

private theorem path_lt_size {m i : Nat} (inside : i < start m) : i < size m := by
  unfold size pad slot
  omega

private theorem slot_read {f : CNF Nat} {r : Clause Nat} {i j : Nat}
    (seen : (r,i) ∈ f.zipIdx) (hj : j < 3) :
    (slot f.length i j - start f.length)/3 = i ∧
    (slot f.length i j - start f.length)%3 = j ∧ f[i]? = some r := by
  have atI := List.mem_zipIdx_iff_getElem?.mp seen
  unfold slot
  exact ⟨by omega,by omega,atI⟩

def Guards (f : CNF Nat) (a : Nat → Bool) : Prop :=
  (∀ v < start f.length,a v = false) ∧ a (pad f.length) = true ∧
  ∀ (r : Clause Nat) (i : Nat), (r,i) ∈ f.zipIdx → ∀ j < 3,
    a (slot f.length i j) = valueAt (a ∘ sourceName (size f.length)) r j

def PathRows (f : CNF Nat) (a : Nat → Bool) : Prop :=
  let m := f.length
  let k := size m
  a k ≠ a (k+(m+1)) ∧
    a (k+pad m) = !(a (k+m) ^^ a (k+(m+1))) ∧
    ∀ (r : Clause Nat) (i : Nat), (r,i) ∈ f.zipIdx → ∀ j < 3,
      a (k+slot m i j) = !(a (k+i) ^^ a (k+(i+1)))

theorem rows_exact (f : CNF Nat) (a : Nat → Bool) :
    (rows f).Holds a ↔ Guards f a ∧ PathRows f a := by
  have small (j : Nat) : j ∈ ([0,1,2] : List Nat) ↔ j < 3 := by simp; omega
  have blockLaw (r : Clause Nat) (i : Nat) :
      (block f.length r i).Holds a ↔ ∀ j < 3,
        a (slot f.length i j) = valueAt (a ∘ sourceName (size f.length)) r j ∧
        a (size f.length+slot f.length i j) = !(a (size f.length+i) ^^ a (size f.length+(i+1))) := by
    simp only [block,AffineSystem.Holds,List.forall_mem_flatMap,List.forall_mem_cons,
      guardLink_exact,wire_exact,small,valueAt]
    simp
  unfold rows Guards PathRows
  rw [holds_append]
  have baseLaw : AffineSystem.Holds ((List.range (start f.length)).map (fun v => pin v false)) a ↔
      ∀ v < start f.length,a v = false := by
    simp only [AffineSystem.Holds,List.forall_mem_map,List.mem_range,pin_exact]
  rw [baseLaw]
  have restLaw : AffineSystem.Holds
      (pin (pad f.length) true :: differ (size f.length) f.length ::
        wire (size f.length) f.length (pad f.length) ::
        f.zipIdx.flatMap (fun ri => block f.length ri.1 ri.2)) a ↔
      a (pad f.length) = true ∧ a (size f.length) ≠ a (size f.length+(f.length+1)) ∧
      a (size f.length+pad f.length) = !(a (size f.length+f.length) ^^ a (size f.length+(f.length+1))) ∧
      ∀ (r : Clause Nat) (i : Nat), (r,i) ∈ f.zipIdx → ∀ j < 3,
        a (slot f.length i j) = valueAt (a ∘ sourceName (size f.length)) r j ∧
        a (size f.length+slot f.length i j) = !(a (size f.length+i) ^^ a (size f.length+(i+1))) := by
    simp only [AffineSystem.Holds,List.forall_mem_cons,pin_exact,differ_exact,wire_exact,List.forall_mem_flatMap,Prod.forall]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun r => forall_congr' fun i => imp_congr_right fun _ => blockLaw r i
  rw [restLaw]
  constructor
  · rintro ⟨v,pp,ends,last,both⟩
    exact ⟨⟨v,pp,fun r i hr j hj => (both r i hr j hj).1⟩,ends,last,fun r i hr j hj => (both r i hr j hj).2⟩
  · rintro ⟨⟨v,pp,guard⟩,ends,last,path⟩
    exact ⟨v,pp,ends,last,fun r i hr j hj => ⟨guard r i hr j hj,path r i hr j hj⟩⟩

def edgeValue (z : Nat → Bool) (i : Nat) : Bool := !(z i ^^ z (i+1))

def targetValue (m : Nat) (z : Nat → Bool) (j : Nat) : Bool :=
  if j < start m then z j else edgeValue z ((j-start m)/3)

def paint (f : CNF Nat) (z a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ targetNames (size f.length) then targetValue f.length z (v-size f.length) else a v

theorem paint_off (f : CNF Nat) (z a : Nat → Bool) :
    Cofactor.AgreesOutside (targetNames (size f.length)) (paint f z a) a :=
  fun _ off => ite_eq_right off

private theorem paint_target (f : CNF Nat) (z a : Nat → Bool) {i : Nat} (hi : i < size f.length) :
    paint f z a (size f.length+i) = targetValue f.length z i := by
  have mem := (targetNames_exact (size f.length) (size f.length+i)).mpr (by omega)
  simp [paint,mem]

private theorem paint_vertex (f : CNF Nat) (z a : Nat → Bool) {i : Nat} (hi : i < start f.length) :
    paint f z a (size f.length+i) = z i := by
  rw [paint_target f z a (path_lt_size hi)]
  simp [targetValue,hi]

private theorem paint_wire (f : CNF Nat) (z a : Nat → Bool) {i j : Nat}
    (_hi : i ≤ f.length) (hj : j < 3) (inRange : slot f.length i j < size f.length) :
    paint f z a (size f.length+slot f.length i j) = edgeValue z i := by
  rw [paint_target f z a inRange]
  have atTail : ¬ slot f.length i j < start f.length := by unfold slot; omega
  have index : (slot f.length i j - start f.length)/3 = i := by unfold slot; omega
  simp [targetValue,atTail,index]

theorem paint_path {f : CNF Nat} (z a : Nat → Bool) (ends : z 0 ≠ z (f.length+1)) :
    PathRows f (paint f z a) := by
  have read0 := paint_vertex f z a (show 0 < start f.length by unfold start; omega)
  rw [Nat.add_zero] at read0
  have hf := paint_vertex f z a (show f.length < start f.length by unfold start; omega)
  have hz := paint_vertex f z a (show f.length+1 < start f.length by unfold start; omega)
  have last := paint_wire f z a (i := f.length) (j := 0) (by rfl) (by decide) (by unfold size pad; omega)
  refine ⟨by rw [read0,hz]; exact ends,?_ ,?_⟩
  · rw [hf,hz]
    exact last
  · intro r i seen j hj
    have hi := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp seen)).1
    have s0 := paint_vertex f z a (show i < start f.length by unfold start; omega)
    have s1 := paint_vertex f z a (show i+1 < start f.length by unfold start; omega)
    have range : slot f.length i j < pad f.length := slot_lt_pad hi hj
    rw [s0,s1]
    exact paint_wire f z a (Nat.le_of_lt hi) hj (Nat.lt_trans range (Nat.lt_succ_self _))

theorem guards_transport {f : CNF Nat} {a b : Nat → Bool} (old : Guards f a)
    (off : Cofactor.AgreesOutside (targetNames (size f.length)) b a) : Guards f b := by
  have agreeLow (v : Nat) (lo : v < size f.length) : b v = a v :=
    off v (fun h => by have bound := ((targetNames_exact ..).mp h).1; omega)
  have agreeSource : b ∘ sourceName (size f.length) = a ∘ sourceName (size f.length) := by
    funext v
    exact off _ (fun h => by have bound := ((targetNames_exact ..).mp h).2; unfold sourceName at bound; omega)
  refine ⟨fun v hv => (agreeLow v (path_lt_size hv)).trans (old.1 v hv),
    (agreeLow _ (by unfold size; omega)).trans old.2.1,?_⟩
  intro r i seen j hj
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp seen)).1
  have bound : slot f.length i j < pad f.length := slot_lt_pad inside hj
  rw [agreeLow (slot f.length i j) (Nat.lt_trans bound (Nat.lt_succ_self _)),agreeSource]
  exact old.2.2 r i seen j hj

def baseline (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  let m := f.length
  if v < start m then false
  else if v < pad m then valueAt a (f[(v-start m)/3]?.getD []) ((v-start m)%3)
  else if v = pad m then true
  else a (v-2*size m)

private theorem baseline_decodes (f : CNF Nat) (a : Nat → Bool) :
    baseline f a ∘ sourceName (size f.length) = a := by
  funext v
  simp only [Function.comp_apply,baseline,sourceName]
  have lo : ¬ 2*size f.length+v < start f.length := by unfold size pad slot; omega
  have hi : ¬ 2*size f.length+v < pad f.length := by unfold size; omega
  have ne : 2*size f.length+v ≠ pad f.length := by unfold size; omega
  simp [lo,hi,ne]

private theorem baseline_guards (f : CNF Nat) (a : Nat → Bool) : Guards f (baseline f a) := by
  refine ⟨fun v hv => by simp [baseline,hv],?_,?_⟩
  · have n : ¬ pad f.length < start f.length := by unfold pad slot; omega
    simp [baseline,n]
  · intro r i seen j hj
    have ⟨div,mod,look⟩ := slot_read seen hj
    have low : ¬ slot f.length i j < start f.length := by unfold slot; omega
    have bound := slot_lt_pad (List.getElem?_eq_some_iff.mp look).1 hj
    rw [baseline_decodes]
    simp [baseline,low,bound,div,mod,look]

theorem baseline_surjective (f : CNF Nat) (a : Nat → Bool) :
    ∃ witness,(rows f).Holds witness ∧ witness ∘ sourceName (size f.length) = a := by
  let z (j : Nat) : Bool := j == f.length+1
  let b := paint f z (baseline f a)
  have ends : z 0 ≠ z (f.length+1) := by simp [z]
  refine ⟨b,(rows_exact f b).mpr ⟨guards_transport (baseline_guards f a) (paint_off f z (baseline f a)),paint_path z _ ends⟩,?_⟩
  rw [← baseline_decodes f a]
  funext v
  exact paint_off f z _ _ (fun hit => by
    have hi := ((targetNames_exact ..).mp hit).2
    unfold sourceName at hi
    omega)

private theorem clause_live {f : CNF Nat} {a : Nat → Bool} (guards : Guards f a)
    {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) (small : r.length ≤ 3) :
    r.eval (a ∘ sourceName (size f.length)) = true ↔ ∃ j < 3,a (slot f.length i j) = true := by
  rw [eval_three _ _ small]
  constructor
  · intro yes
    have choices : valueAt (a ∘ sourceName (size f.length)) r 0 = true ∨
        valueAt (a ∘ sourceName (size f.length)) r 1 = true ∨
        valueAt (a ∘ sourceName (size f.length)) r 2 = true := by
      simpa only [Bool.or_eq_true,or_assoc] using yes
    rcases choices with l | m | h
    · exact ⟨0,by decide,(guards.2.2 r i seen 0 (by decide)).trans l⟩
    · exact ⟨1,by decide,(guards.2.2 r i seen 1 (by decide)).trans m⟩
    · exact ⟨2,by decide,(guards.2.2 r i seen 2 (by decide)).trans h⟩
  · rintro ⟨j,hj,on⟩
    have same := (guards.2.2 r i seen j hj).symm.trans on
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> simp [same]

private theorem edgeValue_true (z : Nat → Bool) (i : Nat) : edgeValue z i = true ↔ z i = z (i+1) := by
  unfold edgeValue
  cases z i <;> cases z (i+1) <;> decide

/-- Repair over the original, fixed exterior assignment is possible exactly at a false source clause. -/
theorem repair_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {a : Nat → Bool}
    (model : (rows f).Holds a) :
    Repair (size f.length) (rows f) a ↔ f.eval (a ∘ sourceName (size f.length)) = false := by
  let m := f.length
  let k := size m
  have ga := ((rows_exact f a).mp model).1
  constructor
  · rintro ⟨b,same,hb,ordinary⟩
    apply Bool.eq_false_iff.mpr
    intro holds
    have ⟨gb,path⟩ := (rows_exact f b).mp hb
    let z (i : Nat) := b (k+i)
    have adjacent (i : Nat) (inside : i < m) : z i = z (i+1) := by
      let r := f[i]
      have here : (r,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩)
      have member := List.fst_mem_of_mem_zipIdx here
      have live := (CNF.eval_eq_true_iff ..).mp holds r member
      obtain ⟨j,hj,on⟩ := (clause_live ga here (width r member)).mp live
      have slotBound := slot_lt_pad inside hj
      have lo : slot m i j < k := by unfold k size; omega
      have outside : slot m i j ∉ targetNames k := fun pos => by
        have lo' := ((targetNames_exact k _).mp pos).1
        omega
      have truth := (board_exact k b).mp ordinary _ lo ((same _ outside).trans on)
      exact (edgeValue_true z i).mp ((path.2.2 r i here j hj).symm.trans truth)
    have last : z m = z (m+1) := by
      have lp : pad m < k := by unfold k size; omega
      have need := (board_exact k b).mp ordinary _ lp gb.2.1
      exact (edgeValue_true z m).mp (path.2.1.symm.trans need)
    have equal (i : Nat) (inside : i ≤ m) : z 0 = z i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (ih (by omega)).trans (adjacent i (by omega))
    have sourceEnds : z 0 ≠ z (m+1) := by simpa [z] using path.1
    exact sourceEnds ((equal m (by rfl)).trans last)
  · intro dead
    have fails : ∃ r ∈ f,r.eval (a ∘ sourceName k) = false := by
      by_contra no
      have good := (CNF.eval_eq_true_iff ..).mpr (fun r hr => by
        by_contra off
        exact no ⟨r,hr,Bool.eq_false_iff.mpr off⟩)
      exact Bool.false_ne_true (dead.symm.trans good)
    obtain ⟨r,hr,bad⟩ := fails
    obtain ⟨i,located⟩ := List.mem_iff_getElem?.mp hr
    have bounds := (List.getElem?_eq_some_iff.mp located).1
    have place := List.mk_mem_zipIdx_iff_getElem?.mpr located
    let z (v : Nat) : Bool := decide (i < v)
    have ends : z 0 ≠ z (m+1) := by
      have later : i < m+1 := by dsimp [m]; omega
      simp [z,later]
    let b := paint f z a
    let gb := guards_transport ga (paint_off f z a)
    refine ⟨b,paint_off f z a,(rows_exact f b).mpr ⟨gb,paint_path z _ ends⟩,(board_exact k b).mpr ?_⟩
    intro v hv on
    by_cases lo : v < start m
    · exact (Bool.false_ne_true ((gb.1 v lo).symm.trans on)).elim
    by_cases last : v = pad m
    · subst v
      have atTwo : z m = z (m+1) := by
        have hBefore : i < m := bounds
        have hAfter : i < m+1 := by omega
        simp [z,hBefore,hAfter]
      exact (paint_wire f z a (i := m) (j := 0) (by rfl) (by decide) (show slot f.length m 0 < pad f.length+1 by exact Nat.lt_succ_self _)).trans
        ((edgeValue_true z m).mpr atTwo)
    let t := (v-start m)/3
    let j := (v-start m)%3
    have inT : t < m := by dsimp [t,k] at *; unfold size pad slot at *; omega
    have hj : j < 3 := by dsimp [j]; omega
    have eq : v = slot m t j := by dsimp [t,j]; unfold slot; omega
    let c := f[t]
    have present : (c,t) ∈ f.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨inT,rfl⟩)
    have off : v ∉ targetNames k := fun mem => by have g := ((targetNames_exact k v).mp mem).1; omega
    have activeA := ((paint_off f z a) v off).symm.trans on
    rw [eq] at activeA
    have other : i ≠ t := by
      intro same
      have activeI : a (slot m i j) = true := by rw [same]; exact activeA
      have good := (clause_live ga place (width r hr)).mpr ⟨j,hj,activeI⟩
      exact Bool.false_ne_true (bad.symm.trans good)
    have connect : z t = z (t+1) := by
      unfold z
      by_cases q : i < t
      · have next : i < t+1 := by omega
        simp [q,next]
      · have next : ¬ i < t+1 := by omega
        simp [q,next]
    rw [eq]
    exact (paint_wire f z a (Nat.le_of_lt inT) hj (by rw [← eq]; exact hv)).trans
      ((edgeValue_true z t).mpr connect)

theorem encode_sat_iff_falsifiable {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    Satisfiable (encode f) ↔ ∃ a,f.eval a = false := by
  constructor
  · rintro ⟨b,hb,body⟩
    exact ⟨_,(repair_iff width hb).mp ⟨b,fun _ _ => rfl,hb,body⟩⟩
  · rintro ⟨a,no⟩
    obtain ⟨x,hx,same⟩ := baseline_surjective f a
    obtain ⟨b,_,rowsOk,ordinary⟩ := (repair_iff width hx).mpr (by simpa only [same] using no)
    exact ⟨b,rowsOk,ordinary⟩

def Uniform (s : State) : Prop := ∀ a,s.1.Holds a → Repair s.2.length s.1 a

theorem encode_uniform_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    Uniform (encode f) ↔ ¬ f.Satisfiable := by
  have count : (encode f).2.length = size f.length := by simp [encode,board]
  unfold Uniform
  rw [count]
  constructor
  · rintro uniform ⟨a,sat⟩
    obtain ⟨x,hx,same⟩ := baseline_surjective f a
    have no := (repair_iff width hx).mp (uniform x hx)
    rw [same,sat] at no
    contradiction
  · intro dead a model
    apply (repair_iff width model).mpr
    exact Bool.eq_false_iff.mpr (fun h => dead ⟨_,h⟩)

#print axioms rows_exact
#print axioms paint_path
#print axioms baseline_surjective
#print axioms repair_iff
#print axioms encode_sat_iff_falsifiable
#print axioms encode_uniform_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath
