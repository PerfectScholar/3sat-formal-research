import ResidualFourChoiceRecodingElimination
import ResidualBorrowedCoverSafeExposureNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

abbrev Cell := (Nat × Nat) × (Mode × Mode)
abbrev Table := Bool × (List Nat × List Cell)
abbrev Reading := List (Nat × Mode)

def modes : List Mode := List.finRange 3

theorem mem_modes (m : Mode) : m ∈ modes := List.mem_finRange m

def present (t : Table) (i j : Nat) (a b : Mode) : Bool :=
  t.2.2.contains ((i,j),(a,b))

def toward (t : Table) (r i : Nat) (a x : Mode) : Bool :=
  present t r i a x && present t i r x a

def eligible (t : Table) (r : Nat) (tail : List Nat) : List Mode :=
  modes.filter fun a => present t r r a a && tail.all fun i => modes.any (toward t r i a)

def keepCell (t : Table) (r : Nat) (live : List Mode) (c : Cell) : Bool :=
  (c.1.1 != r) && (c.1.2 != r) &&
    live.any fun a => toward t r c.1.1 a c.2.1 && toward t r c.1.2 a c.2.2

def drop (t : Table) (r : Nat) (tail : List Nat) : Table :=
  let live := eligible t r tail
  (t.1 && !live.isEmpty,(tail,t.2.2.filter (keepCell t r live)))

def IsClosed (t : Table) : Prop :=
  ∀ i ∈ t.2.1, ∀ j ∈ t.2.1, PairClosed (fun a b => present t i j a b = true)

def Satisfies (t : Table) (w : Nat → Mode) : Prop :=
  t.1 = true ∧ ∀ i ∈ t.2.1, ∀ j ∈ t.2.1, present t i j (w i) (w j) = true

def withMode (w : Nat → Mode) (r : Nat) (a : Mode) : Nat → Mode := fun i =>
  if i = r then a else w i

private theorem eligible_iff {t : Table} {r : Nat} {tail : List Nat} {a : Mode} :
    a ∈ eligible t r tail ↔
      present t r r a a = true ∧ ∀ i ∈ tail, ∃ x, toward t r i a x = true := by
  simp [eligible,mem_modes,List.all_eq_true,List.any_eq_true]

private theorem toward_closed {t : Table} (law : IsClosed t) {r i : Nat}
    (hr : r ∈ t.2.1) (hi : i ∈ t.2.1) :
    PairClosed (fun a b => toward t r i a b = true) := by
  intro a b c x y z h₁ h₂ h₃
  simp only [toward,Bool.and_eq_true] at *
  exact ⟨law r hr i hi _ _ _ _ _ _ h₁.1 h₂.1 h₃.1,law i hi r hr _ _ _ _ _ _ h₁.2 h₂.2 h₃.2⟩

theorem fiber_all_of_two {t : Table} (law : IsClosed t) {r i : Nat} {tail : List Nat}
    (hr : r ∈ t.2.1) (hi : i ∈ t.2.1) (inTail : i ∈ tail) {a b : Mode} (apart : a ≠ b)
    {x : Mode} (ha : toward t r i a x = true) (hb : toward t r i b x = true) :
    ∀ c ∈ eligible t r tail, toward t r i c x = true := by
  intro c hc
  obtain ⟨y,found⟩ := (eligible_iff.mp hc).2 i inTail
  have result := toward_closed law hr hi c a b y x x found ha hb
  rw [show modeMedian c a b = c from ite_eq_right apart,(modeMedian_repeat x y).2.2] at result
  exact result

private theorem eligible_closed {t : Table} {r : Nat} {tail : List Nat} (law : IsClosed t)
    (shape : t.2.1 = r::tail) {a b c : Mode}
    (ha : a ∈ eligible t r tail) (hb : b ∈ eligible t r tail) (hc : c ∈ eligible t r tail) :
    modeMedian a b c ∈ eligible t r tail := by
  have hr : r ∈ t.2.1 := by rw [shape]; exact List.mem_cons_self
  obtain ⟨da,ea⟩ := eligible_iff.mp ha
  obtain ⟨db,eb⟩ := eligible_iff.mp hb
  obtain ⟨dc,ec⟩ := eligible_iff.mp hc
  refine eligible_iff.mpr ⟨law r hr r hr _ _ _ _ _ _ da db dc,?_⟩
  intro i hi
  obtain ⟨x,xok⟩ := ea i hi
  obtain ⟨y,yok⟩ := eb i hi
  obtain ⟨z,zok⟩ := ec i hi
  have near : i ∈ t.2.1 := by rw [shape]; exact List.mem_cons_of_mem _ hi
  exact ⟨modeMedian x y z,toward_closed law hr near _ _ _ _ _ _ xok yok zok⟩

private theorem pair_drop {t : Table} {r i j : Nat} {tail : List Nat} {x y : Mode}
    (noI : i ≠ r) (noJ : j ≠ r) :
    present (drop t r tail) i j x y = true ↔ present t i j x y = true ∧
      ∃ a ∈ eligible t r tail, toward t r i a x = true ∧ toward t r j a y = true := by
  simp [present,drop,keepCell,noI,noJ,List.any_eq_true]

theorem drop_closed {t : Table} {r : Nat} {tail : List Nat} (law : IsClosed t)
    (shape : t.2.1 = r::tail) (unique : t.2.1.Nodup) : IsClosed (drop t r tail) := by
  have no : r ∉ tail := (List.nodup_cons.mp (shape ▸ unique)).1
  have hr : r ∈ t.2.1 := by rw [shape]; exact List.mem_cons_self
  intro i hi j hj a b c x y z first second third
  have inTailI : i ∈ tail := hi
  have inTailJ : j ∈ tail := hj
  have ni : i ≠ r := fun eq => no (eq ▸ inTailI)
  have nj : j ≠ r := fun eq => no (eq ▸ inTailJ)
  have oldI : i ∈ t.2.1 := by rw [shape]; exact List.mem_cons_of_mem _ inTailI
  have oldJ : j ∈ t.2.1 := by rw [shape]; exact List.mem_cons_of_mem _ inTailJ
  obtain ⟨ra,u,hu,iu,ju⟩ := (pair_drop ni nj).mp first
  obtain ⟨rb,v,hv,iv,jv⟩ := (pair_drop ni nj).mp second
  obtain ⟨rc,w,hw,iw,jw⟩ := (pair_drop ni nj).mp third
  exact (pair_drop ni nj).mpr ⟨law i oldI j oldJ _ _ _ _ _ _ ra rb rc,
    modeMedian u v w,eligible_closed law shape hu hv hw,
    toward_closed law hr oldI _ _ _ _ _ _ iu iv iw,
    toward_closed law hr oldJ _ _ _ _ _ _ ju jv jw⟩

theorem common_from_pairs {t : Table} {r : Nat} {tail : List Nat} (law : IsClosed t)
    (shape : t.2.1 = r::tail) {w : Nat → Mode} (someEligible : ∃ a, a ∈ eligible t r tail)
    (pair : ∀ i ∈ tail, ∀ j ∈ tail, ∃ a ∈ eligible t r tail,
      toward t r i a (w i) = true ∧ toward t r j a (w j) = true) :
    ∃ a ∈ eligible t r tail, ∀ i ∈ tail, toward t r i a (w i) = true := by
  classical
  have hr : r ∈ t.2.1 := by rw [shape]; exact List.mem_cons_self
  by_cases all : ∀ i ∈ tail, ∀ a ∈ eligible t r tail, toward t r i a (w i) = true
  · obtain ⟨a,ha⟩ := someEligible
    exact ⟨a,ha,fun i hi => all i hi a ha⟩
  · obtain ⟨i,hi,z,hz,reject⟩ : ∃ i ∈ tail, ∃ z ∈ eligible t r tail, toward t r i z (w i) ≠ true := by
      push Not at all
      exact all
    obtain ⟨a,ha,selected,_⟩ := pair i hi i hi
    have inside : i ∈ t.2.1 := by rw [shape]; exact List.mem_cons_of_mem _ hi
    refine ⟨a,ha,fun j hj => ?_⟩
    obtain ⟨b,_,also,ok⟩ := pair i hi j hj
    have same : b = a := by
      by_contra diff
      exact reject (fiber_all_of_two law hr inside hi diff also selected z hz)
    exact same ▸ ok

private theorem base_drop {t : Table} {r : Nat} {tail : List Nat} :
    (drop t r tail).1 = true ↔ t.1 = true ∧ ∃ a, a ∈ eligible t r tail := by
  change (t.1 && !(eligible t r tail).isEmpty) = true ↔ _
  rw [Bool.and_eq_true]
  cases h : eligible t r tail with
  | nil => simp
  | cons a more => simp

theorem drop_exact {t : Table} {r : Nat} {tail : List Nat} (law : IsClosed t)
    (shape : t.2.1 = r::tail) (unique : t.2.1.Nodup) (w : Nat → Mode) :
    Satisfies (drop t r tail) w ↔ ∃ a, Satisfies t (withMode w r a) := by
  have no : r ∉ tail := (List.nodup_cons.mp (shape ▸ unique)).1
  have apart {i : Nat} (hi : i ∈ tail) : i ≠ r := fun h => no (h ▸ hi)
  constructor
  · rintro ⟨base,cells⟩
    obtain ⟨prior,candidate⟩ := base_drop.mp base
    have together (i : Nat) (hi : i ∈ tail) (j : Nat) (hj : j ∈ tail) :
        ∃ a ∈ eligible t r tail, toward t r i a (w i) = true ∧ toward t r j a (w j) = true :=
      ((pair_drop (apart hi) (apart hj)).mp (cells i hi j hj)).2
    obtain ⟨a,ha,works⟩ := common_from_pairs law shape candidate together
    refine ⟨a,prior,?_⟩
    intro i hi j hj
    rw [shape] at hi hj
    rcases List.mem_cons.mp hi with rfl | inI <;> rcases List.mem_cons.mp hj with rfl | inJ
    · simpa only [withMode,ite_true] using (eligible_iff.mp ha).1
    · simpa only [withMode,ite_true,ite_eq_right (apart inJ)] using (Bool.and_eq_true_iff.mp (works j inJ)).1
    · simpa only [withMode,ite_true,ite_eq_right (apart inI)] using (Bool.and_eq_true_iff.mp (works i inI)).2
    · simpa only [withMode,ite_eq_right (apart inI),ite_eq_right (apart inJ)] using
        ((pair_drop (apart inI) (apart inJ)).mp (cells i inI j inJ)).1
  · rintro ⟨a,base,checks⟩
    have hr : r ∈ t.2.1 := shape.symm ▸ List.mem_cons_self
    have inOld {i : Nat} (hi : i ∈ tail) : i ∈ t.2.1 := shape.symm ▸ List.mem_cons_of_mem _ hi
    have crosses (i : Nat) (hi : i ∈ tail) : toward t r i a (w i) = true := by
      apply Bool.and_eq_true_iff.mpr
      exact ⟨by simpa only [withMode,ite_true,ite_eq_right (apart hi)] using checks r hr i (inOld hi),
        by simpa only [withMode,ite_true,ite_eq_right (apart hi)] using checks i (inOld hi) r hr⟩
    have aOK : a ∈ eligible t r tail := eligible_iff.mpr
      ⟨by simpa only [withMode,ite_true] using checks r hr r hr,fun i hi => ⟨w i,crosses i hi⟩⟩
    refine ⟨base_drop.mpr ⟨base,a,aOK⟩,?_⟩
    intro i hi j hj
    exact (pair_drop (apart hi) (apart hj)).mpr ⟨
      by simpa only [withMode,ite_eq_right (apart hi),ite_eq_right (apart hj)] using checks i (inOld hi) j (inOld hj),
      a,aOK,crosses i hi,crosses j hj⟩

def reading (w : Reading) (i : Nat) : Mode :=
  (w.findSome? fun p => if p.1 == i then some p.2 else none).getD 0

private theorem read_cons (w : Reading) (r : Nat) (a : Mode) :
    reading ((r,a)::w) = withMode (reading w) r a := by
  funext i
  by_cases same : i = r
  · subst i; simp [reading,withMode]
  · have apart : r ≠ i := Ne.symm same
    simp [reading,withMode,apart,same]

def acceptsPivot (t : Table) (r : Nat) (tail : List Nat) (w : Reading) (a : Mode) : Bool :=
  present t r r a a && tail.all (fun i => toward t r i a (reading w i))

def restore (t : Table) (prior : Option Reading) : Option Reading :=
  prior.bind fun w => match t.2.1 with
    | [] => some w
    | r::tail => (modes.find? (acceptsPivot t r tail w)).map fun a => (r,a)::w

private theorem pivot_exact {t : Table} {r : Nat} {tail : List Nat} {w : Reading}
    (shape : t.2.1 = r::tail) (unique : t.2.1.Nodup) (proj : Satisfies (drop t r tail) (reading w)) (a : Mode) :
    acceptsPivot t r tail w a = true ↔ Satisfies t (reading ((r,a)::w)) := by
  rw [read_cons]
  have no : r ∉ tail := (List.nodup_cons.mp (shape ▸ unique)).1
  have apart {i : Nat} (hi : i ∈ tail) : i ≠ r := fun h => no (h ▸ hi)
  simp only [acceptsPivot,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨diag,near⟩
    refine ⟨(base_drop.mp proj.1).1,?_⟩
    intro i hi j hj
    rw [shape] at hi hj
    rcases List.mem_cons.mp hi with rfl | inI <;> rcases List.mem_cons.mp hj with rfl | inJ
    · simpa only [withMode,ite_true] using diag
    · simpa only [withMode,ite_true,ite_eq_right (apart inJ)] using (Bool.and_eq_true_iff.mp (near j inJ)).1
    · simpa only [withMode,ite_true,ite_eq_right (apart inI)] using (Bool.and_eq_true_iff.mp (near i inI)).2
    · simpa only [withMode,ite_eq_right (apart inI),ite_eq_right (apart inJ)] using
        ((pair_drop (apart inI) (apart inJ)).mp (proj.2 i inI j inJ)).1
  · rintro ⟨_,checks⟩
    have hr : r ∈ t.2.1 := shape.symm ▸ List.mem_cons_self
    refine ⟨by simpa only [withMode,ite_true] using checks r hr r hr,?_⟩
    intro i hi
    have there : i ∈ t.2.1 := shape.symm ▸ List.mem_cons_of_mem _ hi
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa only [withMode,ite_true,ite_eq_right (apart hi)] using checks r hr i there,
      by simpa only [withMode,ite_true,ite_eq_right (apart hi)] using checks i there r hr⟩

theorem restore_exact {t : Table} {r : Nat} {tail : List Nat} {w : Reading}
    (shape : t.2.1 = r::tail) (unique : t.2.1.Nodup) (law : IsClosed t)
    (model : Satisfies (drop t r tail) (reading w)) :
    ∃ result, restore t (some w) = some result ∧ Satisfies t (reading result) := by
  obtain ⟨a,valid⟩ := (drop_exact law shape unique _).mp model
  have possible := (pivot_exact shape unique model a).mpr (by rw [read_cons]; exact valid)
  cases got : modes.find? (acceptsPivot t r tail w) with
  | none =>
    have no := List.find?_eq_none.mp got a (mem_modes a)
    simp [possible] at no
  | some chosen =>
    refine ⟨(r,chosen)::w,by simp [restore,shape,got],?_⟩
    exact (pivot_exact shape unique model chosen).mp (List.find?_some got)

#print axioms fiber_all_of_two
#print axioms common_from_pairs
#print axioms drop_closed
#print axioms drop_exact
#print axioms restore_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
