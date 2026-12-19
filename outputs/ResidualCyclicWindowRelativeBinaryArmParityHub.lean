import ResidualCyclicWindowRelativeBinaryArmGuardRepairNative

/-! Guard-directed repair for parity rows that can share one target. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open FlipNormalization (xor)

set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

def normalized (k : Nat) (g : Rows) : Rows :=
  let ns := targetNames k
  AffineRows.normalize ns (kernel ns g)

private theorem target_nodup (k : Nat) : (targetNames k).Nodup := by
  unfold targetNames
  exact List.nodup_range.map (fun i j h => by omega)

theorem normalized_exact (k : Nat) (g : Rows) (d : Nat → Bool) :
    (normalized k g).Holds d ↔ (SourceKernel.kernel g).Holds (crop (targetNames k) d) := by
  refine Iff.trans ?_ (kernel_exact _ _ _)
  unfold normalized AffineRows.normalize
  rw [AffineRows.trim_eval]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  apply forall₂_congr
  intro e he
  refine AffineRows.canonical_eval e (target_nodup k) ?_ d
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  exact fun _ mem => List.contains_iff_mem.mp (List.mem_filter.mp mem).2

theorem normalized_scope (k : Nat) (g : Rows) {e : AffineEquation Nat} (he : e ∈ normalized k g) :
    e.vars.Nodup ∧ e.vars ⊆ targetNames k := by
  have scope := AffineRows.normalize_board (targetNames k) (kernel (targetNames k) g) e he
  exact ⟨(target_nodup k).sublist scope,scope.subset⟩

def tailAt (p : Nat) (e : AffineEquation Nat) : List Nat := e.vars.filter (· != p)

theorem tail_mem (p : Nat) (e : AffineEquation Nat) (v : Nat) :
    v ∈ tailAt p e ↔ v ∈ e.vars ∧ v ≠ p := by simp [tailAt]

def separated (p : Nat) (K : Rows) : Bool :=
  K.all fun e => K.all fun f => if e = f then true
    else (tailAt p e).all fun v => !(tailAt p f).contains v

theorem separated_exact (p : Nat) (K : Rows) :
    separated p K = true ↔
      ∀ e ∈ K,∀ f ∈ K,∀ v ∈ tailAt p e, v ∈ tailAt p f → e = f := by
  simp only [separated,List.all_eq_true]
  constructor
  · intro h e he f hf v hv hf'
    by_contra diff
    have no := h e he f hf
    rw [ite_eq_right diff] at no
    have ban := List.all_eq_true.mp no v hv
    simp [hf'] at ban
  · intro h e he f hf
    split
    · rfl
    · rename_i diff
      exact List.all_eq_true.mpr fun v hv => by
        have off : v ∉ tailAt p f := fun loc => diff (h e he f hf v hv loc)
        simp [off]

def active (k : Nat) (a : Nat → Bool) (v : Nat) : Bool := a (v-k)
def rhsAt (p : Nat) (b : Bool) (e : AffineEquation Nat) : Bool := e.rhs ^^ (e.vars.contains p && b)
def ones (vs : List Nat) : Bool := (vs.map fun _ => (true : Bool)).sum

theorem xor_sum (vs : List Nat) (a : Nat → Bool) :
    (vs.map (fun v => !a v)).sum = ((vs.map a).sum ^^ ones vs) := by
  have bit (v : Nat) : (!a v) = a v + true := by cases a v <;> rfl
  have eq : (fun v => !a v) = fun v => a v + true := funext bit
  rw [eq,List.sum_map_add]
  rfl

theorem row_cut {e : AffineEquation Nat} (distinct : e.vars.Nodup)
    (p : Nat) (b : Bool) (a : Nat → Bool) (atPivot : a p = b) :
    e.Holds a ↔ ((tailAt p e).map a).sum = rhsAt p b e := by
  have sums (vs : List Nat) (nd : vs.Nodup) :
      (vs.map a).sum = ((vs.filter (· != p)).map a).sum + (vs.contains p && b) := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      obtain ⟨fresh,rd⟩ := List.nodup_cons.mp nd
      by_cases h : v = p
      · subst v
        have uncut : rest.filter (· != p) = rest := List.filter_eq_self.mpr fun w hw => by
          have other : w ≠ p := fun eq => fresh (eq ▸ hw)
          simp [other]
        simp [atPivot,uncut,add_comm]
      · have symm : p ≠ v := Ne.symm h
        simp [h,symm,ih rd,add_assoc]
  simp only [AffineEquation.Holds,rhsAt,tailAt,sums e.vars distinct,Bool.add_eq_xor]
  generalize ((List.filter (· != p) e.vars).map a).sum = x
  generalize (e.vars.contains p && b) = q
  cases x <;> cases q <;> cases e.rhs <;> decide

theorem fill_tail (vs : List Nat) (nd : vs.Nodup) (on want : Nat → Bool) (value : Bool) :
    (∃ d,(∀ v ∈ vs,on v = true → d v = want v) ∧ (vs.map d).sum = value) ↔
      ((∀ v ∈ vs,on v = true) → (vs.map want).sum = value) := by
  constructor
  · rintro ⟨d,agrees,sum⟩ fully
    have same : vs.map d = vs.map want := List.map_congr_left fun v hv => agrees v hv (fully v hv)
    simpa only [same] using sum
  · intro h
    by_cases all : ∀ v ∈ vs,on v = true
    · exact ⟨want,fun _ _ _ => rfl,h all⟩
    · have hole : ∃ v ∈ vs,on v ≠ true := by
        by_contra denied
        exact all (fun v mem => Classical.byContradiction fun off => denied ⟨v,mem,off⟩)
      obtain ⟨v,mem,off⟩ := hole
      let tweak := (vs.map want).sum + value
      let bias (w : Nat) : Bool := (decide (w = v)) * tweak
      let d (w : Nat) : Bool := want w + bias w
      refine ⟨d,fun w _ yes => ?_,?_⟩
      · have different : w ≠ v := fun eq => off (eq ▸ yes)
        have noBias : (false : Bool) * tweak = 0 := by cases tweak <;> rfl
        simp [d,bias,different,noBias]
      · have counts : ((vs.map fun w => decide (w = v)).sum) = true := by
          change XORSAT.coefficient vs v = true
          rw [AffineRows.coefficient_mem vs nd]
          exact List.contains_iff_mem.mpr mem
        have bsum : (vs.map bias).sum = tweak := by
          change (vs.map (fun w => decide (w = v) * tweak)).sum = tweak
          cases ht : tweak
          · have eq : (fun w => (decide (w = v) : Bool) * false) = fun _ => false := by
              funext w
              cases decide (w = v) <;> rfl
            rw [eq]
            have zero (xs : List Nat) : ((xs.map fun _ => (false : Bool)).sum) = false := by
              induction xs with
              | nil => rfl
              | cons _ rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl
            exact zero vs
          · have eq : (fun w => (decide (w = v) : Bool) * true) = fun w => decide (w = v) := by
              funext w
              cases decide (w = v) <;> rfl
            rw [eq,counts]
        change (vs.map (fun w => want w + bias w)).sum = value
        rw [List.sum_map_add,bsum]
        change (vs.map want).sum + ((vs.map want).sum + value) = value
        cases (vs.map want).sum <;> cases value <;> rfl

def GoodChoice (k p : Nat) (b : Bool) (K : Rows) (a : Nat → Bool) : Prop :=
  (active k a p = true → b = !a p) ∧
    ∀ e ∈ K,(∀ v ∈ tailAt p e,active k a v = true) →
      ((tailAt p e).map (fun v => !a v)).sum = rhsAt p b e

private theorem choice_directions {k p : Nat} {b : Bool} {K : Rows} (a : Nat → Bool)
    (apart : separated p K = true) (nodup : ∀ e ∈ K,e.vars.Nodup) :
    GoodChoice k p b K a ↔
      ∃ d, K.Holds d ∧ d p = b ∧ ∀ v,active k a v = true → d v = !a v := by
  constructor
  · rintro ⟨readPivot,all⟩
    have local_ (e : AffineEquation Nat) (he : e ∈ K) := (fill_tail (tailAt p e)
      ((nodup e he).filter _) (active k a) (fun v => !a v) (rhsAt p b e)).mpr (all e he)
    classical
    let fill (e : AffineEquation Nat) (he : e ∈ K) : Nat → Bool := Classical.choose (local_ e he)
    have ready (e : AffineEquation Nat) (he : e ∈ K) := Classical.choose_spec (local_ e he)
    let present (v : Nat) : Prop := ∃ e ∈ K,v ∈ tailAt p e
    let d (v : Nat) : Bool :=
      if v = p then b else if h : present v then fill h.choose h.choose_spec.1 v else !a v
    have pivot : d p = b := by simp [d]
    have same (e : AffineEquation Nat) (he : e ∈ K) (v : Nat) (hv : v ∈ tailAt p e) : d v = fill e he v := by
      have yes : present v := ⟨e,he,hv⟩
      have equal := (separated_exact p K).mp apart yes.choose yes.choose_spec.1 e he v yes.choose_spec.2 hv
      have miss := ((tail_mem p e v).mp hv).2
      simp [d,miss,yes,equal]
    refine ⟨d,?_,pivot,?_⟩
    · intro e he
      apply (row_cut (nodup e he) p b d pivot).mpr
      rw [List.map_congr_left (same e he)]
      exact (ready e he).2
    · intro v on
      by_cases eq : v = p
      · subst v
        exact pivot.trans (readPivot on)
      by_cases used : present v
      · exact (same used.choose used.choose_spec.1 v used.choose_spec.2).trans
          (((ready used.choose used.choose_spec.1).1) v used.choose_spec.2 on)
      · simp [d,eq,used]
  · rintro ⟨d,holds,pivot,activeRead⟩
    refine ⟨fun h => pivot.symm.trans (activeRead p h),fun e he needs => ?_⟩
    exact (fill_tail _ ((nodup e he).filter _) _ _ _).mp
      ⟨d,fun v _ => activeRead v,(row_cut (nodup e he) p b d pivot).mp (holds e he)⟩ needs

def Repair (k : Nat) (g : Rows) (a : Nat → Bool) : Prop :=
  ∃ c, Cofactor.AgreesOutside (targetNames k) c a ∧ g.Holds c ∧ (board k).eval c = true

theorem repair_choice {k p : Nat} {g : Rows} {a : Nat → Bool} (_present : p ∈ targetNames k)
    (apart : separated p (normalized k g) = true) (ha : g.Holds a) :
    Repair k g a ↔ ∃ b, GoodChoice k p b (normalized k g) a := by
  let ns := targetNames k
  let K := normalized k g
  have nodup (e : AffineEquation Nat) (he : e ∈ K) := (normalized_scope k g he).1
  have outside_guard (i : Nat) (hi : i < k) : i ∉ ns :=
    fun hit => by have localBound := ((targetNames_exact k i).mp hit).1; omega
  constructor
  · rintro ⟨c,agree,model,yes⟩
    let d (v : Nat) := if v ∈ ns then xor a c v else !a v
    have cropped : crop ns d = xor a c := by
      funext v
      by_cases hv : v ∈ ns
      · simp [crop,d,hv]
      · simp [crop,d,hv,FlipNormalization.xor,agree v hv]
    have valid : K.Holds d := (normalized_exact k g d).mpr
      (cropped.symm ▸ (SourceKernel.kernel_xor_exact ha c).mpr model)
    refine ⟨d p,(choice_directions a apart nodup).mpr ?_⟩
    refine ⟨d,valid,rfl,fun v on => ?_⟩
    by_cases hv : v ∈ ns
    · obtain ⟨low,high⟩ := (targetNames_exact k v).mp hv
      have bound : v-k < k := by omega
      have reading := (agree (v-k) (outside_guard _ bound)).trans on
      have value := (board_exact k c).mp yes (v-k) bound reading
      have eq : k+(v-k) = v := by omega
      rw [eq] at value
      simp [d,FlipNormalization.xor,hv,value]
    · simp [d,hv]
  · rintro ⟨b,choice⟩
    obtain ⟨d,valid,_,reads⟩ := (choice_directions a apart nodup).mp choice
    let c := xor a (crop ns d)
    have agrees : Cofactor.AgreesOutside ns c a := fun v hv => by simp [c,crop,hv,FlipNormalization.xor]
    refine ⟨c,agrees,?_,(board_exact k c).mpr ?_⟩
    · have mapBack : xor a c = crop ns d := by
        funext v
        change (a v ^^ (a v ^^ crop ns d v)) = crop ns d v
        cases a v <;> cases crop ns d v <;> rfl
      exact (SourceKernel.kernel_xor_exact ha c).mp (mapBack.symm ▸ (normalized_exact k g d).mp valid)
    · intro i hi activeIn
      have baseline := (agrees i (outside_guard i hi)).symm.trans activeIn
      have hv : k+i ∈ ns := (targetNames_exact ..).mpr (by omega)
      have on : active k a (k+i) = true := by simpa [active] using baseline
      have hit := reads (k+i) on
      change (a (k+i) ^^ crop ns d (k+i)) = true
      rw [crop,ite_eq_left (List.contains_iff_mem.mpr hv),hit]
      cases a (k+i) <;> rfl

def badRow (k p : Nat) (b : Bool) (e : AffineEquation Nat) : Rows :=
  let vs := tailAt p e
  ⟨vs,!(rhsAt p b e ^^ ones vs)⟩ :: vs.map (fun v => pin (v-k) true)

theorem badRow_exact (k p : Nat) (b : Bool) (e : AffineEquation Nat) (a : Nat → Bool) :
    (badRow k p b e).Holds a ↔
      (∀ v ∈ tailAt p e,active k a v = true) ∧
      ((tailAt p e).map (fun v => !a v)).sum ≠ rhsAt p b e := by
  let vs := tailAt p e
  let r : AffineEquation Nat := ⟨vs,!(rhsAt p b e ^^ ones vs)⟩
  have headExact : r.Holds a ↔ (vs.map (fun v => !a v)).sum ≠ rhsAt p b e := by
    change (vs.map a).sum = !(rhsAt p b e ^^ ones vs) ↔ _
    rw [xor_sum]
    generalize (vs.map a).sum = x
    generalize rhsAt p b e = y
    generalize ones vs = z
    cases x <;> cases y <;> cases z <;> decide
  change (∀ q ∈ r :: vs.map (fun v => pin (v-k) true),q.Holds a) ↔ _
  simp only [List.forall_mem_cons,List.forall_mem_map,pin_exact,active,headExact,and_comm]
  rfl


def failures (k p : Nat) (b : Bool) (K : Rows) : List Rows :=
  [pin (p-k) true,pin p b] :: K.map (badRow k p b)

theorem failure_exact (k p : Nat) (b : Bool) (K : Rows) (a : Nat → Bool) :
    (∃ bad ∈ failures k p b K,bad.Holds a) ↔ ¬ GoodChoice k p b K a := by
  classical
  have pivotBad : AffineSystem.Holds [pin (p-k) true,pin p b] a ↔
      active k a p = true ∧ b ≠ !a p := by
    have badBit : a p = b ↔ b ≠ !a p := by cases a p <;> cases b <;> decide
    simp only [AffineSystem.Holds,List.forall_mem_cons,pin_exact,active,badBit]
    simp
  simp only [failures,GoodChoice,List.mem_cons,List.mem_map]
  constructor
  · rintro ⟨q,rfl | ⟨e,he,rfl⟩,bad⟩ good
    · have fail := pivotBad.mp bad
      exact fail.2 (good.1 fail.1)
    · have fail := (badRow_exact k p b e a).mp bad
      exact fail.2 (good.2 e he fail.1)
  · intro bad
    by_cases ready : active k a p = true → b = !a p
    · have stop : ∃ e ∈ K,(∀ v ∈ tailAt p e,active k a v = true) ∧
          ((tailAt p e).map (fun v => !a v)).sum ≠ rhsAt p b e := by
        by_contra no
        exact bad ⟨ready,fun e he h => Classical.byContradiction fun diff => no ⟨e,he,h,diff⟩⟩
      obtain ⟨e,he,stop⟩ := stop
      exact ⟨_,Or.inr ⟨e,he,rfl⟩,(badRow_exact k p b e a).mpr stop⟩
    · have pair : active k a p = true ∧ b ≠ !a p := by tauto
      exact ⟨_,Or.inl rfl,pivotBad.mpr pair⟩

def incompatible (g left right : Rows) : Bool := !XORSAT.solve (g ++ (left ++ right))

theorem incompatible_exact (g left right : Rows) :
    incompatible g left right = true ↔ ¬ ∃ a,g.Holds a ∧ left.Holds a ∧ right.Holds a := by
  simp [incompatible,Bool.eq_false_iff,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append]

def noCross (g : Rows) (zero one : List Rows) : Bool :=
  zero.all fun left => one.all fun right => incompatible g left right

theorem noCross_exact (k p : Nat) (K g : Rows) :
    noCross g (failures k p false K) (failures k p true K) = true ↔
      ∀ a,g.Holds a → ∃ b,GoodChoice k p b K a := by
  simp only [noCross,List.all_eq_true,incompatible_exact]
  constructor
  · intro safe a ha
    by_cases zero : GoodChoice k p false K a
    · exact ⟨false,zero⟩
    · by_cases one : GoodChoice k p true K a
      · exact ⟨true,one⟩
      · obtain ⟨left,hl,hBad⟩ := (failure_exact k p false K a).mpr zero
        obtain ⟨right,hr,hOther⟩ := (failure_exact k p true K a).mpr one
        exact (safe left hl right hr ⟨a,ha,hBad,hOther⟩).elim
  · rintro safe left hl right hr ⟨a,ha,badL,badR⟩
    obtain ⟨b,good⟩ := safe a ha
    cases b
    · exact (failure_exact k p false K a).mp ⟨left,hl,badL⟩ good
    · exact (failure_exact k p true K a).mp ⟨right,hr,badR⟩ good

def safeAt (k p : Nat) (K g : Rows) : Bool :=
  separated p K && noCross g (failures k p false K) (failures k p true K)

def admitted (k : Nat) (g : Rows) : Bool :=
  let K := normalized k g
  (targetNames k).any (fun p => safeAt k p K g)

theorem admitted_exact {k : Nat} {g : Rows} :
    admitted k g = true ↔
      (∃ p ∈ targetNames k,separated p (normalized k g) = true) ∧
      (∀ a,g.Holds a → Repair k g a) := by
  unfold admitted
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,ok⟩
    obtain ⟨hsep,nocross⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨p,hp,hsep⟩,fun a ha =>
      (repair_choice hp hsep ha).mpr ((noCross_exact k p _ g).mp nocross a ha)⟩
  · rintro ⟨⟨p,hp,hsep⟩,all⟩
    exact ⟨p,hp,Bool.and_eq_true_iff.mpr ⟨hsep,
      (noCross_exact k p _ g).mpr fun a ha => (repair_choice hp hsep ha).mp (all a ha)⟩⟩

theorem erase_with_exterior {k : Nat} {g : Rows} (yes : admitted k g = true) {f : CNF Nat}
    (outside : ∀ v ∈ f.vars,v ∉ targetNames k) : Satisfiable (g,board k ++ f) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,rows,ordinary⟩
    have conjunct : ((board k).eval a && f.eval a) = true := by
      simpa only [CNF.eval_append] using ordinary
    exact ⟨a,rows,(Bool.and_eq_true_iff.mp conjunct).2⟩
  · rintro ⟨a,rows,ordinary⟩
    obtain ⟨b,agree,hb,ok⟩ := (admitted_exact.mp yes).2 a rows
    have same : f.eval b = f.eval a := CNF.eval_congr (fun v hv => agree v (outside v hv))
    exact ⟨b,hb,by simp [CNF.eval_append,ok,same,ordinary]⟩

def attempt (s : State) : Option Bool :=
  let k := s.2.length
  if s.2 = board k then
    if admitted k s.1 then some (XORSAT.solve s.1) else none
  else none

theorem attempt_exact {s : State} {b : Bool} (out : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  let k := s.2.length
  dsimp only [attempt] at out
  split at out
  · rename_i shape
    split at out
    · rename_i yes
      change s.2 = board k at shape
      have same : Satisfiable s ↔ Satisfiable (s.1,board k ++ []) := by
        obtain ⟨g,f⟩ := s
        dsimp only at shape ⊢
        rw [shape,List.append_nil]
      have aff : XORSAT.Satisfiable s.1 ↔ Satisfiable (s.1, ([] : CNF Nat)) := by
        simp [XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
      have emptyOutside : ∀ v ∈ CNF.vars ([] : CNF Nat), v ∉ targetNames k := by
        intro v hv
        obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp hv
        exact (List.not_mem_nil hr).elim
      have erase := erase_with_exterior yes emptyOutside
      rw [← Option.some.inj out,XORSAT.solve_eq_true_iff]
      exact aff.trans (erase.symm.trans same.symm)
    · contradiction
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt s).orElse (fun _ => GuardRepair.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => GuardRepair.solveMixed_exact) out

#print axioms normalized_exact
#print axioms separated_exact
#print axioms repair_choice
#print axioms badRow_exact
#print axioms failure_exact
#print axioms noCross_exact
#print axioms admitted_exact
#print axioms erase_with_exterior
#print axioms attempt_exact
#print axioms solveMixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub
