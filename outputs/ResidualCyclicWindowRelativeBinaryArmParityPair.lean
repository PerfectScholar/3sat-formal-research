import ResidualCyclicWindowRelativeBinaryArmParityHubNative

/-! Project repair demands onto two shared targets. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open FlipNormalization (xor)
open ParityHub (normalized normalized_scope normalized_exact active rhsAt tailAt tail_mem ones Repair)

set_option maxHeartbeats 3400000
set_option maxRecDepth 15500

abbrev Pair := Nat × Nat
abbrev Bits := Bool × Bool

def tail (p : Pair) (e : AffineEquation Nat) : List Nat :=
  tailAt p.2 ⟨tailAt p.1 e,e.rhs⟩

theorem tail_exact (p : Pair) (e : AffineEquation Nat) (v : Nat) :
    v ∈ tail p e ↔ v ∈ e.vars ∧ v ≠ p.1 ∧ v ≠ p.2 := by
  simp only [tail,tail_mem]
  exact and_assoc

theorem tail_nodup {p : Pair} {e : AffineEquation Nat} (nd : e.vars.Nodup) :
    (tail p e).Nodup := (nd.filter _).filter _

def sig (p : Pair) (e : AffineEquation Nat) : Bits := (e.vars.contains p.1,e.vars.contains p.2)
def read (s b : Bits) : Bool := (s.1 && b.1) ^^ (s.2 && b.2)

def sharedAt (K : Rows) (v : Nat) : Bool :=
  K.any fun e => e.vars.contains v && K.any fun f => decide (e ≠ f) && f.vars.contains v

theorem sharedAt_exact (K : Rows) (v : Nat) :
    sharedAt K v = true ↔ ∃ e ∈ K,∃ f ∈ K,e ≠ f ∧ v ∈ e.vars ∧ v ∈ f.vars := by
  simp only [sharedAt,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,ve,f,hf,diff,vf⟩
    exact ⟨e,he,f,hf,diff,ve,vf⟩
  · rintro ⟨e,he,f,hf,diff,ve,vf⟩
    exact ⟨e,he,ve,f,hf,diff,vf⟩

def sharedNames (k : Nat) (K : Rows) : List Nat := (targetNames k).filter (sharedAt K)

def choosePair (k : Nat) (K : Rows) : Option Pair :=
  match sharedNames k K with
  | [p,q] => some (p,q)
  | _ => none

def Separated (p : Pair) (K : Rows) : Prop :=
  ∀ e ∈ K, ∀ f ∈ K, ∀ v ∈ tail p e,v ∈ tail p f → e = f

theorem choosePair_shape {k : Nat} {g : Rows} {p : Pair} (found : choosePair k (normalized k g) = some p) :
    p.1 ≠ p.2 ∧ p.1 ∈ targetNames k ∧ p.2 ∈ targetNames k ∧ Separated p (normalized k g) := by
  unfold choosePair at found
  split at found
  · rename_i x y shape
    obtain rfl := Option.some.inj found
    have nd : (targetNames k).Nodup := List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
    have xAt : x ∈ targetNames k :=
      (List.mem_filter.mp (show x ∈ sharedNames k (normalized k g) by simp [shape])).1
    have yAt : y ∈ targetNames k :=
      (List.mem_filter.mp (show y ∈ sharedNames k (normalized k g) by simp [shape])).1
    have xy : x ≠ y := by
      have d := nd.filter (sharedAt (normalized k g))
      change (sharedNames k (normalized k g)).Nodup at d
      rw [shape] at d
      simpa using d
    refine ⟨xy,xAt,yAt,fun e he f hf v ve vf => ?_⟩
    by_contra diff
    obtain ⟨me,nx,ny⟩ := (tail_exact _ _ _).mp ve
    have inShared : v ∈ sharedNames k (normalized k g) :=
      List.mem_filter.mpr ⟨(normalized_scope k g he).2 me,
        (sharedAt_exact ..).mpr ⟨e,he,f,hf,diff,me,((tail_exact _ _ _).mp vf).1⟩⟩
    rw [shape] at inShared
    rcases List.mem_pair.mp inShared with eq | eq
    · exact nx eq
    · exact ny eq
  · contradiction

private theorem row_cut_pair {e : AffineEquation Nat} (nd : e.vars.Nodup)
    (p : Pair) (b : Bits) (diff : p.1 ≠ p.2) (d : Nat → Bool)
    (hp : d p.1 = b.1) (hq : d p.2 = b.2) :
    e.Holds d ↔ ((tail p e).map d).sum = (e.rhs ^^ read (sig p e) b) := by
  rw [ParityHub.row_cut nd p.1 b.1 d hp]
  let inner : AffineEquation Nat := ⟨tailAt p.1 e,rhsAt p.1 b.1 e⟩
  change inner.Holds d ↔ _
  rw [ParityHub.row_cut (nd.filter _) p.2 b.2 d hq]
  have same : (tailAt p.1 e).contains p.2 = e.vars.contains p.2 := by
    apply Bool.eq_iff_iff.mpr
    simp [tail_mem,Ne.symm diff]
  change ((tail p e).map d).sum = (rhsAt p.1 b.1 e ^^ ((tailAt p.1 e).contains p.2 && b.2)) ↔ _
  rw [same]
  simp only [rhsAt,read,sig,Bool.xor_assoc]

def GoodChoice (k : Nat) (p : Pair) (b : Bits) (K : Rows) (a : Nat → Bool) : Prop :=
  (active k a p.1 = true → b.1 = !a p.1) ∧
  (active k a p.2 = true → b.2 = !a p.2) ∧
    ∀ e ∈ K,(∀ v ∈ tail p e,active k a v = true) →
      ((tail p e).map (fun v => !a v)).sum = (e.rhs ^^ read (sig p e) b)

private theorem choice_directions {k : Nat} {p : Pair} {b : Bits} {K : Rows} (a : Nat → Bool)
    (diff : p.1 ≠ p.2) (apart : Separated p K) (nodup : ∀ e ∈ K,e.vars.Nodup) :
    GoodChoice k p b K a ↔
      ∃ d, K.Holds d ∧ d p.1 = b.1 ∧ d p.2 = b.2 ∧ ∀ v,active k a v = true → d v = !a v := by
  constructor
  · rintro ⟨readP,readQ,all⟩
    have local_ (e : AffineEquation Nat) (he : e ∈ K) := (ParityHub.fill_tail (tail p e)
      (tail_nodup (nodup e he)) (active k a) (fun v => !a v) (e.rhs ^^ read (sig p e) b)).mpr (all e he)
    classical
    let fill (e : AffineEquation Nat) (he : e ∈ K) := Classical.choose (local_ e he)
    have ready (e : AffineEquation Nat) (he : e ∈ K) := Classical.choose_spec (local_ e he)
    let present (v : Nat) : Prop := ∃ e ∈ K,v ∈ tail p e
    let d (v : Nat) : Bool :=
      if v = p.1 then b.1 else if v = p.2 then b.2
      else if h : present v then fill h.choose h.choose_spec.1 v else !a v
    have atP : d p.1 = b.1 := by simp [d]
    have atQ : d p.2 = b.2 := by simp [d,Ne.symm diff]
    have same (e : AffineEquation Nat) (he : e ∈ K) (v : Nat) (hv : v ∈ tail p e) : d v = fill e he v := by
      have yes : present v := ⟨e,he,hv⟩
      have equal := apart yes.choose yes.choose_spec.1 e he v yes.choose_spec.2 hv
      have ⟨_,offP,offQ⟩ := (tail_exact p e v).mp hv
      simp [d,offP,offQ,yes,equal]
    refine ⟨d,?_,atP,atQ,?_⟩
    · intro e he
      apply (row_cut_pair (nodup e he) p b diff d atP atQ).mpr
      rw [List.map_congr_left (same e he)]
      exact (ready e he).2
    · intro v on
      by_cases eq : v = p.1
      · subst v
        exact atP.trans (readP on)
      by_cases eq' : v = p.2
      · subst v
        exact atQ.trans (readQ on)
      by_cases used : present v
      · exact (same used.choose used.choose_spec.1 v used.choose_spec.2).trans
          (((ready used.choose used.choose_spec.1).1) v used.choose_spec.2 on)
      · simp [d,eq,eq',used]
  · rintro ⟨d,holds,hp,hq,activeRead⟩
    refine ⟨fun h => hp.symm.trans (activeRead p.1 h),fun h => hq.symm.trans (activeRead p.2 h),
      fun e he needs => ?_⟩
    exact (ParityHub.fill_tail _ (tail_nodup (nodup e he)) _ _ _).mp
      ⟨d,fun v _ => activeRead v,(row_cut_pair (nodup e he) p b diff d hp hq).mp (holds e he)⟩ needs

theorem repair_choice {k : Nat} {p : Pair} {g : Rows} {a : Nat → Bool}
    (diff : p.1 ≠ p.2) (apart : Separated p (normalized k g)) (ha : g.Holds a) :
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
    refine ⟨(d p.1,d p.2),(choice_directions a diff apart nodup).mpr ?_⟩
    refine ⟨d,valid,rfl,rfl,fun v on => ?_⟩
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
    obtain ⟨d,valid,_,_,reads⟩ := (choice_directions a diff apart nodup).mp choice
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

#print axioms sharedAt_exact
#print axioms choosePair_shape
#print axioms repair_choice

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair
