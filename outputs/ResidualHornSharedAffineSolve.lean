import ResidualHornSharedAffine

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open SharedClosure (Blocks Job eligible ask ask_exact Trace shared boardModel glue)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (read holds_agree)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (twist twist_holds)

local notation "PinRows" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.pins

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def AffineTrace (b : Mixed) (s : Names) : Prop :=
  ∃ F : Equations, ∀ a, Trace b s a ↔ F.Holds a

def ParityClosed (b : Mixed) (s : Names) : Prop :=
  ∀ {a c d}, Trace b s a → Trace b s c → Trace b s d → Trace b s (twist a c d)

private theorem trace_congr {b : Mixed} {s : Names} {a c : Assignment}
    (agrees : ∀ v ∈ s,a v = c v) : Trace b s a ↔ Trace b s c := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun v hv => (h v hv).trans (agrees v hv)⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun v hv => (h v hv).trans (agrees v hv).symm⟩

theorem affineTrace_iff_parityClosed (b : Mixed) (s : Names) : AffineTrace b s ↔ ParityClosed b s := by
  constructor
  · rintro ⟨F,exactness⟩ a c d ha hc hd
    exact (exactness _).mpr (twist_holds ((exactness _).mp ha) ((exactness _).mp hc) ((exactness _).mp hd))
  · intro closed
    let V := {v : Nat // v ∈ s.toFinset}
    let restrict (a : Assignment) (v : V) := a v.val
    let lift (a : V → Bool) : Assignment := fun v => if h : v ∈ s.toFinset then a ⟨v,h⟩ else false
    let R : Set (V → Bool) := {a | Trace b s (lift a)}
    have factor (a : Assignment) : Trace b s (lift (restrict a)) ↔ Trace b s a :=
      trace_congr fun v hv => by simp only [lift,dite_eq_left (List.mem_toFinset.mpr hv),restrict]
    have liftAdd (a c d : V → Bool) : lift (a+c+d) = twist (lift a) (lift c) (lift d) := by
      funext v
      by_cases hv : v ∈ s.toFinset
      · simp only [lift,twist,dite_eq_left hv,Pi.add_apply]
      · simp only [lift,twist,dite_eq_right hv]; rfl
    have poly : Cslib.Logic.IsPolymorphism (Cslib.parity 3) R := by
      rw [isPolymorphism_parity_iff]
      intro a ha c hc d hd
      change Trace b s (lift (a+c+d))
      rw [liftAdd]
      exact closed ha hc hd
    obtain ⟨F,exactness⟩ := (isPolymorphism_parity_iff_exists_affineSystem R).mp poly
    let castRow (e : AffineEquation V) : Eqn := ⟨e.vars.map Subtype.val,e.rhs⟩
    refine ⟨F.map castRow,fun a => ?_⟩
    have norm (e : AffineEquation V) : (castRow e).Holds a ↔ e.Holds (restrict a) := by
      simp only [castRow,AffineEquation.Holds,List.map_map]
      rfl
    rw [← factor a]
    change restrict a ∈ R ↔ AffineSystem.Holds (F.map castRow) a
    rw [exactness]
    simp only [AffineSystem.Holds,List.forall_mem_map,norm]

theorem hull_represents_iff {cap : Nat} {p : Request} (shape : eligible cap p.1 = true)
    (distinct : p.2.Nodup) :
    (∀ a, (hull cap p).Holds a ↔ Trace p.1 p.2 a) ↔ ParityClosed p.1 p.2 := by
  rw [← affineTrace_iff_parityClosed]
  constructor
  · exact fun describe => ⟨hull cap p,fun a => (describe a).symm⟩
  · rintro ⟨F,describe⟩ a
    obtain ⟨cover,least⟩ := hull_exact shape distinct
    exact ⟨fun on => (describe a).mpr (least F (fun c h => (describe c).mp h) a on),cover a⟩

theorem shared_nodup (bs : Blocks) : (shared bs).Nodup := (List.nodup_dedup _).filter _

def frame (cap : Nat) (p : Job) : Equations := p.1.flatMap fun b => hull cap (b,p.2)

theorem frame_exact (cap : Nat) (p : Job) (a : Assignment) :
    (frame cap p).Holds a ↔ ∀ b ∈ p.1,(hull cap (b,p.2)).Holds a := by
  simp only [frame,AffineSystem.Holds,List.mem_flatMap]
  exact ⟨fun h b hb e he => h e ⟨b,hb,he⟩,by rintro h e ⟨b,hb,he⟩; exact h b hb e he⟩

def askAffine (F : Equations) (ps : Clause Nat) : Bool := XORSAT.solve (PinRows ps ++ F)

theorem askAffine_test (F : Equations) : PinTest (askAffine F) F.Holds := by
  intro ps
  simp only [askAffine,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineRelativeBasis.holds_append,and_comm]

theorem frame_board (cap : Nat) (p : Job) : Board p.2 (frame cap p) := by
  intro e he
  obtain ⟨b,_,used⟩ := List.mem_flatMap.mp he
  exact hull_board cap (b,p.2) e used

def assignment (p : Names × Equations) : Assignment := read (recover (askAffine p.2) p.1)

theorem assignment_holds (p : Names × Equations) (shape : Board p.1 p.2)
    (found : XORSAT.solve p.2 = true) : p.2.Holds (assignment p) := by
  obtain ⟨w,hw,agree⟩ := recover_exact (askAffine_test p.2) found p.1
  exact (holds_agree (fun e he => (shape e he).subset) agree).mp hw

def replay (cap : Nat) (item : Job × Equations) : Bool :=
  let ps := SharedBinary.reads item.1.2 (assignment (item.1.2,item.2))
  item.1.1.all fun b => ask cap b ps

def decideWith (cap : Nat) (item : Job × Equations) : Option Bool :=
  if XORSAT.solve item.2 then
    if replay cap item then some true else none
  else some false

def solve (cap : Nat) (bs : Blocks) : Option Bool :=
  if bs.all (eligible cap) then
    let p := (bs,shared bs)
    decideWith cap (p,frame cap p)
  else none

theorem solve_exact {cap : Nat} {bs : Blocks} {b : Bool} (got : solve cap bs = some b) :
    b = true ↔ ∃ a, boardModel bs a := by
  by_cases allowed : bs.all (eligible cap) = true
  · let p : Job := (bs,shared bs)
    let f := frame cap p
    have shape := List.all_eq_true.mp allowed
    have answer : decideWith cap (p,f) = some b := by simpa [solve,allowed,p,f] using got
    by_cases possible : XORSAT.solve f = true
    · by_cases good : replay cap (p,f) = true
      · have trace (q : Mixed) (hq : q ∈ bs) : Trace q (shared bs) (assignment (shared bs,f)) :=
          (SharedBinary.reads_exact ..).mp ((ask_exact (shape q hq) _).mp (List.all_eq_true.mp good q hq))
        have result : b = true := by simpa [decideWith,possible,good,eq_comm] using answer
        exact ⟨fun _ => glue bs _ trace,fun _ => result⟩
      · simp [decideWith,possible,good] at answer
    · have value : b = false := by simpa [decideWith,possible,eq_comm] using answer
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,ha⟩
      have model : f.Holds a := (frame_exact ..).mpr fun q hq =>
        (hull_exact (p := (q,shared bs)) (shape q hq) (shared_nodup bs)).1 a ⟨a,ha q hq,fun _ _ => rfl⟩
      exact possible ((XORSAT.solve_eq_true_iff _).mpr ⟨a,model⟩)
  · simp [solve,allowed] at got

theorem solve_total_of_parity {cap : Nat} {bs : Blocks}
    (shape : ∀ b ∈ bs,eligible cap b = true)
    (closed : ∀ b ∈ bs,ParityClosed b (shared bs)) : ∃ b, solve cap bs = some b := by
  let p : Job := (bs,shared bs)
  let f := frame cap p
  have allowed : bs.all (eligible cap) = true := List.all_eq_true.mpr shape
  have answer : solve cap bs = decideWith cap (p,f) := by simp [solve,allowed,p,f]
  by_cases possible : XORSAT.solve f = true
  · have good : replay cap (p,f) = true := by
      have model := assignment_holds (p.2,f) (frame_board cap p) possible
      apply List.all_eq_true.mpr
      intro b hb
      exact (ask_exact (shape b hb) _).mpr ((SharedBinary.reads_exact ..).mpr
        (((hull_represents_iff (p := (b,shared bs)) (shape b hb) (shared_nodup bs)).mpr (closed b hb) _).mp
          ((frame_exact ..).mp model b hb)))
    exact ⟨true,by simp [answer,decideWith,possible,good]⟩
  · exact ⟨false,by simp [answer,decideWith,possible]⟩

def run (cap : Nat) (bs : Blocks) : Option Bool :=
  match SharedBinary.run cap bs with
  | some v => some v
  | none => solve cap bs

theorem run_exact {cap : Nat} {bs : Blocks} {b : Bool} (got : run cap bs = some b) :
    b = true ↔ ∃ a, boardModel bs a := by
  cases h : SharedBinary.run cap bs with
  | none => exact solve_exact (by simpa [run,h] using got)
  | some v =>
    have value : v = b := by simpa [run,h] using got
    subst b
    exact SharedBinary.run_exact h

theorem run_extends_binary {cap : Nat} {bs : Blocks} {b : Bool}
    (got : SharedBinary.run cap bs = some b) : run cap bs = some b := by simp [run,got]

theorem run_total_of_parity {cap : Nat} {bs : Blocks}
    (shape : ∀ b ∈ bs,eligible cap b = true)
    (closed : ∀ b ∈ bs,ParityClosed b (shared bs)) : ∃ b, run cap bs = some b := by
  cases h : SharedBinary.run cap bs with
  | none => simpa [run,h] using solve_total_of_parity shape closed
  | some b => exact ⟨b,by simp [run,h]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine
