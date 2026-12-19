import ResidualHornSharedClosure
import ResidualBinaryComponentInterfaceObstruction
import ResidualConsequenceClosure

/-! Learn the width-two consequences of each shared trace directly from local
extension queries. The global candidate is verified against the original blocks. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedClosure (Blocks boardModel shared eligible ask ask_exact localModel Trace glue)
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords length_shortWords_succ)
open PinSummary.ExteriorScope.BinaryComponentInterface
  (majority majority_pairwise_extension binary_cnf_majority)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def patterns (s : Names) : List (Clause Nat) := shortWords (signedNames s) 2

theorem patterns_count (s : Names) : (patterns s).length = 1 + 2*s.length*(1 + 2*s.length) := by
  have twice : (signedNames s).length = 2*s.length := by
    induction s with
    | nil => rfl
    | cons v s ih => simp [signedNames,List.length_flatMap,Nat.mul_add] at ih ⊢; omega
  rw [patterns,length_shortWords_succ,length_shortWords_succ,twice]
  simp [shortWords]

def denial (pins : Clause Nat) : Clause Nat := pins.map Std.Sat.Literal.negate

theorem denial_false (pins : Clause Nat) (a : Assignment) :
    (denial pins).eval a = false ↔ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [denial,Clause.eval_eq_false_iff,List.forall_mem_map]
  change (∀ l ∈ pins,a l.1 = !(!l.2)) ↔ _
  simp only [Bool.not_not]

def envelope (cap : Nat) (b : Mixed) (s : Names) : CNF Nat :=
  ((patterns s).filter fun pins => !ask cap b pins).map denial

theorem envelope_binary (cap : Nat) (b : Mixed) (s : Names) :
    ∀ c ∈ envelope cap b s,c.length ≤ 2 := by
  intro c hc
  obtain ⟨pins,hp,rfl⟩ := List.mem_map.mp hc
  simpa only [denial,List.length_map] using (mem_shortWords.mp (List.mem_filter.mp hp).1).1

def localFits (b : Mixed) (s : Names) (a : Assignment) : Prop :=
  ∀ t : Names, t ⊆ s → t.length ≤ 2 →
    ∃ w, MixedHolds b w ∧ ∀ v ∈ t,w v = a v

theorem envelope_exact {cap : Nat} {b : Mixed} (shape : eligible cap b = true)
    (s : Names) (a : Assignment) : (envelope cap b s).eval a = true ↔ localFits b s a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model t sub short
    let pins := t.map fun v => (v,a v)
    have offered : pins ∈ patterns s := mem_shortWords.mpr ⟨by simpa [pins] using short,by
      intro l hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact signedNames_mem.mpr (sub hv)⟩
    have openQuery : ask cap b pins = true := by
      apply Bool.eq_true_of_not_eq_false
      intro no
      have inEnvelope : denial pins ∈ envelope cap b s :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨offered,by simp [no]⟩)
      have hit := model _ inEnvelope
      rw [(denial_false ..).mpr (by simp [pins])] at hit
      contradiction
    obtain ⟨w,hw,agrees⟩ := (ask_exact shape _).mp openQuery
    exact ⟨w,hw,fun v hv => agrees (v,a v) (List.mem_map_of_mem hv)⟩
  · intro model c hc
    obtain ⟨pins,hp,rfl⟩ := List.mem_map.mp hc
    obtain ⟨offered,denied⟩ := List.mem_filter.mp hp
    obtain ⟨short,sub⟩ := mem_shortWords.mp offered
    have within : pins.map Prod.fst ⊆ s := by
      intro v hv
      obtain ⟨⟨u,k⟩,hu,rfl⟩ := List.mem_map.mp hv
      exact signedNames_mem.mp (sub hu)
    obtain ⟨w,hw,agrees⟩ := model (pins.map Prod.fst) within (by simpa using short)
    apply Bool.eq_true_of_not_eq_false
    intro rejects
    have readBack := (denial_false ..).mp rejects
    have yes := (ask_exact shape pins).mpr ⟨w,hw,fun l hl =>
      (agrees l.1 (List.mem_map_of_mem hl)).trans (readBack l hl)⟩
    simp [yes] at denied

def MajorityClosed (b : Mixed) (s : Names) : Prop :=
  ∀ {a c d}, Trace b s a → Trace b s c → Trace b s d → Trace b s (majority a c d)

theorem envelope_contains_trace {cap : Nat} {b : Mixed} {s : Names} {a : Assignment}
    (shape : eligible cap b = true) (h : Trace b s a) : (envelope cap b s).eval a = true := by
  obtain ⟨w,hw,agrees⟩ := h
  exact (envelope_exact shape ..).mpr fun _ sub _ => ⟨w,hw,fun v hv => agrees v (sub hv)⟩

theorem trace_of_envelope {cap : Nat} {b : Mixed} {s : Names} {a : Assignment}
    (shape : eligible cap b = true) (closed : MajorityClosed b s)
    (model : (envelope cap b s).eval a = true) : Trace b s a := by
  obtain ⟨c,⟨w,hw,wc⟩,ca⟩ := majority_pairwise_extension (rel := Trace b s)
    (fun ha hc hd => closed ha hc hd) a s (by
    intro t sub small
    obtain ⟨w,hw,agree⟩ := (envelope_exact shape s a).mp model t sub small
    exact ⟨w,⟨w,hw,fun _ _ => rfl⟩,agree⟩)
  exact ⟨w,hw,fun v hv => (wc v hv).trans (ca v hv)⟩

theorem envelope_represents_iff {cap : Nat} {b : Mixed} {s : Names}
    (shape : eligible cap b = true) :
    (∀ a, (envelope cap b s).eval a = true ↔ Trace b s a) ↔ MajorityClosed b s := by
  constructor
  · intro exactness a c d ha hc hd
    exact (exactness _).mp (binary_cnf_majority (envelope_binary cap b s)
      ((exactness a).mpr ha) ((exactness c).mpr hc) ((exactness d).mpr hd))
  · exact fun closed a => ⟨trace_of_envelope shape closed,envelope_contains_trace shape⟩

def frame (cap : Nat) (p : SharedClosure.Job) : CNF Nat :=
  (p.1.flatMap fun b => envelope cap b p.2).dedup

theorem frame_binary (cap : Nat) (p : SharedClosure.Job) :
    ∀ c ∈ frame cap p,c.length ≤ 2 := by
  intro c hc
  obtain ⟨b,_,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hc)
  exact envelope_binary cap b p.2 c here

theorem frame_eval (cap : Nat) (p : SharedClosure.Job) (a : Assignment) :
    (frame cap p).eval a = true ↔ ∀ b ∈ p.1,(envelope cap b p.2).eval a = true := by
  simp only [CNF.eval_eq_true_iff,frame,List.mem_dedup,List.mem_flatMap]
  exact ⟨fun h _ hb c hc => h c ⟨_,hb,hc⟩,by rintro h c ⟨b,hb,hc⟩; exact h b hb c hc⟩

def reads (s : Names) (a : Assignment) : Clause Nat := s.map fun v => (v,a v)

theorem reads_exact (b : Mixed) (s : Names) (a : Assignment) :
    localModel b (reads s a) ↔ Trace b s a := by
  simp [localModel,reads,Trace]

def replay (cap : Nat) (item : SharedClosure.Job × CNF Nat) : Bool :=
  let pins := reads item.1.2 (TwoSAT.assignment item.2)
  item.1.1.all fun b => ask cap b pins

def decideWith (cap : Nat) (item : SharedClosure.Job × CNF Nat) : Option Bool :=
  if TwoSAT.solve item.2 then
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
  · let p : SharedClosure.Job := (bs,shared bs)
    let f := frame cap p
    have shape := List.all_eq_true.mp allowed
    have answer : decideWith cap (p,f) = some b := by simpa [solve,allowed,p,f] using got
    by_cases possible : TwoSAT.solve f = true
    · by_cases good : replay cap (p,f) = true
      · have trace (q : Mixed) (hq : q ∈ bs) : Trace q (shared bs) (TwoSAT.assignment f) :=
          (reads_exact ..).mp ((ask_exact (shape q hq) _).mp (List.all_eq_true.mp good q hq))
        have result : b = true := by simpa [decideWith,possible,good,eq_comm] using answer
        exact ⟨fun _ => glue bs _ trace,fun _ => result⟩
      · simp [decideWith,possible,good] at answer
    · have value : b = false := by simpa [decideWith,possible,eq_comm] using answer
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,ha⟩
      have model : f.eval a = true := (frame_eval ..).mpr fun q hq =>
        envelope_contains_trace (shape q hq) ⟨a,ha q hq,fun _ _ => rfl⟩
      exact possible ((TwoSAT.solve_eq_true_iff_mem _).mpr ((mem_TwoSAT ..).mpr
        ⟨frame_binary cap p,⟨a,model⟩⟩))
  · simp [solve,allowed] at got

theorem solve_total_of_majority {cap : Nat} {bs : Blocks}
    (shape : ∀ b ∈ bs,eligible cap b = true)
    (closed : ∀ b ∈ bs,MajorityClosed b (shared bs)) : ∃ b, solve cap bs = some b := by
  let p : SharedClosure.Job := (bs,shared bs)
  let f := frame cap p
  have allowed : bs.all (eligible cap) = true := List.all_eq_true.mpr shape
  have answer : solve cap bs = decideWith cap (p,f) := by simp [solve,allowed,p,f]
  by_cases possible : TwoSAT.solve f = true
  · have good : replay cap (p,f) = true := by
      have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem _).mp possible)
      apply List.all_eq_true.mpr
      intro b hb
      exact (ask_exact (shape b hb) _).mpr ((reads_exact ..).mpr
        (trace_of_envelope (shape b hb) (closed b hb) ((frame_eval ..).mp model b hb)))
    exact ⟨true,by simp [answer,decideWith,possible,good]⟩
  · exact ⟨false,by simp [answer,decideWith,possible]⟩

def run (cap : Nat) (bs : Blocks) : Option Bool :=
  match SharedClosure.solve cap bs with
  | some v => some v
  | none => solve cap bs

theorem run_exact {cap : Nat} {bs : Blocks} {b : Bool} (got : run cap bs = some b) :
    b = true ↔ ∃ a, boardModel bs a := by
  cases h : SharedClosure.solve cap bs with
  | none => exact solve_exact (by simpa [run,h] using got)
  | some v =>
    have value : v = b := by simpa [run,h] using got
    subst b
    exact SharedClosure.solve_exact h

theorem run_extends_meet {cap : Nat} {bs : Blocks} {b : Bool}
    (got : SharedClosure.solve cap bs = some b) : run cap bs = some b := by
  simp [run,got]

theorem run_total_of_majority {cap : Nat} {bs : Blocks}
    (shape : ∀ b ∈ bs,eligible cap b = true)
    (closed : ∀ b ∈ bs,MajorityClosed b (shared bs)) : ∃ b, run cap bs = some b := by
  cases h : SharedClosure.solve cap bs with
  | none => simpa [run,h] using solve_total_of_majority shape closed
  | some b => exact ⟨b,by simp [run,h]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedBinary
