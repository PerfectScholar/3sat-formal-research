import ResidualBinaryBankDenialFeedback
import ResidualAffineFrameConsequences

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows touches)
open AffineCertificate (eligible gateAt equation rows extract)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500

def touchesEquation (ends : Nat × Nat) (e : AffineEquation Nat) : Bool :=
  e.vars.any fun v => v == ends.1 || v == ends.2

def exteriorSystem (sys : XORSAT.System) (ends : Nat × Nat) : XORSAT.System :=
  sys.filter fun e => !touchesEquation ends e

theorem covers_exterior {p : Input} {q : Clause Nat} (external : touches p.2 q = false) :
    AffineCertificate.covers (outsideRows p) q = AffineCertificate.covers p.1 q := by
  apply Bool.eq_iff_iff.mpr
  simp only [AffineCertificate.covers,List.any_eq_true]
  constructor
  · rintro ⟨r,used,sub⟩
    exact ⟨r,(List.mem_filter.mp used).1,sub⟩
  · rintro ⟨r,used,sub⟩
    have no : touches p.2 r = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp yes
      have conflict : touches p.2 q = true := List.any_eq_true.mpr
        ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl),hit⟩
      simp [external] at conflict
    exact ⟨r,List.mem_filter.mpr ⟨used,by simp [no]⟩,sub⟩

private theorem gate_geometry (ends : Nat × Nat) {r : Clause Nat} (length : r.length = 3) :
    touchesEquation ends (equation (gateAt r)) = touches ends r ∧
      ∀ q ∈ rows (gateAt r),touches ends q = touches ends r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
  all_goals simp at length
  rcases a with ⟨x,s⟩
  rcases b with ⟨y,t⟩
  rcases c with ⟨z,u⟩
  constructor
  · rfl
  · intro q used
    simp only [gateAt,rows,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> rfl

theorem exterior_extract (p : Input) : exteriorSystem (extract p.1) p.2 = extract (outsideRows p) := by
  have sameEligibility (r : Clause Nat) (off : touches p.2 r = false) : eligible (outsideRows p) r = eligible p.1 r := by
    by_cases length : r.length = 3
    · have agree : (rows (gateAt r)).all (AffineCertificate.covers (outsideRows p)) =
          (rows (gateAt r)).all (AffineCertificate.covers p.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        exact forall_congr' fun q => imp_congr_right fun used => by
          rw [covers_exterior ((gate_geometry p.2 length).2 q used |>.trans off)]
      simp only [eligible,agree]
    · have notThree : (r.length == 3) = false := beq_eq_false_iff_ne.mpr length
      simp only [eligible,notThree,Bool.false_and]
  unfold exteriorSystem extract outsideRows
  rw [List.filter_map,List.filter_filter,List.filter_filter]
  apply congrArg (List.map (equation ∘ gateAt))
  apply List.filter_congr
  intro r _
  by_cases length : r.length = 3
  · have eq := (gate_geometry p.2 length).1
    cases off : touches p.2 r
    · simp only [Function.comp_def,eq,off,Bool.not_false,Bool.and_true]
      exact (sameEligibility r off).symm
    · simp [Function.comp_def,eq,off]
  · have notThree : (r.length == 3) = false := beq_eq_false_iff_ne.mpr length
    simp only [eligible,notThree,Bool.false_and,Bool.and_false]

theorem exteriorSystem_holds {p : Input} {a : Nat → Bool} (model : (outsideRows p).eval a = true) :
    (exteriorSystem (extract p.1) p.2).Holds a := by
  rw [exterior_extract]
  exact AffineCertificate.extract_holds model

def mixedSystem (sys : XORSAT.System) (q : Feedback.Query) : XORSAT.System :=
  sys ++ AffineFrameConsequences.hull q.2

def mixedDenied (sys : XORSAT.System) (q : Feedback.Query) : Bool := !XORSAT.solve (mixedSystem sys q)

theorem mixedDenied_exact (sys : XORSAT.System) (q : Feedback.Query) :
    mixedDenied sys q = true ↔ ¬ XORSAT.Satisfiable (mixedSystem sys q) := by
  simp only [mixedDenied,Bool.not_eq_true',Bool.eq_false_iff,Ne,XORSAT.solve_eq_true_iff]

theorem mixed_sound {sys : XORSAT.System} {q : Feedback.Query} {a : Nat → Bool}
    (sat : sys.Holds a) (thin : ∀ r ∈ q.2,r.length ≤ 2) (model : q.2.eval a = true) :
    mixedDenied sys q = false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  exact (mixedDenied_exact ..).mp rejected ⟨a,(AffineRelativeBasis.holds_append ..).mpr
    ⟨sat,AffineFrameConsequences.hull_holds thin model⟩⟩

def seed (entries : List Entry) (sys : XORSAT.System) (ends : Nat × Nat) : Feedback.State :=
  Feedback.mark (mixedDenied (exteriorSystem sys ends)) (Feedback.prepare entries ends)

def frame (entries : List Entry) (sys : XORSAT.System) (ends : Nat × Nat) : CNF Nat :=
  Feedback.facts (Feedback.close (seed entries sys ends))

theorem seed_keys (entries : List Entry) (sys : XORSAT.System) (ends : Nat × Nat) :
    (seed entries sys ends).map Prod.fst = (Feedback.prepare entries ends).map Prod.fst :=
  Feedback.mark_keys ..

theorem seed_contains {p : Input} {q : Clause Nat} (test : q ∈ tests p.1)
    (blocked : mixedDenied (exteriorSystem (extract p.1) p.2)
      (q,directCore q p ++ Feedback.denialPins q) = true) :
    q ∈ Feedback.facts (seed (cache p.1) (extract p.1) p.2) := by
  let c := directCore q p ++ Feedback.denialPins q
  have listed : (q,c) ∈ (Feedback.prepare (cache p.1) p.2).map Prod.fst := Feedback.prepared_exact.mpr ⟨test,rfl⟩
  obtain ⟨⟨k,on⟩,used,equal⟩ := List.mem_map.mp listed
  change k = (q,c) at equal
  subst k
  exact Feedback.facts_exact.mpr ⟨c,List.mem_map.mpr ⟨((q,c),on),used,by simp [blocked,c]⟩⟩

theorem seed_sound {p : Input} {a : Nat → Bool} (model : (outsideRows p).eval a = true) :
    (Feedback.facts (seed (cache p.1) (extract p.1) p.2)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  obtain ⟨c,seen⟩ := Feedback.facts_exact.mp used
  obtain ⟨⟨k,on⟩,admitted,equality⟩ := List.mem_map.mp seen
  obtain ⟨key,selected⟩ := Prod.mk.inj equality
  change k = (q,c) at key
  subst k
  have noPrior : on = false := by
    obtain ⟨e,_,eq⟩ := List.mem_map.mp admitted
    exact (congrArg Prod.snd eq).symm
  have checked : mixedDenied (exteriorSystem (extract p.1) p.2) (q,c) = true := by
    simpa [noPrior] using selected
  have projected := List.mem_map_of_mem (f := Prod.fst) admitted
  have core := (Feedback.prepared_exact (p := p).mp projected).2
  change c = directCore q p ++ Feedback.denialPins q at core
  subst c
  cases value : q.eval a
  · have binary : ∀ r ∈ directCore q p ++ Feedback.denialPins q,r.length ≤ 2 := by
      intro r hr
      exact (List.mem_append.mp hr).elim (directCore_width q p r) (Feedback.denialPins_width q r)
    have live : (directCore q p ++ Feedback.denialPins q).eval a = true := by
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨directCore_model value model,(Feedback.denialPins_exact q a).mpr value⟩
    exact (Bool.false_ne_true ((mixed_sound (exteriorSystem_holds model) binary live).symm.trans checked)).elim
  · rfl

theorem round_width (p : Input) (n : Nat) :
    ∀ r ∈ Feedback.facts (Feedback.step^[n] (seed (cache p.1) (extract p.1) p.2)),r.length ≤ 2 := by
  intro r used
  obtain ⟨c,listed⟩ := Feedback.facts_exact.mp used
  have key := List.mem_map_of_mem (f := Prod.fst) listed
  rw [Feedback.round_keys,seed_keys] at key
  exact (tests_exact.mp (Feedback.prepared_exact (p := p).mp key).1).1

theorem round_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) (n : Nat) :
    (Feedback.facts (Feedback.step^[n] (seed (cache p.1) (extract p.1) p.2))).eval a = true := by
  induction n with
  | zero => exact seed_sound outer
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    rcases Feedback.facts_step.mp used with old | ⟨c,listed,rejected⟩
    · exact (CNF.eval_eq_true_iff ..).mp ih q old
    · rw [Feedback.round_keys,seed_keys] at listed
      have body := (Feedback.prepared_exact (p := p).mp listed).2
      change c = directCore q p ++ Feedback.denialPins q at body
      subst c
      have no := (Feedback.blocked_exact (Feedback.conditioned_width p q (round_width p n))).mp rejected
      cases value : q.eval a
      · apply (no ⟨a,?_⟩).elim
        simp only [CNF.eval_append,Bool.and_eq_true]
        exact ⟨⟨directCore_model value outer,(Feedback.denialPins_exact q a).mpr value⟩,ih⟩
      · rfl

theorem frame_width (p : Input) : ∀ r ∈ frame (cache p.1) (extract p.1) p.2,r.length ≤ 2 := round_width p _

theorem frame_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) :
    (frame (cache p.1) (extract p.1) p.2).eval a = true := round_sound outer _

theorem frame_closed (p : Input) : Feedback.ClosedUnderDenial p (frame (cache p.1) (extract p.1) p.2) := by
  intro q tested impossible
  let c := directCore q p ++ Feedback.denialPins q
  have listed : (q,c) ∈ (seed (cache p.1) (extract p.1) p.2).map Prod.fst := by
    rw [seed_keys]
    exact Feedback.prepared_exact.mpr ⟨tested,rfl⟩
  exact Feedback.close_complete listed ((Feedback.blocked_exact (Feedback.conditioned_width p q (frame_width p))).mpr impossible)

theorem frame_covers {p : Input} : Feedback.learned (cache p.1) p.2 ⊆ frame (cache p.1) (extract p.1) p.2 :=
  Feedback.learned_least (frame_closed p)

theorem frame_contains_seeds (p : Input) :
    Feedback.facts (seed (cache p.1) (extract p.1) p.2) ⊆ frame (cache p.1) (extract p.1) p.2 :=
  Feedback.facts_round_mono _ _

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine
