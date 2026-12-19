import ResidualConsequenceClosureNative
import ResidualPhaseAffineMixedNative

/-! Discharge clauses entailed by the extracted affine core before deciding its private scope. -/
namespace CanonicalResidual.AffineAbsorption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin PhaseJoin.Neighbourhood
open ConsequenceClosure (affineImplies falsifyingEquations)

abbrev State := XORSAT.System × CNF Nat

theorem affineImplies_exact (es : XORSAT.System) (r : Clause Nat) :
    affineImplies es r = true ↔ ∀ a, es.Holds a → r.eval a = true := by
  refine ⟨fun h _ model => ConsequenceClosure.affineImplies_sound h model,?_⟩
  intro h
  unfold affineImplies
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,valid⟩ := (XORSAT.solve_eq_true_iff _).mp yes
  have holds : es.Holds a := fun e he => valid e (List.mem_append_left _ he)
  obtain ⟨l,hr,lit⟩ := (Clause.eval_eq_true_iff ..).mp (h a holds)
  have opposite := valid ⟨[l.1],!l.2⟩ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun k : Literal Nat => (⟨[k.1],!k.2⟩ : AffineEquation Nat)) hr))
  change a l.1 + 0 = !l.2 at opposite
  simp only [add_zero] at opposite
  simp [opposite] at lit

def retain (s : State) : CNF Nat := s.2.filter fun r => !affineImplies s.1 r

theorem retain_exact (s : State) (a : Nat → Bool) (core : s.1.Holds a) :
    (retain s).eval a = true ↔ s.2.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro rest r hr
    cases h : affineImplies s.1 r
    · exact rest r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    · exact (affineImplies_exact _ _).mp h a core
  · intro whole r hr
    exact whole r (List.mem_filter.mp hr).1

def hidden (p : State × List Nat) : List Nat :=
  (XORSAT.labels p.1.1).filter fun v => !p.2.contains v && !(p.1.2.vars.contains v)

def prepare (q : CNF Nat × List Nat) : State × List Nat :=
  let e := MixedAffine.equations q.1
  ((e,retain (e,q.1)),q.2)

def project (p : State × List Nat) : State :=
  (AffineRows.project p.1.1 (hidden p),p.1.2)

def reduce (q : CNF Nat × List Nat) : State := project (prepare q)

private theorem outside_retained {p : State × List Nat} {v : Nat} (h : v ∈ p.1.2.vars) : v ∉ hidden p := by
  simp [hidden,h]

theorem scope {q : CNF Nat × List Nat} {e : AffineEquation Nat} (used : e ∈ (reduce q).1) :
    e.vars ⊆ q.2 ++ (reduce q).2.vars := by
  intro v hv
  let p := prepare q
  have live := (AffineRows.project_board p.1.1 (hidden p) e used).subset hv
  have outside : v ∉ hidden p := fun drop => (AffineRows.project_omits _ _ drop e used) hv
  change v ∈ p.2 ++ p.1.2.vars
  by_contra miss
  apply outside
  exact List.mem_filter.mpr ⟨live,by simpa using miss⟩

theorem reduce_exact (q : CNF Nat × List Nat) (a : Nat → Bool) :
    (reduce q).1.Holds a ∧ (reduce q).2.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside (hidden (prepare q)) b a ∧ q.1.eval b = true := by
  let p := prepare q
  change (AffineRows.project p.1.1 (hidden p)).Holds a ∧ p.1.2.eval a = true ↔ _
  rw [AffineRows.project_exact]
  have original {b : Nat → Bool} (h : q.1.eval b = true) : p.1.1.Holds b := by
    have valid := (MixedAffine.detach_exact (MixedAffine.fromCNF q.1) b).mpr (by simpa using h)
    simpa [p,prepare,MixedAffine.Valid,MixedAffine.detach,MixedAffine.common,MixedAffine.fromCNF] using valid.1
  have rest {b : Nat → Bool} (agrees : Cofactor.AgreesOutside (hidden p) b a) :
      p.1.2.eval b = p.1.2.eval a :=
    CNF.eval_congr (fun v hv => agrees v (outside_retained hv))
  have retained (b : Nat → Bool) (core : p.1.1.Holds b) :
      p.1.2.eval b = true ↔ q.1.eval b = true := retain_exact (p.1.1,q.1) b core
  constructor
  · rintro ⟨⟨b,agrees,core⟩,model⟩
    exact ⟨b,agrees,(retained b core).mp ((rest agrees).trans model)⟩
  · rintro ⟨b,agrees,model⟩
    exact ⟨⟨b,agrees,original model⟩,(rest agrees).symm.trans ((retained b (original model)).mpr model)⟩

theorem reduce_context (q : CNF Nat × List Nat) (frame : CNF Nat) (covered : frame.vars ⊆ q.2) :
    (∃ a, (reduce q).1.Holds a ∧ (reduce q).2.eval a = true ∧ frame.eval a = true) ↔
      (q.1 ++ frame).Satisfiable := by
  have free {v : Nat} (hv : v ∈ frame.vars) : v ∉ hidden (prepare q) := by
    have boundary := covered hv
    simp [hidden,prepare,boundary]
  constructor
  · rintro ⟨a,core,rest,extra⟩
    obtain ⟨b,agrees,original⟩ := (reduce_exact q a).mp ⟨core,rest⟩
    have same : frame.eval b = frame.eval a := CNF.eval_congr (fun _ hv => agrees _ (free hv))
    exact ⟨b,by simp [CNF.eval_append,original,same,extra]⟩
  · rintro ⟨a,model⟩
    obtain ⟨src,extra⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)
    obtain ⟨core,rest⟩ := (reduce_exact q a).mpr ⟨a,fun _ _ => rfl,src⟩
    exact ⟨a,core,rest,extra⟩

theorem retain_project_fixed (q : CNF Nat × List Nat) : retain (reduce q) = (reduce q).2 := by
  unfold retain
  apply List.filter_eq_self.mpr
  intro r hr
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro later
  let p := prepare q
  have early : affineImplies p.1.1 r = true := (affineImplies_exact ..).mpr fun a core =>
    (affineImplies_exact ..).mp later a ((AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,core⟩)
  change r ∈ (q.1.filter fun c => !affineImplies p.1.1 c) at hr
  have stayed := (List.mem_filter.mp hr).2
  change (!affineImplies p.1.1 r) = true at stayed
  simp [early] at stayed

private abbrev G := XORSAT.encoding
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev S := encPair G encCNF
private abbrev B := encPair S N

set_option maxHeartbeats 1200000 in
theorem retain_poly : ComputableInPolyTime retain S encCNF := by
  let input := encPair S R
  have read : ComputableInPolyTime (fun p : State × Clause Nat => (p.1.1,p.2))
      input (encPair G R) := (fst S R).fst'.prod (snd S R)
  have test : ComputableInPolyTime (fun p : State × Clause Nat => !affineImplies p.1.1 p.2)
      input encBool := bool_not.comp (ConsequenceClosure.affineImplies_poly.comp read)
  have rows : ComputableInPolyTime (fun s : State => s.2) S (encList R) := snd G encCNF
  change ComputableInPolyTime (fun s : State => s.2.filter (fun r => !affineImplies s.1 r)) S (encList R)
  exact filterWithInput (test := fun (s : State) (r : Clause Nat) => !affineImplies s.1 r) rows test

set_option maxHeartbeats 1200000 in
theorem hidden_poly : ComputableInPolyTime hidden B N := by
  let read := fst B encNat
  let name := snd B encNat
  have keep := contains (encA := encNat) read.snd' name
  have ordinary := contains (encA := encNat) ((CNF.computableInPolyTime_vars encNat).comp read.fst'.snd') name
  have test := bool_and' (bool_not.comp keep) (bool_not.comp ordinary)
  have names := AffineRows.labels_poly.comp (fst S N).fst'
  exact filterWithInput (test := fun (p : State × List Nat) v =>
    !p.2.contains v && !(p.1.2.vars.contains v)) names test

set_option maxHeartbeats 1200000 in
theorem reduce_poly : ComputableInPolyTime reduce (encPair encCNF N) S := by
  have withCore : ComputableInPolyTime (fun f => (MixedAffine.equations f,f)) encCNF S :=
    MixedAffine.equations_poly.prod id'
  have trim := ((fst G encCNF).prod retain_poly).comp withCore
  have prep : ComputableInPolyTime prepare (encPair encCNF N) B :=
    (trim.comp (fst encCNF N)).prod (snd encCNF N)
  have output : ComputableInPolyTime project B S :=
    (AffineRows.project_poly.comp ((fst S N).fst'.prod hidden_poly)).prod (fst S N).snd'
  exact output.comp prep

end CanonicalResidual.AffineAbsorption
