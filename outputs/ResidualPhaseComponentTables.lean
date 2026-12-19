import ResidualPhaseComponents
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-! Bounded component tables retain the four shared phase indices. -/
namespace CanonicalResidual.PhaseProfiles.ComponentPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input phase)
open TwoTerminal (Names)

def factor (f : CNF Nat) (b : Names) : CNF Nat :=
  if b.isEmpty then f.filter List.isEmpty else TwoTerminal.localRows f b

theorem factor_names {k : Nat} {p : Input} (yes : ready k p = true)
    {b : Names} (hb : b ∈ blocks k p) {f : CNF Nat} (hf : f ∈ JointPivot.pool p) :
    (factor f b).vars ⊆ b := by
  intro v hv
  obtain ⟨r,hr,s,literal⟩ := CNF.mem_vars.mp hv
  cases b with
  | nil =>
    have empty : r = [] := List.isEmpty_iff.mp (List.mem_filter.mp hr).2
    exact (List.not_mem_nil (empty ▸ literal)).elim
  | cons x xs =>
    have localRow : r ∈ TwoTerminal.localRows f (x :: xs) := hr
    obtain ⟨inside,l,used,inB⟩ := TwoTerminal.mem_local.mp localRow
    have raw := row_in_union hf inside
    have hit : r ∈ TwoTerminal.localRows (unionRows p) (x :: xs) :=
      TwoTerminal.mem_local.mpr ⟨raw,l,used,inB⟩
    have off := avoids (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,raw,s,literal⟩))
    exact (block_closed yes hb r hit (v,s) literal).resolve_right (fun h => h.elim off.1 off.2)

theorem factor_eval {k : Nat} {p : Input} {f : CNF Nat} (hf : f ∈ JointPivot.pool p)
    (a : Nat → Bool) : f.eval a = true ↔ ∀ b ∈ blocks k p, (factor f b).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro h b _ r hr
    cases b with
    | nil => exact h r (List.mem_filter.mp hr).1
    | cons x xs => exact h r (TwoTerminal.mem_local.mp hr).1
  · intro h r hr
    cases r with
    | nil =>
      exact h [] List.mem_cons_self [] (by simp [factor,hr])
    | cons l rs =>
      have active : l.1 ∈ (unionRows p).distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,row_in_union hf hr,l.2,List.mem_cons_self⟩)
      obtain ⟨b,hb,seen⟩ := block_cover (k := k) active
      cases b with
      | nil => exact (List.not_mem_nil seen).elim
      | cons x xs =>
        exact h _ hb _ (TwoTerminal.mem_local.mpr ⟨hr,l,List.mem_cons_self,seen⟩)

private def tests : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (tests k).map (false :: ·) ++ (tests k).map (true :: ·)

private theorem tests_mem {k : Nat} {w : List Bool} : w ∈ tests k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [tests]
  | succ k ih =>
    cases w with
    | nil => simp [tests]
    | cons b tail =>
      cases b <;> simp [tests,ih]

private theorem tests_length (k : Nat) : (tests k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tests,List.length_append,List.length_map,ih,pow_succ,Nat.mul_two]

def phaseBits (i : Fin 4) : Bool × Bool := (i.val ≥ 2,i.val % 2 == 1)

theorem phaseBits_complete (x y : Bool) : ∃ i, phaseBits i = (x,y) := by
  cases x <;> cases y
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private abbrev Probe := (Bool × Bool) × List Bool

private def probes (k : Nat) : List Probe :=
  TwoTerminal.bits.flatMap fun e => (tests k).map fun w => (e,w)

def bitAt (b : Names) (w : List Bool) (v : Nat) : Bool := w.getD (b.idxOf v) false

private def run (p : Input) (b : Names) (probe : Probe) : Bool :=
  (factor (phase p probe.1.1 probe.1.2) b).eval (bitAt b probe.2)

private def raw (k : Nat) (p : Input) (b : Names) : List Bool := (probes k).map (run p b)

private def pack : Nat → List Bool → Nat
  | 0, _ => 0
  | n+1, bits => (bits.headD false).toNat + 2 * pack n bits.tail

private def unpack : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, v => (v % 2 == 1) :: unpack n (v / 2)

private theorem pack_bound (n : Nat) (bits : List Bool) : pack n bits < 2^n := by
  induction n generalizing bits with
  | zero => simp [pack]
  | succ n ih =>
    have small := ih bits.tail
    cases h : bits.headD false <;> simp only [pack,h,Bool.toNat_false,Bool.toNat_true,pow_succ] <;> omega

private theorem unpack_pack (bits : List Bool) : unpack bits.length (pack bits.length bits) = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.length_cons,pack,unpack,List.headD_cons,List.tail_cons]
    have quotient : (bit.toNat + 2 * pack bits.length bits) / 2 = pack bits.length bits := by
      cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have remainder : (bit.toNat + 2 * pack bits.length bits) % 2 = bit.toNat := by
      cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    rw [quotient,remainder,ih]
    cases bit <;> rfl

def bound (k : Nat) : Nat := 2^(probes k).length

theorem code_alphabet_size (k : Nat) : bound k = 2^(4*2^k) := by
  simp [bound,probes,TwoTerminal.bits,tests_length,Nat.mul_comm,Nat.add_assoc,Nat.mul_succ,Nat.succ_mul]

def code (k : Nat) (p : Input) (b : Names) : Nat := pack (probes k).length (raw k p b)

def decode (k : Nat) : PhaseCode k :=
  fun code i a => (unpack (probes k).length code).getD ((probes k).idxOf (phaseBits i,List.ofFn a)) false

theorem code_bound (k : Nat) (p : Input) (b : Names) : code k p b < bound k :=
  pack_bound _ _

theorem code_eval (k : Nat) (p : Input) (b : Names) (i : Fin 4) (a : Fin k → Bool) :
    decode k (code k p b) i a =
      (factor (phase p (phaseBits i).1 (phaseBits i).2) b).eval (bitAt b (List.ofFn a)) := by
  have known : unpack (probes k).length (code k p b) = raw k p b := by
    simpa only [code,raw,List.length_map] using unpack_pack (raw k p b)
  have tested : (phaseBits i,List.ofFn a) ∈ probes k := by
    apply List.mem_flatMap.mpr
    exact ⟨phaseBits i,TwoTerminal.bits_complete _ _,List.mem_map_of_mem (tests_mem.mpr (by simp))⟩
  simp only [decode,known,raw,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_idxOf tested,
    Option.map_some,Option.getD_some,run]

def codes (k : Nat) (p : Input) : List Nat := (blocks k p).map (code k p)

private abbrev encInput := PairProjection.encInput
private abbrev encEnds := encPair encNat encNat
private abbrev encNames := encList encNat
private abbrev encLocal := encPair encCNF encNames
private abbrev encArg := encPair encInput encNames
private abbrev encPhase := encPair encBool encBool
private abbrev encProbe := encPair encPhase encBits
private abbrev encRun := encPair encArg encProbe

private theorem factor_poly : ComputableInPolyTime (fun p : CNF Nat × Names => factor p.1 p.2)
    encLocal encCNF := by
  have blank : ComputableInPolyTime (fun r : Clause Nat => r.isEmpty) BatchBinary.encRow encBool := by
    exact (beq id' (const ([] : Clause Nat))).of_enc_eq (fun r => by cases r <;> rfl)
  have empty := beq (snd encCNF encNames) (const ([] : Names))
  have units := filterWithInput (test := fun (_ : CNF Nat × Names) r => r.isEmpty)
    (fst encCNF encNames) (blank.comp (snd encLocal BatchBinary.encRow))
  apply (empty.ite units TwoTerminal.localRows_poly).of_enc_eq
  intro p
  obtain ⟨f,b⟩ := p
  cases b <;> rfl

private theorem bitAt_poly : ComputableInPolyTime
    (fun p : (Names × List Bool) × Nat => bitAt p.1.1 p.1.2 p.2)
    (encPair (encPair encNames encBits) encNat) encBool := by
  let ctx := fst (encPair encNames encBits) encNat
  have ix := idxOfWithInput ctx.fst' (snd (encPair encNames encBits) encNat)
  exact (listGetD (encL := encBits) (encA := encBool) false).comp (ctx.snd'.prod ix)

set_option maxHeartbeats 1200000 in
private theorem run_poly :
    ComputableInPolyTime (fun p : (Input × Names) × Probe => run p.1.1 p.1.2 p.2) encRun encBool := by
  let input := (fst encArg encProbe).fst'
  let names := (fst encArg encProbe).snd'
  let answer := snd encArg encProbe
  let border := input.snd'
  let guess := answer.fst'
  have left := TwoTerminal.restrict_poly.comp
    ((PairProjection.localRows_poly.comp input).prod (border.fst'.prod guess.fst'))
  have right := TwoTerminal.restrict_poly.comp (left.prod (border.snd'.prod guess.snd'))
  have local_ := factor_poly.comp (right.prod names)
  let extra := fst encRun encNat
  have assignment := bitAt_poly.comp
    (((names.prod answer.snd').comp extra).prod (snd encRun encNat))
  exact CNF.computableInPolyTime_eval local_ assignment

theorem code_poly (k : Nat) :
    ComputableInPolyTime (fun p : Input × Names => code k p.1 p.2) encArg encNat := by
  have table := mapWithInput (f := fun (p : Input × Names) (e : Probe) => run p.1 p.2 e)
    (const (encOut := encList encProbe) (probes k)) run_poly
  have bits (n : Nat) : ComputableInPolyTime (pack n) (encList encBool) encNat := by
    induction n with
    | zero => exact const 0
    | succ n ih =>
      have bit := (headD (encA := encBool) (encL := encList encBool) false).ite
        (const (encOut := encNat) 1) (const 0)
      have machine := binary_add' bit (binary_mul' (const 2) (ih.comp (tail (encA := encBool))))
      exact machine.of_enc_eq (fun bits => congrArg encNat (by
        change (bits.headD false).toNat + 2 * pack n bits.tail =
          (if bits.headD false then 1 else 0) + 2 * pack n bits.tail
        cases h : bits.headD false <;>
          simp only [h,Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,ite_false,ite_true]))
  exact (bits (probes k).length).comp table

theorem codes_poly (k : Nat) :
    ComputableInPolyTime (codes k) encInput (encList encNat) :=
  mapWithInput (f := fun p b => code k p b) (blocks_poly k) (code_poly k)

end CanonicalResidual.PhaseProfiles.ComponentPair

#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.code_eval
#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.codes_poly
