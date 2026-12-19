import ResidualProjectionWidthHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)
open TernaryTable (Sample)

private abbrev encSample := encList encNat

private def sampleDecoder : Decoder (encList encSample) := Decoder.list (Decoder.list Decoder.nat)

private def certDecoder : Decoder encCertificate := Decoder.pair (Decoder.list Decoder.nat) sampleDecoder

private theorem frames_append {X : Type} (enc : X ↪ List Bool) (xs : List X) (tail : List Bool) :
    frames (encList enc xs ++ tail) = xs.map enc ++ frames tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [encList_cons, List.append_assoc, frames_frame_append, ih, List.map_cons, List.cons_append]

private theorem certDecoder_pad (cert : Certificate) (pad : List Bool) :
    certDecoder.decode (encCertificate cert ++ pad) = (cert.1, cert.2 ++ sampleDecoder.decode pad) := by
  change (Decoder.pair (Decoder.list Decoder.nat) sampleDecoder).decode
    (frame (encSample cert.1) ++ encList encSample cert.2 ++ pad) = _
  simp only [Decoder.pair, List.append_assoc, unframe_frame_append, dropFrame_frame_append, Decoder.decode_enc]
  congr 1
  change (frames (encList encSample cert.2 ++ pad)).map (Decoder.list Decoder.nat).decode =
    cert.2 ++ (frames pad).map (Decoder.list Decoder.nat).decode
  rw [frames_append, List.map_append, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id cert.2]
  exact List.map_congr_left fun s _ => (Decoder.list Decoder.nat).decode_enc s

private def verify (q : Input × List Bool) : Bool := check (q.1, certDecoder.decode q.2)

private theorem verify_poly : ComputableInPolyTime verify (encPair encInput encBits) encBool :=
  check_poly.comp ((fst encInput encBits).prod (certDecoder.computableInPolyTime.comp (snd encInput encBits)))

private theorem list_bits {X : Type} (enc : X ↪ List Bool) (xs : List X) (B : Nat)
    (bounded : ∀ x ∈ xs, (enc x).length ≤ B) :
    (encList enc xs).length ≤ (2 * B + 1) * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := bounded x List.mem_cons_self
    have rest := ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.mul_succ]
    omega

private theorem visible_count (p : Input) : (visible p).length ≤ (encInput p).length := by
  have source := SAT.length_vars_le p.1
  have distinct : p.1.distinctVars.length ≤ p.1.vars.length := by
    rw [CNF.length_distinctVars]
    exact List.toFinset_card_le _
  have encoding : (encCNF p.1).length ≤ (encInput p).length := by
    rw [encInput, length_encPair]
    omega
  exact (List.length_filter_le ..).trans (distinct.trans (source.trans encoding))

private theorem visible_bits {p : Input} {v : Nat} (used : v ∈ visible p) :
    (encNat v).length ≤ (encInput p).length := by
  obtain ⟨r, hr, b, hb⟩ := CNF.mem_vars.mp (mem_visible.mp used).1
  have name : (encNat v).length ≤ (BatchBinary.encLit (v, b)).length := by
    rw [BatchBinary.encLit, length_encPair]
    dsimp only
    omega
  have localCode := (length_le_encList_of_mem BatchBinary.encLit hb).trans
    (length_le_encList_of_mem BatchBinary.encRow hr)
  have encoding : (encCNF p.1).length ≤ (encInput p).length := by
    rw [encInput, length_encPair]
    omega
  exact name.trans (localCode.trans encoding)

private noncomputable def bitBudget : Polynomial Nat :=
  let X := Polynomial.X
  (2 + X + X^2 + X^3) * (2 * ((2 * X + 1) * X) + 1)

private theorem cert_size {p : Input} {cert : Certificate}
    (holeLength : cert.1.length ≤ (visible p).length)
    (sampleCount : cert.2.length ≤ (ConsequenceClosure.shortWords (visible p) 3).length)
    (holeNames : cert.1 ⊆ visible p)
    (other : ∀ s ∈ cert.2, s.length ≤ (visible p).length ∧ s ⊆ visible p) :
    (encCertificate cert).length ≤ bitBudget.eval (encInput p).length := by
  let n := (encInput p).length
  have row (s : Sample) (count : s.length ≤ (visible p).length) (names : s ⊆ visible p) :
      (encSample s).length ≤ (2 * n + 1) * n :=
    (list_bits encNat s n (fun _ used => visible_bits (names used))).trans
      (Nat.mul_le_mul_left _ (count.trans (visible_count p)))
  have rows : (cert.1 :: cert.2).length ≤ 2 + n + n^2 + n^3 := by
    rw [word_count] at sampleCount
    have bound := visible_count p
    have square : (visible p).length ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left bound _
    have cube : (visible p).length ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left bound _
    simp only [List.length_cons]
    omega
  have table := list_bits encSample (cert.1 :: cert.2) ((2 * n + 1) * n) (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | used
    · exact row _ holeLength holeNames
    · exact row s (other s used).1 (other s used).2)
  have finish := table.trans (Nat.mul_le_mul_left _ rows)
  calc
    (encCertificate cert).length = (encList encSample (cert.1 :: cert.2)).length := rfl
    _ ≤ (2 * ((2 * n + 1) * n) + 1) * (2 + n + n^2 + n^3) := finish
    _ = bitBudget.eval (encInput p).length := by simp [bitBudget, n, Nat.mul_comm]

private theorem verifies_complement : IsVerifier encInput bitBudget verify WidthThreeLanguageᶜ := by
  apply IsVerifier.of_padding
  · intro p w _ accepted
    exact check_sound accepted
  · intro p missing
    obtain ⟨cert, holeLength, sampleCount, names, other, checked⟩ := check_complete (p := p) missing
    refine ⟨encCertificate cert, cert_size holeLength sampleCount names other, fun pad => ?_⟩
    change check (p, certDecoder.decode (encCertificate cert ++ List.replicate pad false)) = true
    rw [certDecoder_pad]
    exact check_add_samples p cert _ checked

theorem widthThree_coNP_complete : coNPComplete encInput WidthThreeLanguage :=
  ⟨mem_coNP.mpr (mem_NP.mpr ⟨_, _, verify_poly, verifies_complement⟩), widthThree_coNP_hard⟩

theorem P_eq_NP_of_exact_width_gate (gate : Input → Bool)
    (poly : ComputableInPolyTime gate encInput encBool)
    (exactOnQueries : ∀ f, gate (widthQuery f) = true ↔ WidthThree (widthQuery f))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  classical
  let solve (f : CNF Nat) := f.all (fun r => decide (r.length ≤ 3)) && !gate (widthQuery f)
  have native : ComputableInPolyTime solve encCNF encBool :=
    bool_and' (computableInPolyTime_all_length_le 3) (bool_not.comp (poly.comp widthQuery_poly))
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve native _ enc
  intro f
  have decided : gate (widthQuery f) = false ↔ f.Satisfiable := by
    exact Bool.eq_false_iff.trans
      ((not_congr ((exactOnQueries f).trans (widthQuery_iff_unsat f))).trans not_not)
  simp only [solve, Bool.and_eq_true, Bool.not_eq_true', decided, List.all_eq_true, decide_eq_true_eq]
  rfl

end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.widthThree_coNP_complete
#print axioms CanonicalResidual.ProjectionWidth.P_eq_NP_of_exact_width_gate
