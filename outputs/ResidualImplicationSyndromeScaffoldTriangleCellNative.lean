import ResidualImplicationSyndromeScaffoldTriangleCell
import ResidualImplicationSyndromeScaffoldCountingHardness

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple triple render)
open ModThreeDense (F)

set_option maxHeartbeats 1400000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] cell expand

private abbrev N := encNat
private abbrev U := encUnary
private abbrev T := encPair N (encPair N N)
private abbrev Ts := Hardness.encTriples

private theorem cell_poly : ComputableInPolyTime (fun p : Triple × Nat => cell p.1 p.2)
    (encPair T U) Ts := by
  let t := fst T U
  let i := unary_to_binary.comp (snd T U)
  let a := binary_mul' (const 2) t.fst'
  let b := binary_mul' (const 2) t.snd'.fst'
  let c := binary_mul' (const 2) t.snd'.snd'
  let e := fun (j : Fin 9) => binary_add' (binary_mul' (const 18) i) (const (2*j.val+1))
  have emit {f g h : Triple × Nat → Nat} (ff : ComputableInPolyTime f (encPair T U) N)
      (gg : ComputableInPolyTime g (encPair T U) N) (hh : ComputableInPolyTime h (encPair T U) N) :=
    ff.prod (gg.prod hh)
  have names (j : Fin 9) : ComputableInPolyTime (fun p : Triple × Nat => edge p.2 j)
      (encPair T U) N :=
    (e j).of_enc_eq (fun p => by
      change N (18*p.2+2*j.val+1) = N (18*p.2+(2*j.val+1))
      rw [Nat.add_assoc])
  unfold cell port
  exact cons' (emit (names 0) (names 1) (names 2))
    (cons' (emit a (names 0) (names 3)) (cons' (emit b (names 1) (names 4))
      (cons' (emit c (names 2) (names 5)) (cons' (emit (names 3) (names 6) (names 8))
        (cons' (emit (names 4) (names 6) (names 7))
          (cons' (emit (names 5) (names 7) (names 8)) (const [])))))))

theorem expand_poly : ComputableInPolyTime expand Ts Ts := by
  unfold expand
  exact (flatten T).comp ((map cell_poly).comp (zipIdx T))

theorem expand_length (ts : List Triple) : (expand ts).length = 7 * ts.length := by
  have size (xs : List (Triple × Nat)) : (xs.flatMap (fun p => cell p.1 p.2)).length = 7*xs.length := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
      have fixed : (cell t.1 t.2).length = 7 := by simp [cell]
      omega
  simp [expand,size]

private theorem source_poly : ComputableInPolyTime Hardness.source encCNF Ts := by
  have read (n : Nat) : ComputableInPolyTime
      (fun r : Clause Nat => r.getD n (0,false)) BatchBinary.encRow BatchBinary.encLit := by
    simp_rw [List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const n) (0,false)
  have encode : ComputableInPolyTime triple BatchBinary.encRow T :=
    (read 0).fst'.prod ((read 1).fst'.prod (read 2).fst')
  exact (map encode).comp computableInPolyTime_toPositiveOneInExactThreeSATThree

def image (f : CNF Nat) : CNF Nat := render (expand (Hardness.source f))

theorem image_poly : ComputableInPolyTime image encCNF encCNF :=
  Barrier.render_poly.comp (expand_poly.comp source_poly)

theorem image_exact (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT :=
  (expand_exact _).trans (Hardness.source_exact f)

theorem image_fixed (f : CNF Nat) : Barrier.Fixed (Grounded.prepareCNF (image f)) :=
  Barrier.raw_fixed (expand_distinct _)

theorem image_modular_ports (f : CNF Nat) (ports : Nat → F) :
    ∃ a,Models (recover (image f)) a ∧ ∀ v,a (port v) = ports v := by
  obtain ⟨a,model,read,_⟩ := modular_model (Hardness.source f) ports (fun _ => 0) (fun _ => 0)
  exact ⟨a,fun t ht => model t ((recover_render _ t).mp ht),read⟩

def FreePortSAT : Set (CNF Nat) :=
  {f | Barrier.Fixed (Grounded.prepareCNF f) ∧ f ∈ ThreeSAT ∧
    ∀ ports : Nat → F,∃ a,Models (recover f) a ∧ ∀ v,a (port v) = ports v}

theorem freePort_reduction : PolyTimeReducible encCNF encCNF ThreeSAT FreePortSAT :=
  ⟨image,image_poly,fun f => ⟨fun sat => by
    have hit : image f ∈ ThreeSAT := ⟨Barrier.render_width _,(image_exact f).mpr sat⟩
    exact ⟨image_fixed f,hit,image_modular_ports f⟩,
    fun sat => (image_exact f).mp sat.2.1.2⟩⟩

theorem freePort_npHard : NPHard encCNF FreePortSAT := ThreeSAT_npHard.trans freePort_reduction

theorem P_eq_NP_of_freePort_solver (ask : CNF Nat → Bool)
    (cost : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, Barrier.Fixed (Grounded.prepareCNF f) →
      (∀ ports : Nat → F,∃ a,Models (recover f) a ∧ ∀ v,a (port v) = ports v) →
      (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ image) (cost.comp image_poly)
    (fun f => (correct _ (image_fixed f) (image_modular_ports f)).trans (image_exact f)) enc

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell
