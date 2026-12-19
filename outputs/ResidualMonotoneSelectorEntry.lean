import ResidualMonotoneSelectorNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery (sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2750000
attribute [local irreducible] ComputableInPolyTime

def threeTerms (s : Selectors) : Terms :=
  [pairNames s.1,pairNames s.2.1,pairNames s.2.2]

theorem threeTerms_exact (s : Selectors) (a : Assignment) :
    enabled (threeTerms s) a ↔ (switchesOf s).eval a = true := by
  rw [switchesOf_exact]
  simp [enabled,threeTerms,pairNames,Structural.enabled]

def fromLayout (g : CNF Nat) (d : Layout) : Option Instance :=
  (planLayout g d).map fun bank => (threeTerms d.1.2,bank.2)

def fromCNF (g : CNF Nat) : Option Instance := (discover g).bind (fromLayout g)

private theorem layout_context {g : CNF Nat} {d : Layout} {bank : Bank}
    (found : planLayout g d = some bank) : bank.1 = switchesOf d.1.2 := by
  let ctx := switchesOf d.1.2
  let gs := readBank d
  change (if check g ctx gs then some (ctx,gs) else none) = some bank at found
  split at found
  · obtain rfl := Option.some.inj found
    rfl
  · contradiction

private theorem all_payload (gs : List Gated) (a : Assignment) :
    CNF.eval a (gs.flatMap fullRows) = true ↔ ∀ g ∈ gs,(fullRows g).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all g hg r hr => all _ (List.mem_flatMap.mpr ⟨g,hg,hr⟩),
    fun all r hr => let ⟨g,used,here⟩ := List.mem_flatMap.mp hr; all g used r here⟩

theorem fromCNF_exact {g : CNF Nat} {inst : Instance} (found : fromCNF g = some inst)
    (pins : Pins) (a : Assignment) :
    (g ++ unitRows pins : CNF Nat).eval a = true ↔ inputModels (inst,pins) a := by
  unfold fromCNF at found
  cases seen : discover g with
  | none => simp [seen] at found
  | some d =>
    rw [seen,Option.bind_some] at found
    unfold fromLayout at found
    cases planned : planLayout g d with
    | none => simp [planned] at found
    | some bank =>
      rw [planned,Option.map_some] at found
      obtain rfl := Option.some.inj found
      have hit : plan g = some bank := by simp only [plan,seen,Option.bind_some,planned]
      have same := (Bool.and_eq_true_iff.mp (plan_checked hit)).2
      simp only [inputModels,threeTerms_exact,CNF.eval_append,Bool.and_eq_true,sameClauses_eval same a,
        original,layout_context planned,all_payload]
      exact ⟨fun ⟨⟨active,payload⟩,fixed⟩ => ⟨active,fixed,payload⟩,
        fun ⟨active,fixed,payload⟩ => ⟨⟨active,payload⟩,fixed⟩⟩

def runCNF (q : CNF Nat × Pins) : Option Bool :=
  (fromCNF q.1).bind fun inst => run (inst,q.2)

theorem runCNF_exact {q : CNF Nat × Pins} {b : Bool} (hit : runCNF q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold runCNF at hit
  cases chosen : fromCNF q.1 with
  | none => simp [chosen] at hit
  | some inst =>
    rw [chosen,Option.bind_some] at hit
    exact (run_exact hit).trans (exists_congr (fromCNF_exact chosen q.2)).symm

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev V := encList N
private abbrev T := encList V
private abbrev S := encPair P (encPair P P)
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev K := encPair P (encPair L (encPair L L))
private abbrev GS := encList (encPair P K)
private abbrev D := encPair (encPair C S) (encPair V (encPair V V))
private abbrev BankEnc := encPair C GS
private abbrev E := encPair T GS

private theorem threeTerms_poly : ComputableInPolyTime threeTerms S T := by
  let names := cons' (fst N N) (cons' (snd N N) (const []))
  let tail := snd P (encPair P P)
  exact cons' (names.comp (fst P (encPair P P))) (cons' (names.comp tail.fst')
    (cons' (names.comp tail.snd') (const [])))

private theorem fromLayout_poly : ComputableInPolyTime (fun q : CNF Nat × Layout =>
    fromLayout q.1 q.2) (encPair C D) (encOption E) := by
  let input := encPair C D
  let d := (fst input BankEnc).snd'
  let s := ((fst (encPair C S) (encPair V (encPair V V))).snd').comp d
  let make := (threeTerms_poly.comp s).prod (snd input BankEnc).snd'
  exact optionMapWithInput (f := fun (q : CNF Nat × Layout) (b : Bank) =>
    (threeTerms q.2.1.2,b.2)) planLayout_poly make

theorem fromCNF_poly : ComputableInPolyTime fromCNF C (encOption E) := by
  apply (optionElimWithInput (body := fun g d => fromLayout g d)
    discover_poly (const none) fromLayout_poly).of_enc_eq
  intro g
  unfold fromCNF
  cases discover g <;> rfl

theorem runCNF_poly : ComputableInPolyTime runCNF (encPair C R) (encOption B) := by
  let input := encPair C R
  let prepare := fromCNF_poly.comp (fst C R)
  let ask := run_poly.comp ((snd input E).prod (fst input E).snd')
  apply (optionElimWithInput (body := fun (q : CNF Nat × Pins) (inst : Instance) => run (inst,q.2))
    prepare (const none) ask).of_enc_eq
  intro q
  simp only [runCNF,Function.comp_apply]
  cases fromCNF q.1 <;> rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
