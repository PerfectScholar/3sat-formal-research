import ResidualAffineBoundarySyndromeGuardPathChoiceColourRawFixed
import ResidualWideRelativeObservedColourNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color exterior_poly key_poly)
open ColourApexFold (Colourable ShortCycleFree adjacent)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection.Discovery (neighbours)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encList N
private abbrev H := encPair V (encList (encPair N N))

private theorem row_poly : ComputableInPolyTime row N R := by
  let one (c : Color) := (key_poly c).prod (const (encIn := N) (encOut := B) true)
  exact cons' (one 0) (cons' (one 1) (cons' (one 2) (const [])))

theorem raw_poly : ComputableInPolyTime raw H encCNF :=
  listAppend' exterior_poly ((map row_poly).comp ((AutarkyProfile.dedup_poly N).comp (fst V (encList (encPair N N)))))

abbrev Standard := ColourApexFold.DegreeAttachment.InputGraph

def stableBase (g : Standard) : ColourApexFold.Graph :=
  let s := ColourApexFold.DegreeAttachment.base g
  if s.1.isEmpty then ([0],[]) else s

theorem stable_scoped (g : Standard) : Scoped (stableBase g) := by
  unfold stableBase
  dsimp only
  split
  · intro e he
    simp at he
  · exact ColourApexFold.DegreeAttachment.base_scoped g

theorem stable_free (g : Standard) : ShortCycleFree (stableBase g) := by
  unfold stableBase
  dsimp only
  split
  · refine ⟨fun e he => ?_,?_,?_⟩
    · simp at he
    · intro a b c ab bc ca
      simp [adjacent] at ab
    · intro a b c d ac bd ab bc cd da
      simp [adjacent] at ab
  · exact ColourApexFold.DegreeAttachment.base_short_cycle_free g

theorem stable_nonempty (g : Standard) : (stableBase g).1 ≠ [] := by
  unfold stableBase
  dsimp only
  split
  · simp
  · rename_i live
    exact fun nil => live (List.isEmpty_iff.mpr nil)

theorem stable_exact (g : Standard) : Colourable (stableBase g) 3 ↔ g ∈ ThreeColoring := by
  unfold stableBase
  dsimp only
  split
  · rename_i empty
    have source : Colourable (ColourApexFold.DegreeAttachment.base g) 3 := by
      refine ⟨fun _ => 0,fun u hu => ?_⟩
      simp [List.isEmpty_iff.mp empty] at hu
    have yes : Colourable ([0],[]) 3 := by
      refine ⟨fun _ => 0,fun u _ v _ edge => ?_⟩
      simp [adjacent] at edge
    exact iff_of_true yes ((ColourApexFold.DegreeAttachment.base_exact g).mp source)
  · exact ColourApexFold.DegreeAttachment.base_exact g

theorem stable_poly : ComputableInPolyTime stableBase encGraph H := by
  let read := ColourApexFold.LargeGirthPadding.pad_poly.comp ColourApexFold.SquareParityPadding.fromStandard_poly
  let empty := (listIsEmpty' N).comp (fst V (encList (encPair N N)))
  exact (empty.ite (const ([0],[])) id').comp read

def encode (g : Standard) : CNF Nat := raw (ColourApexFold.DegreeAttachment.attach 4 (stableBase g))

theorem encode_poly : ComputableInPolyTime encode encGraph encCNF :=
  raw_poly.comp ((ColourApexFold.DegreeAttachment.attach_poly 4).comp stable_poly)

theorem encode_exact (g : Standard) : (encode g).Satisfiable ↔ g ∈ ThreeColoring := by
  have free := ColourApexFold.DegreeAttachment.attach_short_cycle_free (d := 4) (stable_scoped g) (stable_free g)
  exact (raw_exact free.noLoop).trans
    ((ColourApexFold.DegreeAttachment.attach_exact (d := 4) (stable_scoped g)).trans (stable_exact g))

theorem encode_declines (g : Standard) : ChoiceCoherent.attempt (encode g) = none := by
  have free := ColourApexFold.DegreeAttachment.attach_short_cycle_free (d := 4) (stable_scoped g) (stable_free g)
  have min := ColourApexFold.DegreeAttachment.attach_min_degree 4 (stableBase g)
  have someVertex : (ColourApexFold.DegreeAttachment.attach 4 (stableBase g)).1 ≠ [] := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (stable_nonempty g)
    intro nil
    have used : v ∈ (ColourApexFold.DegreeAttachment.attach 4 (stableBase g)).1 := List.mem_append_left _ hv
    exact List.not_mem_nil (nil ▸ used)
  exact raw_declines free min someVertex

def Language : Set (CNF Nat) :=
  {f | (∀ r ∈ f,r.length ≤ 3) ∧ ChoiceCoherent.attempt f = none ∧ f.Satisfiable}

theorem reduction : PolyTimeReducible encGraph encCNF ThreeColoring Language := by
  refine ⟨encode,encode_poly,fun g => ?_⟩
  exact ⟨fun yes => ⟨raw_width _,encode_declines g,(encode_exact g).mpr yes⟩,
    fun accepted => (encode_exact g).mp accepted.2.2⟩

theorem language_hard : NPHard encCNF Language :=
  ThreeColoring_npHard.trans reduction

def recover (f : CNF Nat) : CNF Nat := if (ChoiceCoherent.attempt f).isNone then f else [[]]

theorem recover_poly : ComputableInPolyTime recover encCNF encCNF := by
  let decided := optionIsSome ChoiceCoherent.attempt_poly
  apply (decided.ite (const [[]]) id').of_enc_eq
  intro f
  change encCNF (recover f) =
    encCNF (if (ChoiceCoherent.attempt f).isSome then [[]] else f)
  cases h : ChoiceCoherent.attempt f <;> simp [recover,h]

theorem recover_exact (f : CNF Nat) : recover f ∈ ThreeSAT ↔ f ∈ Language := by
  change ((∀ r ∈ recover f,r.length ≤ 3) ∧ (recover f).Satisfiable) ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ ChoiceCoherent.attempt f = none ∧ f.Satisfiable
  cases h : ChoiceCoherent.attempt f
  · simp [recover,h]
  · simp [recover,h,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

theorem language_complete : NPComplete encCNF Language := by
  have back : PolyTimeReducible encCNF encCNF Language ThreeSAT :=
    ⟨recover,recover_poly,fun f => (recover_exact f).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem P_eq_NP_of_fixed_solver (decideFixed : CNF Nat → Bool)
    (time : ComputableInPolyTime decideFixed encCNF B)
    (correct : ∀ f,(∀ r ∈ f,r.length ≤ 3) → ChoiceCoherent.attempt f = none →
      (decideFixed f = true ↔ f.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨decideFixed ∘ encode,time.comp encode_poly,fun g =>
    ((correct (encode g) (raw_width _) (encode_declines g)).trans (encode_exact g)).symm⟩

theorem unbounded_satisfiable_declined (n : Nat) :
    ∃ f : CNF Nat, n ≤ (OneMiddle.widePart f).length ∧ f ∈ Language := by
  let d := n+4
  let g := ColourApexFold.DegreePaddingTemplate.graph d
  have someVertex : 0 ∈ g.1 := by
    apply List.mem_range.mpr
    have positive := ColourApexFold.DegreePaddingTemplate.span_pos d
    omega
  have enough := ColourApexFold.DegreePaddingTemplate.min_degree d 0 someVertex
  have filterCount : (neighbours g 0).length ≤ g.1.dedup.length := List.length_filter_le ..
  have free := ColourApexFold.DegreePaddingTemplate.short_cycle_free d
  have minimum : Dense g := fun x hx => (by omega : 4 ≤ d).trans
    (ColourApexFold.DegreePaddingTemplate.min_degree d x hx)
  have declined := raw_declines free minimum (fun nil => List.not_mem_nil (nil ▸ someVertex))
  refine ⟨raw g,?_,raw_width g,declined,(raw_exact free.noLoop).mpr
    ⟨_,ColourApexFold.DegreePaddingTemplate.proper_from_root d 0⟩⟩
  rw [(raw_parts g).2]
  simp only [rows,List.length_map]
  exact (by omega : n ≤ d).trans (enough.trans filterCount)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
