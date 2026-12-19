import ResidualPhaseEmptyCoverProblem
import PvsNPNativeBridge

namespace CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CrossingCore (slot)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList encNat
private abbrev I := encPair R encUnary
private abbrev E := encPair K (encPair (encPair encCNF encCNF) encCNF)

@[fun_prop] private theorem dataName_poly : ComputableInPolyTime dataName encNat encNat := by
  unfold dataName
  fun_prop

@[fun_prop] private theorem firstName_poly : ComputableInPolyTime firstName encUnary encNat := by
  have poly : ComputableInPolyTime firstName encNat encNat := by unfold firstName; fun_prop
  exact poly.comp unary_to_binary

@[fun_prop] private theorem secondName_poly : ComputableInPolyTime secondName encUnary encNat := by
  have poly : ComputableInPolyTime secondName encNat encNat := by unfold secondName; fun_prop
  exact poly.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry L L := by
  unfold carry
  fun_prop

@[fun_prop] private theorem slot_poly (j : Nat) :
    ComputableInPolyTime (fun c => slot c j) R L := by
  unfold slot
  rw [show (fun c : Clause Nat => List.getD c j (0,true)) = (fun c => (c[j]?).getD (0,true)) by
    funext c
    rw [List.getD_eq_getElem?_getD]]
  exact listGetDWithInput id' (const j) (0,true)

private theorem names_poly : ComputableInPolyTime names encCNF K := by
  have part : ComputableInPolyTime (fun i => [firstName i,secondName i]) encUnary K :=
    cons' firstName_poly (cons' secondName_poly (const []))
  have tail := flatMapWithInput (encB := encNat)
    (f := fun (_ : CNF Nat) i => [firstName i,secondName i])
    (range.comp (length_list R)) (part.comp (snd encCNF encUnary))
  exact listAppend' (const [0,1]) tail

private theorem dormant_poly (b : Bool) : ComputableInPolyTime (dormant · b) encCNF encCNF := by
  have unit : ComputableInPolyTime (fun v : Nat => [(v,b)]) encNat R :=
    cons' (id'.prod (const b)) (const [])
  exact (map unit).comp names_poly

set_option maxHeartbeats 800000 in
private theorem pins_poly : ComputableInPolyTime pins encUnary encCNF := by
  unfold pins
  fun_prop

set_option maxHeartbeats 800000 in
private theorem links_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => links p.1 p.2) I encCNF := by
  unfold links
  fun_prop

private theorem block_poly : ComputableInPolyTime block I encCNF :=
  listAppend' (pins_poly.comp (snd R encUnary)) links_poly

theorem proposed_poly : ComputableInPolyTime proposed encCNF encCNF := by
  have cells := flatMapWithInput (encB := R) (f := fun (_ : CNF Nat) ci => block ci)
    (zipIdx R) (block_poly.comp (snd encCNF I))
  exact cons' (const permitted) cells

private theorem cut_poly : ComputableInPolyTime cut encCNF K := by
  have namesGuard : ComputableInPolyTime (fun f => (proposed f).flatten.map Prod.fst) encCNF K :=
    (map (fst encNat encBool)).comp ((flatten L).comp proposed_poly)
  exact listAppend' names_poly namesGuard

theorem image_poly : ComputableInPolyTime image encCNF E :=
  cut_poly.prod (((dormant_poly false).prod (dormant_poly true)).prod proposed_poly)

theorem exactBinary_poly : ComputableInPolyTime exactBinary encCNF encCNF := by
  have pos : ComputableInPolyTime (fun n : Nat => (n,true)) encNat L := id'.prod (const true)
  have neg : ComputableInPolyTime (fun n : Nat => (n,false)) encNat L := id'.prod (const false)
  have forward := cons' (const (0,false) (encOut := L)) (cons' pos (const []))
  have backward := cons' (const (0,true) (encOut := L)) (cons' neg (const []))
  have two := cons' forward (cons' backward (const []))
  exact flatMapWithInput (f := fun (_ : CNF Nat) v => [[(0,false),(v,true)],[(0,true),(v,false)]])
    names_poly (two.comp (snd encCNF encNat))

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem satQuery_poly : ComputableInPolyTime satQuery E encCNF := by
  let data := snd K (encPair (encPair encCNF encCNF) encCNF)
  have row : ComputableInPolyTime negatedUnits encCNF R := (map flip_poly).comp (flatten L)
  have left := row.comp data.fst'.fst'
  have right := row.comp data.fst'.snd'
  exact listAppend' data.snd' (cons' left (cons' right (const [])))

def make (f : CNF Nat) : Promised :=
  ⟨image (SupportBlindReduction.reduceThreeSAT f),image_conditions _⟩

def encPromised : Promised ↪ List Bool := (Function.Embedding.subtype _).trans E

theorem make_poly : ComputableInPolyTime make encCNF encPromised :=
  (image_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

theorem make_misses (f : CNF Nat) : Misses (make f).val ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact (image_misses g (fun c hc => (shape.1 c hc).1)).trans
    ((and_iff_right shape).symm.trans (SupportBlindReduction.reduceThreeSAT_correct f).symm)

def Incomplete : Set Promised := {q | Misses q.val}
def Complete : Set Promised := {q | ¬ Misses q.val}

theorem incomplete_npComplete : NPComplete encPromised Incomplete := by
  let source : PolyTimeReducible encCNF encPromised ThreeSAT Incomplete :=
    ⟨make,make_poly,fun f => (make_misses f).symm⟩
  have poly : ComputableInPolyTime (fun q : Promised => satQuery q.val) encPromised encCNF := by
    obtain ⟨d,e,program⟩ := satQuery_poly.exists_degree
    exact (program.restrict _).computableInPolyTime
  have target : PolyTimeReducible encPromised encCNF Incomplete SAT :=
    ⟨fun q => satQuery q.val,poly,fun q => (satQuery_exact q).symm⟩
  exact ⟨PolyTimeReducible.mem_NP target CookLevin.SAT_npComplete.1,ThreeSAT_npComplete.2.trans source⟩

theorem complete_coNPComplete : coNPComplete encPromised Complete := by
  have eq : Incompleteᶜ = Complete := rfl
  exact eq ▸ incomplete_npComplete.compl

theorem P_eq_NP_of_cover_verifier (ask : Promised → Bool)
    (runtime : ComputableInPolyTime ask encPromised encBool)
    (correct : ∀ q, ask q = true ↔ q ∈ Complete)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  classical
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !(ask (make f)))
    (bool_not.comp (runtime.comp make_poly)) _ enc
  intro f
  have off (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  calc
    (!(ask (make f))) = true ↔ ¬ ask (make f) = true := off _
    _ ↔ ¬ ¬ Misses (make f).val := not_congr (correct _)
    _ ↔ f ∈ ThreeSAT := not_not.trans (make_misses f)

end CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover
