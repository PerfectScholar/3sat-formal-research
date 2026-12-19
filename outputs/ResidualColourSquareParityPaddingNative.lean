import ResidualColourSquareParityPadding
import CslibFrontier.Computability.Complexity.Problems.Coloring

namespace CanonicalResidual.ColourApexFold.SquareParityPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev InputGraph := Cslib.Complexity.Graph
abbrev encTarget := encPair (encList encNat) (encList (encPair encNat encNat))

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encTarget

set_option maxHeartbeats 1000000

private theorem corner_poly : ComputableInPolyTime (fun p : Graph × Nat => corner p.1 p.2) (encPair H U) N :=
  binary_add' (ApexLift.bound_poly.comp (fst H U))
    (binary_mul' (const (encOut := N) 3) (unary_to_binary.comp (snd H U)))

private theorem original_poly : ComputableInPolyTime (fun p : Graph × Nat => original p.1 p.2) (encPair H U) E :=
  listGetDWithInput (fst H U).snd' (snd H U) (0,0)

private theorem fresh_poly : ComputableInPolyTime (fun p : Graph × Nat => fresh p.1 p.2) (encPair H U) V := by
  let z := corner_poly
  let p := binary_add' z (const (encOut := N) 1)
  let q := binary_add' z (const (encOut := N) 2)
  exact cons' z (cons' p (cons' q (const ([] : List Nat))))

private theorem piece_poly : ComputableInPolyTime (fun p : Graph × Nat => piece p.1 p.2) (encPair H U) Es := by
  let e := original_poly
  let z := corner_poly
  let p := binary_add' z (const (encOut := N) 1)
  let q := binary_add' z (const (encOut := N) 2)
  exact cons' (e.fst'.prod p) (cons' (e.fst'.prod q) (cons' (e.snd'.prod z)
    (cons' (z.prod p) (cons' (z.prod q) (cons' (p.prod q) (const ([] : List Edge)))))))

theorem pad_poly : ComputableInPolyTime pad H H := by
  have indices : ComputableInPolyTime (fun g : Graph => List.range g.2.length) H (encList U) :=
    (unary_range' ((length_list E).comp (snd V Es))).of_enc_eq (fun _ => by simp)
  let v := flatMapWithInput (f := fresh) indices fresh_poly
  let e := flatMapWithInput (f := piece) indices piece_poly
  exact (listAppend' (fst V Es) v).prod e

def keep (g : InputGraph) (e : Edge) : Bool :=
  (g.vertices.contains e.1 && g.vertices.contains e.2) && e.1 != e.2

def fromStandard (g : InputGraph) : Graph := (g.vertices,g.edges.filter (keep g))

theorem fromStandard_scoped (g : InputGraph) : Scoped (fromStandard g) := by
  intro e used
  have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).1
  exact ⟨List.contains_iff_mem.mp both.1,List.contains_iff_mem.mp both.2⟩

theorem fromStandard_loopless (g : InputGraph) : Loopless (fromStandard g) := by
  intro e used
  exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).2

theorem fromStandard_adjacent {g : InputGraph} {u v : Nat} (hu : u ∈ g.vertices) (hv : v ∈ g.vertices) :
    adjacent (fromStandard g) u v = true ↔ g.toSimpleGraph.Adj u v := by
  simp only [adjacent_iff,Cslib.Complexity.Graph.toSimpleGraph_adj,fromStandard,List.mem_filter,
    keep,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne,hu,hv,and_self,true_and]
  exact ⟨fun h => h.elim (fun p => ⟨p.2,Or.inl p.1⟩) (fun p => ⟨p.2.symm,Or.inr p.1⟩),
    fun h => h.2.elim (fun p => Or.inl ⟨p,h.1⟩) (fun p => Or.inr ⟨p,h.1.symm⟩)⟩

theorem fromStandard_exact (g : InputGraph) : Colourable (fromStandard g) 3 ↔ g ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨f,proper⟩
    exact ⟨fun u => (f u).val,fun u _ => (f u).isLt,fun u hu v hv edge ne =>
      proper u hu v hv ((fromStandard_adjacent hu hv).mpr edge) (Fin.ext ne)⟩
  · rintro ⟨f,bounded,proper⟩
    let colour (u : Nat) : Fin 3 := ⟨f u % 3, Nat.mod_lt _ (by decide)⟩
    refine ⟨colour,fun u hu v hv edge equal => ?_⟩
    have eq := congrArg Fin.val equal
    change f u % 3 = f v % 3 at eq
    rw [Nat.mod_eq_of_lt (bounded u hu),Nat.mod_eq_of_lt (bounded v hv)] at eq
    exact proper _ hu _ hv ((fromStandard_adjacent hu hv).mp edge) eq

theorem fromStandard_poly : ComputableInPolyTime fromStandard encGraph H := by
  have names : ComputableInPolyTime (fun g : InputGraph => g.vertices) encGraph V := by fun_prop
  have edges : ComputableInPolyTime (fun g : InputGraph => g.edges) encGraph Es := by fun_prop
  let e := snd encGraph E
  let vs := names.comp (fst encGraph E)
  let coords := bool_and' (contains vs e.fst') (contains vs e.snd')
  let distinct := bool_not.comp (beq e.fst' e.snd')
  exact names.prod (filterWithInput (test := keep) edges (bool_and' coords distinct))

def embed (g : InputGraph) : Graph := pad (fromStandard g)

theorem embed_poly : ComputableInPolyTime embed encGraph H := pad_poly.comp fromStandard_poly

theorem embed_exact (g : InputGraph) : Colourable (embed g) 3 ↔ g ∈ ThreeColoring :=
  (pad_exact (fromStandard_scoped g)).trans (fromStandard_exact g)

theorem embed_parity_passes (g : InputGraph) : SquareParity.rejects (embed g) = false :=
  padded_parity_passes (fromStandard_scoped g) (fromStandard_loopless g)

def SurvivingColourable : Set Graph := {g | SquareParity.rejects g = false ∧ Colourable g 3}

theorem reduction : PolyTimeReducible encGraph H ThreeColoring SurvivingColourable := by
  refine ⟨embed,embed_poly,fun g => ?_⟩
  exact ⟨fun yes => ⟨embed_parity_passes g,(embed_exact g).mpr yes⟩,fun yes => (embed_exact g).mp yes.2⟩

theorem surviving_npHard : NPHard H SurvivingColourable := ThreeColoring_npHard.trans reduction

theorem threeSAT_to_surviving : PolyTimeReducible encCNF H ThreeSAT SurvivingColourable :=
  polyTimeReducible_ThreeSAT_ThreeColoring.trans reduction

theorem P_eq_NP_of_surviving_decider (solve : Graph → Bool)
    (fast : ComputableInPolyTime solve H encBool)
    (correct : ∀ g,SquareParity.rejects g = false → (solve g = true ↔ Colourable g 3))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ embed,fast.comp embed_poly,fun g =>
    ((correct (embed g) (embed_parity_passes g)).trans (embed_exact g)).symm⟩

end CanonicalResidual.ColourApexFold.SquareParityPadding
