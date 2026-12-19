import ResidualGuardedLayerCut
import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount

namespace CanonicalResidual.GuardedLayerCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Query := Plan × CNF Nat
abbrev CheckedInput := CNF Nat × Query

def tryCut (context : CNF Nat) (r : Clause Nat) : Bool := TwoSAT.solve (context ++ unitRows r)

def solve (q : Query) : Option Bool :=
  if CanonicalResidual.AffineSignalProjection.fits q.2 then some (q.1.any (tryCut q.2)) else none

def checked (p : CheckedInput) : Option Bool :=
  if p.1 == source p.2.1 p.2.2 then solve p.2 else none

theorem solve_exact {q : Query} {b : Bool} (out : solve q = some b) : b = true ↔ (source q.1 q.2).Satisfiable := by
  unfold solve at out
  split at out
  next thin =>
    obtain rfl := Option.some.inj out
    rw [source_sat,List.any_eq_true]
    refine exists_congr (fun r => and_congr_right (fun _ => ?_))
    unfold tryCut
    rw [TwoSAT.solve_eq_true_iff]
    apply and_iff_right
    intro c used
    rcases List.mem_append.mp used with base | extra
    · exact of_decide_eq_true (List.all_eq_true.mp thin c base)
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp extra
      exact Nat.le_succ 1
  next => contradiction

theorem solve_total {q : Query} (small : ∀ c ∈ q.2,c.length ≤ 2) : ∃ b, solve q = some b := by
  have thin : CanonicalResidual.AffineSignalProjection.fits q.2 = true :=
    List.all_eq_true.mpr (fun c used => decide_eq_true (small c used))
  exact ⟨q.1.any (tryCut q.2),by simp [solve,thin]⟩

theorem checked_exact {p : CheckedInput} {b : Bool} (out : checked p = some b) : b = true ↔ p.1.Satisfiable := by
  unfold checked at out
  split at out
  next shape =>
    rw [beq_iff_eq.mp shape]
    exact solve_exact out
  next => contradiction

theorem checked_total {p : CheckedInput} (shape : p.1 = source p.2.1 p.2.2) (small : ∀ c ∈ p.2.2,c.length ≤ 2) :
    ∃ b, checked p = some b := by
  simpa [checked,shape] using solve_total (q := p.2) small

set_option maxHeartbeats 1200000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C C
private abbrev J := encPair R U

private theorem exterior_poly : ComputableInPolyTime exterior N N := binary_mul' (const 2) id'

private theorem wire_poly : ComputableInPolyTime wire N N := binary_add' (binary_mul' (const 2) id') (const 1)

private theorem arm_poly : ComputableInPolyTime (fun p : Nat × Literal Nat => arm p.1 p.2) (encPair U L) R := by
  let p := fst U L
  let l := snd U L
  have guard : ComputableInPolyTime (fun p : Nat × Literal Nat => (exterior p.2.1,p.2.2)) (encPair U L) L :=
    (exterior_poly.comp l.fst').prod l.snd'
  have enter : ComputableInPolyTime (fun p : Nat × Literal Nat => (wire p.1,false)) (encPair U L) L :=
    (wire_poly.comp (unary_to_binary.comp p)).prod (const false (encOut := B))
  have leave : ComputableInPolyTime (fun p : Nat × Literal Nat => (wire (p.1+1),true)) (encPair U L) L :=
    (wire_poly.comp (unary_to_binary.comp (unary_succ.comp p))).prod (const true (encOut := B))
  exact cons' guard (cons' enter (cons' leave (const ([] : Clause Nat) (encOut := R))))

attribute [local irreducible] arm

private theorem layer_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => p.1.map (arm p.2)) J C := by
  let S := encPair J L
  have args : ComputableInPolyTime (fun p : (Clause Nat × Nat) × Literal Nat => (p.1.2,p.2)) S (encPair U L) :=
    (fst J L).snd'.prod (snd J L)
  have row : ComputableInPolyTime (fun p : (Clause Nat × Nat) × Literal Nat => arm p.1.2 p.2) S R :=
    arm_poly.comp args
  exact mapWithInput (encA := L) (encB := R) (encIn := J)
    (f := fun (p : Clause Nat × Nat) (l : Literal Nat) => arm p.2 l) (fst R U) row

theorem arms_poly : ComputableInPolyTime arms C C := by
  unfold arms
  have run : ComputableInPolyTime (fun p : Plan × (Clause Nat × Nat) => p.2.1.map (arm p.2.2)) (encPair C J) C :=
    layer_poly.comp (snd C J)
  exact flatMapWithInput (encA := J) (encB := R) (encIn := C)
    (f := fun (_ : Plan) (p : Clause Nat × Nat) => p.1.map (arm p.2)) (zipIdx R) run

private theorem single_poly : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])

theorem frame_poly : ComputableInPolyTime frame C C := by
  have last := single_poly.comp ((wire_poly.comp (length_list_binary R)).prod (const false (encOut := B)))
  exact cons' (const [(wire 0,true)]) (cons' last arms_poly)

theorem source_poly : ComputableInPolyTime (fun p : Query => source p.1 p.2) Q C :=
  listAppend' (frame_poly.comp (fst C C)) ((CNF.computableInPolyTime_relabel exterior_poly).comp (snd C C))

private theorem tryCut_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => tryCut p.1 p.2) (encPair C R) B :=
  TwoSAT.computableInPolyTime_solve.comp (listAppend' (fst C R) ((map single_poly).comp (snd C R)))

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have ready := CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.fits_poly.comp (snd C C)
  have test := tryCut_poly.comp ((fst Q R).snd'.prod (snd Q R))
  have branches := anyWithInput (test := fun (p : Query) r => tryCut p.2 r) (fst C C) test
  exact ready.ite ((optionSome B).comp branches) (const none)

theorem checked_poly : ComputableInPolyTime checked (encPair C Q) (encOption B) :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite (solve_poly.comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut
