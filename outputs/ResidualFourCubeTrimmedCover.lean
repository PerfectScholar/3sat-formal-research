import ResidualFourCubePackedCover

namespace CanonicalResidual.FourCube.PackedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def covers (f : CNF Nat) (names : List Nat) : Bool := f.all (hits names)

def trimStep (f : CNF Nat) (names : List Nat) (v : Nat) : List Nat :=
  let rest := names.filter (· != v)
  if covers f rest then rest else names

def trim (f : CNF Nat) (names : List Nat) : List Nat := names.foldl (trimStep f) names

def transversal (f : CNF Nat) : List Nat := trim f (cover f)

private theorem step_sublist (f : CNF Nat) (s : List Nat) (v : Nat) :
    (trimStep f s v).Sublist s := by
  unfold trimStep
  dsimp only
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem step_preserves (f : CNF Nat) (s : List Nat) (v : Nat) (good : covers f s = true) :
    covers f (trimStep f s v) = true := by
  unfold trimStep
  dsimp only
  split
  · assumption
  · exact good

theorem trim_sublist (f : CNF Nat) (names : List Nat) : (trim f names).Sublist names := by
  have run (todo state : List Nat) : (todo.foldl (trimStep f) state).Sublist state := by
    induction todo generalizing state with
    | nil => exact List.Sublist.refl _
    | cons v rest ih => exact (ih (trimStep f state v)).trans (step_sublist f state v)
  exact run names names

theorem transversal_hits {f : CNF Nat} (nz : ∀ r ∈ f,r ≠ []) :
    ∀ r ∈ f,hits (transversal f) r = true := by
  have run (todo state : List Nat) (old : covers f state = true) :
      covers f (todo.foldl (trimStep f) state) = true := by
    induction todo generalizing state with
    | nil => exact old
    | cons v rest ih => exact ih _ (step_preserves f state v old)
  exact List.all_eq_true.mp (run _ _ (List.all_eq_true.mpr (cover_hits nz)))

theorem transversal_length_le {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (s : Finset Nat) (hit : ∀ r ∈ f,∃ l ∈ r,l.1 ∈ s) :
    (transversal f).length ≤ 3*s.card :=
  (trim_sublist f (cover f)).length_le.trans (cover_of_small_transversal wide s hit)

private abbrev N := encNat
private abbrev K := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool

private theorem hits_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => hits p.1 p.2)
    (encPair K R) B := by
  let X := encPair K R
  have item : ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => p.1.1.contains p.2.1)
      (encPair X L) B := contains (fst X L).fst' (snd X L).fst'
  exact anyWithInput (encA := L) (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd K R) item

private theorem covers_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => covers p.1 p.2)
    (encPair C K) B := by
  let X := encPair C K
  have test := hits_poly.comp ((fst X R).snd'.prod (snd X R))
  exact allWithInput (test := fun (p : CNF Nat × List Nat) r => hits p.2 r) (fst C K) test

private theorem step_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat × Nat => trimStep p.1 p.2.1 p.2.2)
    (encPair C (encPair K N)) K := by
  let X := encPair C (encPair K N)
  have rest := filterWithInput (test := fun (p : CNF Nat × List Nat × Nat) w => w != p.2.2)
    (snd C (encPair K N)).fst' (bne (snd X N) (fst X N).snd'.snd')
  have ok := covers_poly.comp ((fst C (encPair K N)).prod rest)
  exact ok.ite rest (snd C (encPair K N)).fst'

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => trim p.1 p.2) (encPair C K) K := by
  let p := fst (encPair C K) N
  have step := step_poly.comp (p.fst'.prod (p.snd'.prod (snd (encPair C K) N)))
  exact (foldlWith_spec (step := trimStep) (fst C K) (snd C K) (snd C K) step
    (fun p _ run => run.Sublist p.2) (fun p => List.Sublist.refl p.2)
    (fun p _ live v _ h => (step_sublist p.1 live v).trans h)
    PolyBounded.self
    (fun p _ run _ h => (length_encList_sublist N h).trans (length_le_encPair_right C K p))).1

theorem transversal_poly : ComputableInPolyTime transversal C K :=
  trim_poly.comp (id'.prod cover_poly)

end CanonicalResidual.FourCube.PackedCover
