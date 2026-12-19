import ResidualChainResourceHardnessSat
import ResidualChainResourceLiftingNative
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

namespace CanonicalResidual.ChainMatching.Resources.Lifting.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 700000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev E := encPair N (encPair N N)

private theorem flag_poly : ComputableInPolyTime (fun p : Nat × Nat => flag p.1 p.2) (encPair N N) N :=
  binary_mul' (const 2) (binary_pair' (fst N N) (snd N N))

private theorem ticket_poly : ComputableInPolyTime ticket L N := by
  let bit := (snd N B).ite (const (encOut := N) 1) (const 0)
  exact binary_add' (binary_mul' (const 2) (binary_pair' (fst N B) bit)) (const 1)

private theorem ends_poly (b : Bool) : ComputableInPolyTime (endpoints b) C (encList N) := by
  let i := unary_to_binary.comp (snd R U)
  have j : ComputableInPolyTime (fun p : Clause Nat × Nat => if b then 0 else p.1.length) I N := by
    cases b
    · exact unary_to_binary.comp ((length_list L).comp (fst R U))
    · exact const 0
  exact (map (flag_poly.comp (i.prod j))).comp (zipIdx R)

private theorem unitRows_poly (b : Bool) :
    ComputableInPolyTime (fun f => (endpoints b f).map fun v => [(v,b)]) C C := by
  have singleton : ComputableInPolyTime (fun v : Nat => [(v,b)]) N R :=
    cons' (id'.prod (const b)) (const [])
  exact (map singleton).comp (ends_poly b)

private theorem arc_poly : ComputableInPolyTime (fun p : Nat × (Literal Nat × Nat) => arc p.1 p.2)
    (encPair U (encPair L U)) E := by
  let i := unary_to_binary.comp (fst U (encPair L U))
  let rest := snd U (encPair L U)
  let j := unary_to_binary.comp rest.snd'
  let next := binary_add' j (const 1)
  exact (flag_poly.comp (i.prod j)).prod ((ticket_poly.comp rest.fst').prod (flag_poly.comp (i.prod next)))

private theorem links_poly : ComputableInPolyTime links C (encList E) := by
  let p := fst I (encPair L U)
  let inner := mapWithInput (f := fun (r : Clause Nat × Nat) q => arc r.2 q)
    ((zipIdx L).comp (fst R U)) (arc_poly.comp (p.snd'.prod (snd I (encPair L U))))
  exact (flatten E).comp ((map inner).comp (zipIdx R))

private theorem sourceClause_poly : ComputableInPolyTime sourceClause E R := by
  let x := fst N (encPair N N)
  let y := (snd N (encPair N N)).fst'
  let z := (snd N (encPair N N)).snd'
  exact cons' (x.prod (const false)) (cons' (y.prod (const true)) (cons' (z.prod (const true)) (const [])))

private theorem conflicts_poly : ComputableInPolyTime conflicts C C := by
  let lo := (ticket_poly.comp (id'.prod (const false))).prod (const (encOut := B) false)
  let hi := (ticket_poly.comp (id'.prod (const true))).prod (const (encOut := B) false)
  have row : ComputableInPolyTime conflict N R := cons' lo (cons' hi (const []))
  exact (map row).comp (CNF.computableInPolyTime_distinctVars N)

theorem encode_poly : ComputableInPolyTime encode C C := by
  let steps := (map sourceClause_poly).comp links_poly
  exact listAppend' (listAppend' (listAppend' (unitRows_poly true) (unitRows_poly false)) steps) conflicts_poly

def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

theorem widthCheck_poly : ComputableInPolyTime widthCheck C B := computableInPolyTime_all_length_le 3

def reduce (f : CNF Nat) : CNF Nat := if widthCheck f then encode f else encode [[]]

theorem reduce_poly : ComputableInPolyTime reduce C C := widthCheck_poly.ite encode_poly (const (encode [[]]))

theorem reduce_checked (f : CNF Nat) : checked (reduce f) = true := by
  simp only [reduce]
  split <;> exact checked_encode _

theorem reduce_width (f : CNF Nat) (r : Clause Nat) (used : r ∈ reduce f) : r.length ≤ 3 := by
  unfold reduce at used
  split at used <;> exact width_encode _ _ used

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduce f).Satisfiable ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  by_cases short : widthCheck f = true
  · rw [reduce,ite_eq_left short,encode_sat]
    exact ⟨fun h => ⟨(widthCheck_iff f).mp short,h⟩,And.right⟩
  · rw [reduce,ite_eq_right short,encode_sat]
    have impossible : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by simp [CNF.Satisfiable,CNF.eval_cons]
    exact ⟨fun h => (impossible h).elim,fun h => (short ((widthCheck_iff f).mpr h.1)).elim⟩

theorem reduce_short_demands (f : CNF Nat) (xs : List Nat) (used : xs ∈ demands (reduce f)) : xs.length ≤ 3 := by
  have bound (g : CNF Nat) (width : ∀ r ∈ g,(r : Clause Nat).length ≤ 3)
      (appears : xs ∈ demands (encode g)) : xs.length ≤ 3 := by
    rw [demands_encode] at appears
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp appears
    simpa using width r hr
  unfold reduce at used
  split at used
  · exact bound f ((widthCheck_iff f).mp ‹_›) used
  · exact bound [[]] (by simp) used

theorem reduce_one_partner {f : CNF Nat} {x y z : Nat}
    (a : clash (collisionTable (reduce f)) x y = true)
    (b : clash (collisionTable (reduce f)) x z = true) : y = z := by
  by_cases short : widthCheck f = true <;> simp [reduce,short] at a b
  all_goals exact clash_has_unique_partner a b

def Language : Set (CNF Nat) := {f | checked f = true ∧ f ∈ ThreeSAT}

theorem reduction : PolyTimeReducible C C ThreeSAT Language := by
  refine ⟨reduce,reduce_poly,fun f => ⟨?_,?_⟩⟩
  · intro yes
    exact ⟨reduce_checked f,reduce_width f,(reduce_sat f).mpr yes⟩
  · intro yes
    exact (reduce_sat f).mp yes.2.2

theorem language_complete : NPComplete C Language := by
  have back : PolyTimeReducible C C Language ThreeSAT := by
    refine ⟨fun f => if checked f then f else [[]],checked_poly.ite id' (const [[]]),?_⟩
    intro f
    by_cases ready : checked f = true <;> simp [ready,Language,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans reduction⟩

theorem P_eq_NP_of_short_compiled (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (exactOn : ∀ f, (∀ r ∈ f,r.length ≤ 3) → (ask (encode f) = true ↔ (encode f).Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have membership : ThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => widthCheck f && ask (encode f),
      bool_and' widthCheck_poly (native.comp encode_poly),?_⟩
    intro f
    rw [Bool.and_eq_true,widthCheck_iff]
    exact ⟨fun h => ⟨h.1,(exactOn f h.1).mpr ((encode_sat f).mpr h.2)⟩,
      fun h => ⟨h.1,(encode_sat f).mp ((exactOn f h.1).mp h.2)⟩⟩
  exact ThreeSAT_npComplete.P_eq_NP_of_mem_P membership enc

end CanonicalResidual.ChainMatching.Resources.Lifting.Hardness
