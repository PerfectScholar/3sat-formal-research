import ResidualColourPairedRetractionNative
import ResidualColourOpenTwinQuotient
import ResidualColourHallDegree
import ResidualColourHallNative

namespace CanonicalResidual.ColourApexFold.PairedRetraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice
open ColourDomain (initialise initialise_exact initialise_poly)
open TwoPortProjection.Discovery (component component_poly)
open CrownSideRepair (boundary boundary_poly)

abbrev Split := Graph × List Nat

def kept (g : Graph) : List Nat := ColourDomain.HallPeel.keep (g,initialise g)

theorem kept_exact (g : Graph) : Colourable (induce g (kept g)) 3 ↔ Colourable g 3 := by
  have all := ColourDomain.HallPeel.keep_projection (g,initialise g)
  have inside : kept g ⊆ g.1 := List.filter_sublist.subset
  constructor
  · rintro ⟨paint,fit⟩
    have source : ColourDomain.Fits (induce g (kept g),initialise g) paint :=
      ⟨fit,fun v hv => ColourDomain.HallPeel.initialise_is_full g v (inside hv) _ (paint v).isLt⟩
    obtain ⟨f,accepted,_⟩ := (all paint).mp source
    exact ⟨f,accepted.1⟩
  · rintro ⟨paint,fit⟩
    exact ⟨paint,((all paint).mpr ⟨paint,(initialise_exact g _).mpr fit,fun _ _ => rfl⟩).1⟩

def lower (p : Split) : Graph := induce p.1 (p.1.1.filter fun v => !p.2.contains v)

def twoPorts (xs : List Nat) : List Edge :=
  match xs with
  | [u,v] => [if u ≤ v then (u,v) else (v,u)]
  | _ => []

def memberPorts (g low : Graph) (s : Nat) : List Edge :=
  twoPorts ((boundary g (component (low,s))).dedup)

def discover (p : Split) : List Edge :=
  let low := lower p
  (low.1.flatMap (memberPorts p.1 low)).dedup

def strip (g : Graph) : Graph :=
  let q := OpenTwinQuotient.collapse (induce g g.1)
  let ns := kept q
  let core := induce q ns
  (tryFold (core,discover (q,ns))).getD core

theorem strip_exact (g : Graph) : Colourable (strip g) 3 ↔ Colourable g 3 := by
  let q := OpenTwinQuotient.collapse (induce g g.1)
  let core := induce q (kept q)
  let request : Input := (core,discover (q,kept q))
  have coreExact := (kept_exact q).trans
    ((OpenTwinQuotient.collapse_exact (OnePortPeel.induced_scope g g.1) 3).trans (scope_exact g))
  change Colourable ((tryFold request).getD core) 3 ↔ Colourable g 3
  cases h : tryFold request with
  | none => simpa only [h,Option.getD_none] using coreExact
  | some next => simpa only [h,Option.getD_some] using (try_fold_exact h 3).trans coreExact

theorem strip_unique (g : Graph) : (strip g).1.Nodup := by
  let q := OpenTwinQuotient.collapse (induce g g.1)
  let core := induce q (kept q)
  let request : Input := (core,discover (q,kept q))
  change ((tryFold request).getD core).1.Nodup
  have distinct : core.1.Nodup := (List.nodup_dedup _).filter _
  cases check : tryFold request with
  | none => exact distinct
  | some next => exact distinct.sublist (try_fold_sublist check)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev Q := encPair G V
private abbrev TG := encPair G G
private abbrev O := encOption encBool

set_option maxHeartbeats 1050000

theorem kept_poly : ComputableInPolyTime kept G V :=
  ColourDomain.HallPeel.keep_poly.comp ((id' (encIn := G)).prod initialise_poly)

private theorem lower_poly : ComputableInPolyTime lower Q G := by
  let f := fst Q N
  let test := bool_not.comp (contains f.snd' (snd Q N))
  let ns := filterWithInput (test := fun (p : Split) v => !p.2.contains v) (fst G V).fst' test
  exact induce_poly.comp ((fst G V).prod ns)

private theorem two_ports_poly : ComputableInPolyTime twoPorts V Es := by
  let fstName := ComputableInPolyTime.headD (encA := N) (encL := V) 0
  let sndName := fstName.comp (listTail N)
  let ordered := (binary_le' fstName sndName).ite (fstName.prod sndName) (sndName.prod fstName)
  let good := beq (length_list_binary' (id' (encIn := V))) (const 2)
  exact (good.ite (cons' ordered (const (encOut := Es) [])) (const [])).of_enc_eq (fun xs => by
    cases xs with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil => by_cases h : a ≤ b <;> simp [twoPorts,h]
        | cons c more => simp [twoPorts])

private theorem member_ports_poly : ComputableInPolyTime (fun p : (Graph × Graph) × Nat => memberPorts p.1.1 p.1.2 p.2)
    (encPair TG N) Es :=
  two_ports_poly.comp ((AutarkyProfile.dedup_poly N).comp
    (boundary_poly.comp ((fst TG N).fst'.prod
      (component_poly.comp ((fst TG N).snd'.prod (snd TG N))))))

attribute [local irreducible] ComputableInPolyTime encPair encList memberPorts lower in
private theorem port_rows_poly : ComputableInPolyTime
    (fun p : Graph × Graph => p.2.1.flatMap (memberPorts p.1 p.2)) TG Es :=
  flatMapWithInput (f := fun (p : Graph × Graph) s => memberPorts p.1 p.2 s) (snd G G).fst' member_ports_poly

attribute [local irreducible] ComputableInPolyTime encPair encList memberPorts lower in
theorem discover_poly : ComputableInPolyTime discover Q Es := by
  have parts : ComputableInPolyTime (fun p : Split => (p.1,lower p)) Q TG := (fst G V).prod lower_poly
  have all : ComputableInPolyTime (fun p : Split => (lower p).1.flatMap (memberPorts p.1 (lower p))) Q Es :=
    port_rows_poly.comp parts
  unfold discover
  exact (AutarkyProfile.dedup_poly E).comp all

attribute [local irreducible] ComputableInPolyTime encPair encList encOption in
theorem strip_poly : ComputableInPolyTime strip G G := by
  let quotient := OpenTwinQuotient.collapse_poly.comp scope_poly
  let split := (id' (encIn := G)).prod kept_poly
  let request := induce_poly.prod discover_poly
  let applyFold := optionGetDWithInput try_fold_poly (fst G Es)
  exact applyFold.comp (request.comp (split.comp quotient))

def pass (g : Graph) : Option Bool :=
  let out := strip g
  if decide (out.1.length < g.1.length) then CrownSideRepair.solveRepairedGraph out else none

def solveGraph (g : Graph) : Option Bool := (CrownSideRepair.solveRepairedGraph g).orElse fun _ => pass g

theorem pass_exact {g : Graph} {b : Bool} (hit : pass g = some b) : b = true ↔ Colourable g 3 := by
  by_cases small : (strip g).1.length < g.1.length
  · have prior : CrownSideRepair.solveRepairedGraph (strip g) = some b := by simpa [pass,small] using hit
    exact (CrownSideRepair.solve_repaired_graph_exact prior).trans (strip_exact g)
  · simp [pass,small] at hit

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) : b = true ↔ Colourable g 3 := by
  cases first : CrownSideRepair.solveRepairedGraph g with
  | some answer =>
    have eq : answer = b := by simpa [solveGraph,first] using hit
    exact CrownSideRepair.solve_repaired_graph_exact (eq ▸ first)
  | none => exact pass_exact (by simpa [solveGraph,first] using hit)

theorem solve_graph_preserves {g : Graph} {b : Bool} (hit : CrownSideRepair.solveRepairedGraph g = some b) :
    solveGraph g = some b := by simp [solveGraph,hit]

private theorem pass_poly : ComputableInPolyTime pass G O := by
  let first := fst G G
  let out := snd G G
  let small := binary_lt' (length_list_binary' out.fst') (length_list_binary' first.fst')
  exact (small.ite (CrownSideRepair.solve_repaired_graph_poly.comp out) (const (encOut := O) none)).comp
    ((id' (encIn := G)).prod strip_poly)

theorem solve_graph_poly : ComputableInPolyTime solveGraph G O :=
  (optionElimWithInput (body := fun (_ : Graph) b => some b) CrownSideRepair.solve_repaired_graph_poly
    pass_poly ((optionSome encBool).comp (snd G encBool))).of_enc_eq (fun g => by
      cases found : CrownSideRepair.solveRepairedGraph g <;> simp [solveGraph,found])

def solveCNF (f : CNF Nat) : Option Bool := solveGraph (WideRelativeCompletion.PairCompatibility.ObservedColour.compactAttack f)

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_graph_exact hit).trans (WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_exact f)

theorem solve_cnf_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_graph_poly.comp WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_poly

end CanonicalResidual.ColourApexFold.PairedRetraction
