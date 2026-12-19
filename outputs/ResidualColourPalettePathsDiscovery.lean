import ResidualColourPalettePaths
import ResidualColourPairedRetractionDiscovery

namespace CanonicalResidual.ColourApexFold.PalettePaths

open CrownRecovery (degree)
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph

def anchors (g : Graph) : List Nat := g.1.dedup.filter fun v => degree g v == 4

def trio (xs : List Nat) : Option Trio := match xs with
  | [a,b,c] => some (a,b,c)
  | _ => none

def fitsStem (g : Graph) (as : List Nat) (a v : Nat) : Bool :=
  !as.contains v && (as.all fun b => adjacent g v b == (a != b))

def stemFor (g : Graph) (as : List Nat) (a : Nat) : Nat := (g.1.find? (fitsStem g as a)).getD a

def assemble (g : Graph) : Option Setup :=
  (trio (anchors g)).map fun a =>
    (g,a,(stemFor g (slots a) a.1,stemFor g (slots a) a.2.1,stemFor g (slots a) a.2.2))

def tryCondense (g : Graph) : Option Graph := (assemble g).bind fun p => if ready p then some (reduced p) else none

theorem assemble_graph {g : Graph} {p : Setup} (built : assemble g = some p) : p.1 = g := by
  cases found : trio (anchors g) with
  | none => simp [assemble,found] at built
  | some a =>
    have eq := Option.some.inj (by simpa only [assemble,found,Option.map_some] using built :
      some (g,a,(stemFor g (slots a) a.1,stemFor g (slots a) a.2.1,stemFor g (slots a) a.2.2)) = some p)
    exact (congrArg Prod.fst eq).symm

theorem try_condense_exact {g out : Graph} (hit : tryCondense g = some out) : Colourable out 3 ↔ Colourable g 3 := by
  cases phase : assemble g with
  | none => simp [tryCondense,phase] at hit
  | some p =>
    by_cases fits : ready p = true
    · have eq : reduced p = out := by simpa [tryCondense,phase,fits] using hit
      rw [← eq,← assemble_graph phase]
      exact reduced_exact fits
    · simp [tryCondense,phase,fits] at hit

theorem reduced_smaller {p : Setup} (shell : Shell p) : (reduced p).1.length < p.1.1.length := by
  have keep : (terminals p).length ≤ (others p).length := List.length_filter_le ..
  have less : (others p).length < p.1.1.dedup.length := by
    obtain ⟨anchor,listed⟩ : ∃ anchor,anchor ∈ slots p.2.1 := ⟨p.2.1.1,List.mem_cons_self⟩
    have live := List.mem_dedup.mpr (shell.live (List.mem_append_left _ listed))
    refine List.length_filter_lt_length_iff_exists.mpr ⟨anchor,live,?_⟩
    simp [listed]
  have bulk : (reduced p).1.length ≤ (terminals p).length := by
    unfold reduced SignedPairs.PaletteQuotient.graph SignedPairs.PaletteQuotient.roots
    exact (List.dedup_sublist _).length_le.trans (by simp [constraints])
  exact (bulk.trans keep).trans_lt (less.trans_le (List.dedup_sublist _).length_le)

theorem try_condense_progress {g out : Graph} (hit : tryCondense g = some out) : out.1.length < g.1.length := by
  cases phase : assemble g with
  | none => simp [tryCondense,phase] at hit
  | some p =>
    by_cases fits : ready p = true
    · have eq : reduced p = out := by simpa [tryCondense,phase,fits] using hit
      rw [← eq,← assemble_graph phase]
      exact reduced_smaller (ready_exact.mp fits).1
    · simp [tryCondense,phase,fits] at hit

def solveGraph (g : Graph) : Option Bool :=
  (PairedRetraction.solveGraph g).orElse fun _ => (tryCondense g).bind PairedRetraction.solveGraph

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases existing : PairedRetraction.solveGraph g with
  | some choice =>
    have eq : choice = b := by simpa [solveGraph,existing] using hit
    exact PairedRetraction.solve_graph_exact (eq ▸ existing)
  | none =>
    cases new : tryCondense g with
    | none => simp [solveGraph,existing,new] at hit
    | some out =>
      have solved : PairedRetraction.solveGraph out = some b := by simpa [solveGraph,existing,new] using hit
      exact (PairedRetraction.solve_graph_exact solved).trans (try_condense_exact new)

theorem solve_graph_preserves {g : Graph} {b : Bool} (hit : PairedRetraction.solveGraph g = some b) :
    solveGraph g = some b := by simp [solveGraph,hit]

end CanonicalResidual.ColourApexFold.PalettePaths
