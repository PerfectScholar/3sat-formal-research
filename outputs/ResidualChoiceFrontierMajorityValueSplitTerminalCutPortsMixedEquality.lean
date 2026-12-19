import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedExterior
import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsGraphNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source encForm encTriple)
open Merge (Edges connected connected_exact)

def equalities (f : Form) : Bool := f.all fun r => r.2.1 == r.2.2

def toEdges (f : Form) : Edges := f.map fun r => (r.1,r.2.1)

theorem equalities_exact (f : Form) : equalities f = true ↔ ∀ r ∈ f, r.2.1 = r.2.2 := by
  simp only [equalities,List.all_eq_true,beq_iff_eq]

theorem equality_source {f : Form} (valid : equalities f = true) (a : Nat → Bool) :
    Source f a ↔ Anchors.Respect (toEdges f) a := by
  have shape := (equalities_exact f).mp valid
  constructor
  · intro works e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    change a r.1 = a r.2.1
    have h := works r hr
    change a r.1 = a r.2.1 ∨ a r.1 = a r.2.2 at h
    rw [← shape r hr] at h
    exact h.elim id id
  · intro works r hr
    exact Or.inl (works (r.1,r.2.1) (List.mem_map_of_mem hr))

def splitComponents (g : Edges) (ps : Names) : Bool :=
  ps.any fun x => !(connected g (ps.headD 0) x)

theorem component_assignment (g : Edges) (root : Nat) :
    Anchors.Respect g (connected g root) := by
  rintro ⟨x,y⟩ used
  apply Bool.eq_iff_iff.mpr
  rw [connected_exact,connected_exact]
  exact ⟨fun h => h.tail (.inl used),fun h => h.tail (.inr used)⟩

theorem splitComponents_exact (g : Edges) (ps : Names) :
    splitComponents g ps = true ↔ ∃ a, Anchors.Respect g a ∧ Both ps a := by
  cases ps with
  | nil => simp [splitComponents,Both]
  | cons root tail =>
    constructor
    · intro yes
      obtain ⟨x,hx,found⟩ := List.any_eq_true.mp yes
      have missing : connected g root x = false := by simpa using found
      have present : connected g root root = true := (connected_exact ..).mpr .refl
      exact ⟨connected g root,component_assignment g root,⟨root,List.mem_cons_self,present⟩,⟨x,hx,missing⟩⟩
    · rintro ⟨a,obey,⟨x,hx,one⟩,⟨y,hy,zero⟩⟩
      by_contra! impossible
      have every (u : Nat) (hu : u ∈ root::tail) : connected g root u = true := by
        cases h : connected g root u
        · exact (impossible (List.any_eq_true.mpr ⟨u,hu,by simp [h]⟩)).elim
        · rfl
      have p := Anchors.path_equal obey ((connected_exact ..).mp (every x hx))
      have q := Anchors.path_equal obey ((connected_exact ..).mp (every y hy))
      exact Bool.noConfusion (one.symm.trans (p.symm.trans (q.trans zero)))

def solveEqualities (p : Form × Names) : Option Bool :=
  if equalities p.1 then some (splitComponents (toEdges p.1) p.2) else none

theorem solveEqualities_total {f : Form} (tag : equalities f = true) (ps : Names) :
    (solveEqualities (f,ps)).isSome = true := by simp [solveEqualities,tag]

theorem solveEqualities_sound {p : Form × Names} {answer : Bool}
    (hit : solveEqualities p = some answer) : answer = true ↔ Mixed p.1 p.2 := by
  unfold solveEqualities at hit
  split at hit
  · rename_i yes
    have shape := Option.some.inj hit
    rw [← shape,splitComponents_exact]
    unfold Mixed
    exact exists_congr (fun a => and_congr_left' (equality_source yes a).symm)
  · cases hit

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev F := encForm
private abbrev T := encTriple
private abbrev D := encPair F K
private abbrev S := encPair G K

private theorem equalities_poly : ComputableInPolyTime equalities F B := by
  let r := (snd F T).snd'
  have check := beq r.fst' r.snd'
  exact allWithInput (test := fun (_ : Form) (r : Triple) => r.2.1 == r.2.2) id' check

private theorem toEdges_poly : ComputableInPolyTime toEdges F G := by
  exact map ((fst N E).prod (snd N E).fst')

private theorem splitComponents_poly :
    ComputableInPolyTime (fun p : Edges × Names => splitComponents p.1 p.2) S B := by
  let context := fst S N
  have head := (headD (encA := N) 0).comp context.snd'
  have look := Merge.connected_poly.comp (context.fst'.prod (head.prod (snd S N)))
  exact anyWithInput (test := fun (p : Edges × Names) x => !(connected p.1 (p.2.headD 0) x))
    (snd G K) (bool_not.comp look)

theorem solveEqualities_poly : ComputableInPolyTime solveEqualities D (encOption B) := by
  let f := fst F K
  let names := snd F K
  have ready := equalities_poly.comp f
  have binary := splitComponents_poly.comp ((toEdges_poly.comp f).prod names)
  exact ready.ite ((optionSome B).comp binary) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
