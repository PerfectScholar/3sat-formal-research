import ResidualTernaryContextControlsAnswer

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier.Answer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.Unate (flip eval_flip)

def originalName (v : Nat) : Nat := 2*v

def controlName (v : Nat) : Nat := 2*v+1

def translate (l : Literal Nat) : Literal Nat := (originalName l.1,l.2)

def phaseLiteral (r : Row) : Literal Nat := (controlName r.2.1,!r.2.2)

def renderRow (r : Row) : CNF Nat :=
  let (x,y,z) := r.1
  let u := phaseLiteral r
  [[u,translate y],[u,translate z,flip (translate x)],[flip u,translate z,translate x]]

def render (f : Input) : CNF Nat := f.flatMap renderRow

private theorem phase_eval (b : Nat → Bool) (r : Row) :
    (phaseLiteral r).eval b = ((b ∘ controlName) r.2.1 ^^ r.2.2) := by
  unfold phaseLiteral
  change (b (controlName r.2.1) == !r.2.2) = (b (controlName r.2.1) ^^ r.2.2)
  cases b (controlName r.2.1) <;> cases r.2.2 <;> rfl

theorem renderRow_eval (r : Row) (b : Nat → Bool) :
    (renderRow r).eval b = allowed (value (b ∘ originalName) r.1) ((b ∘ controlName) r.2.1 ^^ r.2.2) := by
  have lit (l : Literal Nat) : (translate l).eval b = l.eval (b ∘ originalName) := rfl
  obtain ⟨⟨x,y,z⟩,g,t⟩ := r
  simp only [renderRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Bool.and_true,eval_flip,phase_eval,lit]
  cases (b ∘ controlName) g ^^ t <;> simp [allowed,value]

theorem render_eval (f : Input) (b : Nat → Bool) :
    (render f).eval b = true ↔ (specialize f (b ∘ controlName)).eval (b ∘ originalName) = true := by
  have locally : (render f).eval b = true ↔ ∀ r ∈ f, (renderRow r).eval b = true := by
    simp only [render,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  rw [locally,specialize_exact]
  simp only [renderRow_eval]

private def multiplex (a u : Nat → Bool) (v : Nat) : Bool := if v % 2 = 0 then a (v/2) else u (v/2)

private theorem multiplex_original (a u : Nat → Bool) : multiplex a u ∘ originalName = a := by
  funext n
  have m : originalName n % 2 = 0 := by unfold originalName; omega
  have q : originalName n / 2 = n := by unfold originalName; omega
  simp [Function.comp_apply,multiplex,m,q]

private theorem multiplex_control (a u : Nat → Bool) : multiplex a u ∘ controlName = u := by
  funext n
  have m : controlName n % 2 ≠ 0 := by unfold controlName; omega
  have q : controlName n / 2 = n := by unfold controlName; omega
  simp [Function.comp_apply,multiplex,m,q]

theorem render_sat (f : Input) : (render f).Satisfiable ↔ ∃ a u, (specialize f u).eval a = true := by
  constructor
  · rintro ⟨b,yes⟩
    exact ⟨_,_,(render_eval f b).mp yes⟩
  · rintro ⟨a,u,yes⟩
    refine ⟨multiplex a u,(render_eval ..).mpr ?_⟩
    rwa [multiplex_original,multiplex_control]

theorem render_width (f : Input) : ∀ c ∈ render f, c.length ≤ 3 := by
  intro c hc
  obtain ⟨r,_,row⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨x,y,z⟩,g,t⟩ := r
  simp only [renderRow,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl | rfl <;> simp

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair N B)

private theorem renderRow_poly : ComputableInPolyTime renderRow R F := by
  let t := fst T (encPair N B)
  let tag := snd T (encPair N B)
  let rename := (binary_mul' (const 2) (fst N B)).prod (snd N B)
  let neg := (fst N B).prod (bool_not.comp (snd N B))
  let x := rename.comp t.fst'
  let y := rename.comp t.snd'.fst'
  let z := rename.comp t.snd'.snd'
  let u := (binary_add' (binary_mul' (const 2) tag.fst') (const 1)).prod (bool_not.comp tag.snd')
  let nilLit := const (encIn := R) (encOut := C) ([] : Clause Nat)
  let nilRow := const (encIn := R) (encOut := F) ([] : CNF Nat)
  exact cons' (cons' u (cons' y nilLit)) (cons' (cons' u (cons' z (cons' (neg.comp x) nilLit)))
    (cons' (cons' (neg.comp u) (cons' z (cons' x nilLit))) nilRow))

theorem render_poly : ComputableInPolyTime render encInput F :=
  flatMapWithInput (f := fun (_ : Input) r => renderRow r) id' (renderRow_poly.comp (snd encInput R))

theorem answer_complete : NPComplete encHard answerSafe := by
  have view : ComputableInPolyTime (fun f : HardInput => f.1) encHard encInput := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encInput)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible encHard F answerSafe ThreeSAT := by
    refine ⟨fun f => render f.1,render_poly.comp view,fun f => ?_⟩
    change ((source f.1).Satisfiable ↔ ∃ a u, (specialize f.1 u).eval a = true) ↔
      (∀ c ∈ render f.1, c.length ≤ 3) ∧ (render f.1).Satisfiable
    exact ⟨fun h => ⟨render_width _,(render_sat _).mpr (h.mp f.2.live)⟩,
      fun h => ⟨fun _ => (render_sat _).mp h.2,fun _ => f.2.live⟩⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,answer_hard⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier.Answer
