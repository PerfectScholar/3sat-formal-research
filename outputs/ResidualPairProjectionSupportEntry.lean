import ResidualPairProjectionSupportNative

namespace CanonicalResidual.PairProjectionSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input outsideRows)

set_option maxHeartbeats 820000

def promising (p : Input) (g : CNF Nat) : Bool :=
  decide ((outsideRows p ++ g).length < p.1.length)

def improveOn (k : Nat) (p : Input) (vs : List Nat) : Option (CNF Nat) :=
  if vs.length ≤ k*3 then
    ((options k 3 vs).find? fun g => promising p g && check (k*3) p vs g).map (outsideRows p ++ ·)
  else none

def improve (k : Nat) (p : Input) : Option (CNF Nat) := improveOn k p (support p)

theorem improve_has_summary {k : Nat} {p : Input} {out : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (found : improve k p = some out) :
    ∃ g : CNF Nat, out = outsideRows p ++ g ∧ g.length ≤ k ∧ (∀ r ∈ g,r.length ≤ 3) ∧
      out.length < p.1.length ∧ ∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection p).eval a := by
  unfold improve improveOn at found
  split at found
  · rename_i fits
    obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp found
    have used := List.mem_of_find?_eq_some chosen
    have tests : promising p g = true ∧ check (k*3) p (support p) g = true :=
      Bool.and_eq_true_iff.mp (List.find?_some (p:=fun g => promising p g && check (k*3) p (support p) g) chosen)
    have fit := mem_options.mp used
    have agrees := (check_exact width fits used).mp tests.2
    exact ⟨g,rfl,fit.1,fun r hr => (fit.2 r hr).1,of_decide_eq_true tests.1,
      fun a => (agrees a).trans (eval_eq p a)⟩
  · simp at found

theorem improve_complete {k : Nat} {p : Input} {g : CNF Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (few : g.length ≤ k) (small : ∀ r ∈ g,r.length ≤ 3)
    (better : (outsideRows p ++ g).length < p.1.length)
    (rep : ∀ a : Nat → Bool,g.eval a = (PairProjection.localProjection p).eval a) :
    (improve k p).isSome = true := by
  have same (a : Nat → Bool) := (rep a).trans (eval_eq p a).symm
  have fits := support_bound width same few small
  have used : trim (support p) g ∈ options k 3 (support p) := trim_in_options few small
  have checked := (check_exact width fits used).mpr (trim_representative width same)
  have promisingNow : promising p (trim (support p) g) = true := by
    apply decide_eq_true
    simp only [List.length_append] at better ⊢
    exact (Nat.add_le_add_left (trim_length _ _) _).trans_lt better
  rw [improve,improveOn,ite_eq_left fits]
  cases h : (options k 3 (support p)).find? (fun g => promising p g && check (k*3) p (support p) g)
  · exact (List.find?_eq_none.mp h _ used (Bool.and_eq_true_iff.mpr ⟨promisingNow,checked⟩)).elim
  · rfl

theorem improve_exact {k : Nat} {p : Input} {out : CNF Nat} (found : improve k p = some out)
    (width : ∀ r ∈ p.1,r.length ≤ 3) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨g,rfl,_,_,_,same⟩ := improve_has_summary width found
  rw [← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,CNF.eval_append,same]

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev Vs := encList N
private abbrev X := PairProjection.encInput
private abbrev D := encPair X Vs
private abbrev H := encPair D C

theorem promising_poly : ComputableInPolyTime
    (fun q : Input × CNF Nat => promising q.1 q.2) (encPair X C) B := by
  let p := fst X C
  let result := listAppend' (PairProjection.outsideRows_poly.comp p) (snd X C)
  exact unary_lt' ((length_list R).comp result) ((length_list R).comp p.fst')

attribute [local irreducible] promising options check in
theorem improveOn_poly (k : Nat) : ComputableInPolyTime
    (fun q : Input × List Nat => improveOn k q.1 q.2) D (encOption C) := by
  have fit := unary_le' ((length_list N).comp (snd X Vs)) (const (k*3))
  have shortened := promising_poly.comp ((fst D C).fst'.prod (snd D C))
  have search := findWithInput (test := fun (q : Input × List Nat) g =>
    promising q.1 g && check (k*3) q.1 q.2 g) ((options_poly k 3).comp (snd X Vs))
    (bool_and' shortened (check_poly (k*3)))
  have result := listAppend' (PairProjection.outsideRows_poly.comp (fst D C).fst') (snd D C)
  have chosen := optionMapWithInput (f := fun (q : Input × List Nat) g => outsideRows q.1 ++ g) search result
  refine (fit.ite chosen (const none)).of_enc_eq ?_
  rintro ⟨p,vs⟩
  simp only [improveOn,Function.comp_apply,decide_eq_true_eq]
  rfl

theorem improve_poly (k : Nat) : ComputableInPolyTime (improve k) X (encOption C) :=
  (improveOn_poly k).comp (id'.prod support_poly)

def pick (k : Nat) (f : CNF Nat) : Option (Nat × Nat) :=
  (PairUniversalErase.pairs f).find? fun p => (improve k (f,p)).isSome

def step (k : Nat) (f : CNF Nat) : CNF Nat :=
  (pick k f).elim f fun p => (improve k (f,p)).elim f id

theorem step_sat (k : Nat) (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
    (step k f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick k f with
  | none => simp [step,chosen]
  | some p =>
    cases h : improve k (f,p) with
    | none => simp [step,chosen,h]
    | some out =>
      simp only [step,chosen,Option.elim_some,h,id_eq]
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,_,good⟩ := (improve_exact h width a).mp model
        exact ⟨b,good⟩
      · rintro ⟨a,model⟩
        exact ⟨a,(improve_exact h width a).mpr ⟨a,fun _ _ _ => rfl,model⟩⟩

private abbrev P := encPair N N

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) C (encOption P) :=
  findWithInput (test := fun f p => (improve k (f,p)).isSome)
    PairUniversalErase.pairs_poly (optionIsSome (improve_poly k))

attribute [local irreducible] pick improve in
theorem step_poly (k : Nat) : ComputableInPolyTime (step k) C C := by
  have applyChosen : ComputableInPolyTime (fun p : Input => (improve k p).elim p.1 id) X C :=
    optionElimWithInput (body := fun (_ : Input) g => g) (improve_poly k) (fst C P) (snd X C)
  exact optionElimWithInput (body := fun f p => (improve k (f,p)).elim f id) (pick_poly k) id' applyChosen

end CanonicalResidual.PairProjectionSupport
