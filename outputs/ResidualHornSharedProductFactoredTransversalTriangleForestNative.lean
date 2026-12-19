import ResidualHornSharedProductFactoredTransversalTriangleForest
import ResidualHornSharedProductFactoredTransversalFansNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 4400000
attribute [local irreducible] ComputableInPolyTime

abbrev encMask := encPair encBool (encPair encBool encBool)
abbrev encPlanRow := encPair encNat (encOption encNat)
abbrev encPlan := encList encPlanRow
abbrev encTable := encList (encPair encNat encMask)
abbrev encGraph := encList (encPair encNat encNat)

private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encMask
private abbrev E := encPlanRow
private abbrev S := encPlan
private abbrev Cell := encPair N M
private abbrev T := encTable
private abbrev Gr := encGraph
private abbrev O := encOption T
private abbrev GM := encPair Gr (encPair N N)
private abbrev PM := encPair GM (encPair M M)
private abbrev AQ := encPair (encPair Gr E) T
private abbrev RQ := encPair Gr (encPair S T)

private theorem lookup_poly :
    ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2) (encPair T N) M := by
  let q := encPair T N
  let where_ := findWithInput (test := fun (p : Table × Nat) cell => cell.1 == p.2)
    (fst T N) (beq (snd q Cell).fst' (fst q Cell).snd')
  exact (optionElimWithInput (body := fun (_ : Table × Nat) (cell : Nat × Mask) => cell.2)
    where_ (const (false,false,false)) (snd q Cell).snd').of_enc_eq
      (fun p => by cases hit : p.1.find? (fun c => c.1 == p.2) <;> simp [lookup,hit])

private theorem possible_poly : ComputableInPolyTime possible M B :=
  bool_or' (bool_or' (fst B (encPair B B)) (snd B (encPair B B)).fst') (snd B (encPair B B)).snd'

private theorem compatible_poly (j k : Nat) :
    ComputableInPolyTime (fun p : Fans.Graph × (Nat × Nat) =>
      compatible p.1 p.2.1 j p.2.2 k) GM B := by
  let xy := snd Gr (encPair N N)
  let coords := ((slot_binary_poly j).comp xy.fst').prod ((slot_binary_poly k).comp xy.snd')
  exact bool_not.comp (Fans.adjacent_poly.comp ((fst Gr (encPair N N)).prod coords))

private theorem propagate_poly :
    ComputableInPolyTime (fun p : (Fans.Graph × (Nat × Nat)) × (Mask × Mask) =>
      propagate p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) PM M := by
  let masks := snd GM (encPair M M)
  let env := fst GM (encPair M M)
  let m := masks.fst'
  let a := masks.snd'
  let support (k : Nat) :=
    bool_or'
      (bool_or' (bool_and' m.fst' ((compatible_poly 0 k).comp env))
        (bool_and' m.snd'.fst' ((compatible_poly 1 k).comp env)))
      (bool_and' m.snd'.snd' ((compatible_poly 2 k).comp env))
  exact (bool_and' a.fst' (support 0)).prod
    ((bool_and' a.snd'.fst' (support 1)).prod (bool_and' a.snd'.snd' (support 2)))

private theorem advance_poly :
    ComputableInPolyTime (fun q : (Fans.Graph × PlanRow) × Table => advance q.1.1 q.1.2 q.2) AQ O := by
  let base := fst (encPair Gr E) T
  let rows := snd (encPair Gr E) T
  let child := base.snd'.fst'
  let childMask := lookup_poly.comp (rows.prod child)
  let root := (possible_poly.comp childMask).ite ((optionSome T).comp rows) (const none)
  let parentA := snd AQ N
  let parentCtx := fst AQ N
  let table := rows.comp parentCtx
  let groups := (child.comp parentCtx).prod parentA
  let data := ((base.fst'.comp parentCtx).prod groups).prod
    ((childMask.comp parentCtx).prod (lookup_poly.comp (table.prod parentA)))
  let merge := (optionSome T).comp
    (cons' (parentA.prod (propagate_poly.comp data)) table)
  exact (optionElimWithInput (body := fun (q : (Fans.Graph × PlanRow) × Table) (u : Nat) =>
    some ((u,propagate q.1.1 q.1.2.1 u (lookup q.2 q.1.2.1) (lookup q.2 u))::q.2))
      base.snd'.snd' root merge).of_enc_eq (fun q => by cases h : q.1.2.2 <;> simp [advance,h,Function.comp_def])

private theorem fold_step_poly :
    ComputableInPolyTime (fun q : ((Fans.Graph × (Plan × Table)) × Option Table) × PlanRow =>
      q.1.2.bind (advance q.1.1.1 q.2)) (encPair (encPair RQ O) E) O := by
  let P := encPair (encPair RQ O) E
  let row := (snd (encPair RQ O) E).comp (fst P T)
  let gr := (fst P T).fst'.fst'.fst'
  let body := advance_poly.comp ((gr.prod row).prod (snd P T))
  let prog := optionElimWithInput
    (body := fun (q : ((Fans.Graph × (Plan × Table)) × Option Table) × PlanRow) t =>
      advance q.1.1.1 q.2 t)
    (fst (encPair RQ O) E).snd' (const none) body
  exact prog.of_enc_eq (fun q => by cases q.1.2 <;> rfl)

theorem advance_masks (g : Fans.Graph) (e : PlanRow) {t out : Table}
    (hit : advance g e t = some out) : out.length ≤ t.length+1 := by
  cases h : e.2 with
  | none =>
    by_cases live : possible (lookup t e.1) = true
    · have eq : t = out := by simpa [advance,h,live] using hit
      subst out
      omega
    · simp [advance,h,live] at hit
  | some p =>
    have eq := Option.some.inj (show some ((p,propagate g e.1 p (lookup t e.1) (lookup t p))::t) = some out by
      simpa only [advance,h] using hit)
    rw [← eq,List.length_cons]

theorem processed_masks (g : Fans.Graph) (s : Plan) {t out : Table}
    (hit : s.foldl (fun pending e => pending.bind (advance g e)) (some t) = some out) :
    out.length ≤ t.length+s.length := by
  have none_stays (nodes : Plan) :
      nodes.foldl (fun pending e => pending.bind (advance g e)) (none : Option Table) = none := by
    induction nodes with
    | nil => rfl
    | cons e nodes ih => exact ih
  induction s generalizing t with
  | nil =>
    obtain rfl : t = out := Option.some.inj hit
    simp
  | cons e rest ih =>
    cases h : advance g e t with
    | none =>
      rw [List.foldl_cons,Option.bind_some,h,none_stays] at hit
      contradiction
    | some next =>
      have later : out.length ≤ next.length+rest.length :=
        ih (by simpa only [List.foldl_cons,Option.bind_some,h] using hit)
      have extra := advance_masks g e h
      simp only [List.length_cons]
      omega

private theorem step_growth (g : Fans.Graph) (s : Plan) (t : Table) (acc : Option Table)
    (e : PlanRow) (used : e ∈ s) :
    (O (acc.bind (advance g e))).length ≤ (O acc).length + (4*(RQ (g,s,t)).length+17) := by
  cases acc with
  | none => simp
  | some tab =>
    cases hit : e.2 with
    | none =>
      by_cases live : possible (lookup tab e.1) = true
      · simp [advance,hit,live]
      · have dead : advance g e tab = none := by simp [advance,hit,live]
        simp only [Option.bind_some,dead,encOption_none,encOption_some,List.length_cons,List.length_nil]
        omega
    | some u =>
      have bitsE : (E e).length ≤ (RQ (g,s,t)).length := (length_le_encList_of_mem E used).trans
        ((length_le_encPair_left S T (s,t)).trans (length_le_encPair_right Gr (encPair S T) (g,s,t)))
      have bitsU : (encNat u).length ≤ (RQ (g,s,t)).length := by
        have sz : (E e).length = 2*(N e.1).length+1+((encNat u).length+1) := by
          simp only [E,encPlanRow,length_encPair,hit,encOption_some,List.length_cons]
        have within : (encNat u).length ≤ (E e).length := by rw [sz]; omega
        exact within.trans bitsE
      have maskBits (m : Mask) : (M m).length = 7 := by
        obtain ⟨a,b,c⟩ := m
        cases a <;> cases b <;> cases c <;> decide
      simp only [Option.bind_some,advance,hit,O,encOption_some,List.length_cons,T,encTable,
        encList_cons,List.length_append,length_frame,length_encPair,maskBits]
      simp only [RQ,T,encTable,length_encPair] at bitsU
      omega

theorem forest_run_poly :
    ComputableInPolyTime (fun p : Fans.Graph × (Plan × Table) => run p.1 p.2.1 p.2.2) RQ B := by
  let data := snd Gr (encPair S T)
  have rows := foldlWithInput_of_bounded_growth (encA := E) (encL := S) (encB := O)
    (list := fun p : Fans.Graph × (Plan × Table) => p.2.1)
    (step := fun p st e => st.bind (advance p.1 e))
    (growth := fun p => 4*(RQ p).length+17) ((optionSome T).comp data.snd')
    ⟨data.fst',fold_step_poly,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 17),
      fun ⟨g,s,t⟩ acc e used => step_growth g s t acc e used⟩
  exact optionIsSome rows

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest
