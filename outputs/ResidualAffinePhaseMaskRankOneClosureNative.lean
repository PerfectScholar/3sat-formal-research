import ResidualAffinePhaseMaskRankOneClosure
import ResidualAffineFrameRankOneNative
import ResidualAffinePhaseMaskPlaneNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev O := encOption B
private abbrev M := encOption E
private abbrev T := encPair R M
private abbrev Ts := encList T

private theorem deny_poly : ComputableInPolyTime AffineClauseVolume.deny R G := by
  have opposite : ComputableInPolyTime AffineClauseVolume.opposite L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact map (AffineClauseLearning.pin_poly.comp opposite)

private theorem negate_poly : ComputableInPolyTime AffineWidthTwo.negate E E := by
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  exact encAffineEquation_mk_polyTime N vars (bool_not.comp rhs)

attribute [local irreducible] AffineFrameRankOne.one XORSAT.solve in
theorem inspect_poly : ComputableInPolyTime inspect (encPair G R) M := by
  let F := fst G R
  let D := deny_poly.comp (snd G R)
  have live := XORSAT.computableInPolyTime_solve.comp (listAppend' D F)
  have witness := AffineFrameRankOne.one_poly.comp (F.prod D)
  have changed := optionMapWithInput (f := fun (_ : Equations × Row) e => AffineWidthTwo.negate e)
    witness (negate_poly.comp (snd (encPair G R) E))
  exact live.ite changed (const (some (⟨[],false⟩ : Eqn)))

theorem tagged_poly : ComputableInPolyTime tagged Q Ts := by
  let q := fst Q R
  let c := snd Q R
  exact mapWithInput (f := fun (q : Query) c => (c,inspect (q.1,c))) (snd G C)
    (c.prod (inspect_poly.comp (q.fst'.prod c)))

theorem extracted_poly : ComputableInPolyTime extracted Ts G := by
  have single := cons' (snd M E) (const [])
  have rows := optionElimWithInput (body := fun (_ : Option Eqn) e => [e])
    (id' (encIn := M)) (const ([] : Equations)) single
  have flattening := (flatten E).comp (map (rows.comp (snd R M)))
  exact flattening.of_enc_eq (fun ts => by
    simp only [extracted,Function.comp_apply]
    rfl)

theorem pending_poly : ComputableInPolyTime pending Ts C := by
  let marks := snd R M
  have keep := filter (bool_not.comp (optionIsSome marks))
  exact ((map (fst R M)).comp keep).of_enc_eq (fun ts => by
    have same : (fun p : Row × Option Eqn => p.2.isNone) = (fun p => !p.2.isSome) := by
      funext p
      cases p.2 <;> rfl
    simp only [pending,same,Function.comp_apply]
    rfl)

attribute [local irreducible] tagged extracted pending in
theorem step_poly : ComputableInPolyTime step Q Q := by
  let joined := encPair G Ts
  have initial := (fst G C).prod tagged_poly
  let tags := snd G Ts
  have assembled := (listAppend' (extracted_poly.comp tags) (fst G Ts)).prod (pending_poly.comp tags)
  exact assembled.comp initial

private theorem pool_poly : ComputableInPolyTime pool C G := by
  have literals := flatten L
  have eqs := (map AffineClauseLearning.pin_poly).comp literals
  exact (cons' (const (⟨[],false⟩ : Eqn)) (cons' (const (⟨[],true⟩ : Eqn)) eqs)).of_enc_eq
    (fun f => by simp only [pool,AffineUnitPropagation.available,List.flatMap_id,Function.comp_apply]; rfl)

private theorem board_bits (xs allowed : Equations) (sub : xs ⊆ allowed) :
    (G xs).length ≤ xs.length * (G allowed).length := by
  induction xs with
  | nil =>
    change ((encList E) []).length ≤ _
    simp
  | cons e es ih =>
    have head := length_encList_sublist E (List.singleton_sublist.mpr (sub List.mem_cons_self))
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    change ((encList E) es).length ≤ es.length * ((encList E) allowed).length at tail
    change ((encList E) (e::es)).length ≤ (e::es).length * ((encList E) allowed).length
    simp only [encList_cons,length_frame,List.length_append,encList_nil,List.length_nil,Nat.add_zero] at head
    simp only [encList_cons,length_frame,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem close_poly : ComputableInPolyTime close Q Q := by
  let board := fst G C
  let formula := snd G C
  let count := (length_list R).comp formula
  let allowed := listAppend' board (pool_poly.comp formula)
  have tally := unary_add' ((length_list E).comp board) count
  have terms : PolyBounded (fun q : Query => (Q q).length) (fun q => q.1.length + q.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using tally.polyBounded_length
  have storage := terms.mul allowed.polyBounded_length
  have bound := (((PolyBounded.const 2).mul storage).add (.const 1)).add formula.polyBounded_length
  refine iterateWith (par := id) (step := fun (_ : Query) => step) id' count id'
    (step_poly.comp (snd Q Q)) bound ?_
  intro q i _
  obtain ⟨affine,ordinary,fixed⟩ := iterate_scope q i
  let current := step^[i] q
  have amount : current.1.length ≤ q.1.length + q.2.length := by
    change current.1.length + current.2.length = q.1.length + q.2.length at fixed
    omega
  have bits := (board_bits _ _ affine).trans (Nat.mul_le_mul_right _ amount)
  have keep := length_encList_sublist R ordinary
  change (C current.2).length ≤ (C q.2).length at keep
  change (Q current).length ≤ 2 * ((q.1.length + q.2.length) * (G (q.1 ++ pool q.2)).length)
    + 1 + (C q.2).length
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ bits) _) keep

theorem solve_poly : ComputableInPolyTime solve Q O := PlaneWords.solve_poly.comp close_poly

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure
