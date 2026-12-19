import ResidualNAEQuadraticCliqueDensePairs
import ResidualNAEQuadraticCliqueResidualHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 6900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev E := encEnergy

private theorem anchor_poly : ComputableInPolyTime anchor N N :=
  binary_mul' (const 2) id'

private theorem mate_poly : ComputableInPolyTime mate N N :=
  binary_add' anchor_poly (const 1)

theorem owners_poly : ComputableInPolyTime owners Ws Ns :=
  listAppend' (const (List.range 16)) ((map (binary_add' (id' (encIn := N)) (const 16))).comp live_poly)

theorem magnitude_poly : ComputableInPolyTime magnitude Ws I := by
  let abs := intBin_natAbs.comp (snd K I)
  exact intBin_add' (const 1) (intBin_natCast.comp (binary_sum.comp (map abs)))

private theorem lock_weight_poly : ComputableInPolyTime lockWeight Ws I := by
  let size := intBin_natCast.comp ((length_list_binary K).comp ((pairs_poly N).comp owners_poly))
  exact intBin_mul' (intBin_mul' (const 4) magnitude_poly) (intBin_add' size (const 1))

private theorem sign_poly : ComputableInPolyTime signBand N B := by
  let v := id' (encIn := N)
  have both := bool_and' (binary_le' (const 8) v) (binary_lt' v (const 16))
  exact both.of_enc_eq (fun x => by simp [signBand])

private theorem band_poly : ComputableInPolyTime (fun q : Int × Key => bandWeight q.1 q.2.1 q.2.2)
    (encPair I K) I := by
  let w := fst I K
  let key := snd I K
  let both := bool_and' (sign_poly.comp key.fst') (sign_poly.comp key.snd')
  exact both.ite (intBin_neg.comp w) w

theorem lock_row_poly : ComputableInPolyTime (fun q : Int × Nat => lockRow q.1 q.2)
    (encPair I N) W := by
  let v := snd I N
  exact ((anchor_poly.comp v).prod (mate_poly.comp v)).prod (intBin_neg.comp (fst I N))

private theorem neutral_pair_poly : ComputableInPolyTime (fun q : Int × Key => neutralPair q.1 q.2)
    (encPair I K) Ws := by
  let key := snd I K
  let w := band_poly
  let neg := intBin_neg.comp w
  let a := anchor_poly.comp key.fst'
  let b := anchor_poly.comp key.snd'
  let c := mate_poly.comp key.fst'
  let d := mate_poly.comp key.snd'
  let ab := (edge_poly.comp (a.prod b)).prod w
  let ad := (edge_poly.comp (a.prod d)).prod neg
  let cb := (edge_poly.comp (c.prod b)).prod neg
  let cd := (edge_poly.comp (c.prod d)).prod w
  exact cons' ab (cons' ad (cons' cb (cons' cd (const []))))

theorem neutral_rows_poly : ComputableInPolyTime (fun q : Int × List Nat => neutralRows q.1 q.2)
    (encPair I Ns) Ws := by
  let data := encPair I Ns
  let pair := (pairs_poly N).comp (snd I Ns)
  let code := neutral_pair_poly.comp ((fst data K).fst'.prod (snd data K))
  exact flatMapWithInput (f := fun (q : Int × List Nat) (p : Key) => neutralPair q.1 p) pair code

theorem source_row_poly : ComputableInPolyTime sourceRow W W := by
  let key := fst K I
  let code := anchor_poly.comp (binary_add' (id' (encIn := N)) (const 16))
  exact ((code.comp key.fst').prod (code.comp key.snd')).prod (snd K I)

theorem raw_poly : ComputableInPolyTime raw E E := by
  let es := snd I Ws
  let ns := owners_poly.comp es
  let k := magnitude_poly.comp es
  let m := lock_weight_poly.comp es
  let t := intBin_sub' (fst I Ws) (intBin_mul' m (intBin_natCast.comp ((length_list_binary N).comp ns)))
  have locks := mapWithInput (f := fun (e : Energy) v => lockRow (lockWeight e.2) v)
    ns (lock_row_poly.comp ((m.comp (fst E N)).prod (snd E N)))
  let stock := (map source_row_poly).comp es
  let extra := neutral_rows_poly.comp (k.prod ns)
  exact t.prod (listAppend' (listAppend' stock locks) extra)

theorem pad_poly : ComputableInPolyTime pad E E :=
  Recover.normalize_poly.comp (raw_poly.comp Recover.normalize_poly)

theorem P_eq_NP_of_padded_solver (solve : Energy → Bool) (time : ComputableInPolyTime solve E B)
    (correct : ∀ e, solve (pad e) = true ↔ Feasible (pad e))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  let prep := (snd encUnary E).comp Residual.source_poly
  refine ⟨fun f => solve (pad (Residual.source f).2),time.comp (pad_poly.comp prep),fun f => ?_⟩
  exact (((correct _).trans (pad_exact _)).trans (Residual.source_exact f)).symm

#print axioms raw_poly
#print axioms pad_poly
#print axioms P_eq_NP_of_padded_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
