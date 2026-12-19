import ResidualNAEQuadraticCliqueCubicClosure
import ResidualNAEQuadraticCliqueResidualNative
import ResidualNAEQuadraticReductionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 6300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev J := encPair I I
private abbrev M := encPair I (encPair I J)
private abbrev P := TripleBoundary.encPorts
private abbrev S := encSpoke
private abbrev Ss := encSpokes
private abbrev F := encPair S (encPair S S)
private abbrev Q := encPair U E
private abbrev X := encOption E
private abbrev O := encOption B

private theorem frame_poly : ComputableInPolyTime frame Ss F := by
  let ss := id' (encIn := Ss)
  let head := listHeadDWithInput ss (const (0,0))
  let atIndex (n : Nat) := head.comp (listDropWithInput ss (const n (encOut := U)))
  exact (head.prod ((atIndex 1).prod (atIndex 2))).of_enc_eq (fun xs => by
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ := xs <;> rfl)

private theorem ports_poly : ComputableInPolyTime ports F P := by
  let q := id' (encIn := F)
  exact q.fst'.fst'.prod (q.snd'.fst'.fst'.prod q.snd'.snd'.fst')

private theorem valid_poly : ComputableInPolyTime valid P B := by
  let p := id' (encIn := P)
  let a := p.fst'
  let b := p.snd'.fst'
  let c := p.snd'.snd'
  exact bool_and' (bool_not.comp (beq a b))
    (bool_and' (bool_not.comp (beq a c)) (bool_not.comp (beq b c)))

private theorem amplitude_poly (s : TripleBoundary.State) : ComputableInPolyTime (fun q => amplitude q s) F I := by
  let f := id' (encIn := F)
  let y := f.snd'.fst'.snd'
  let z := f.snd'.snd'.snd'
  have sign (b : Bool) {g : Frame → Int} (cost : ComputableInPolyTime g F I) :
      ComputableInPolyTime (fun q => intSpin b (g q)) F I := by
    cases b
    · exact intBin_neg.comp cost
    · exact cost
  exact intBin_add' (intBin_add' f.fst'.snd' (sign (!s.1) y)) (sign (!s.2) z)

private theorem table_poly : ComputableInPolyTime table F M := by
  have cost (s : TripleBoundary.State) : ComputableInPolyTime (fun q => -|amplitude q s|) F I :=
    (intBin_neg.comp (intBin_natCast.comp (intBin_natAbs.comp (amplitude_poly s)))).of_enc_eq
      (fun q => by simp)
  exact (cost (false,false)).prod ((cost (false,true)).prod ((cost (true,false)).prod (cost (true,true))))

attribute [local irreducible] ports table kept TripleBoundary.emit TripleBoundary.scale TripleBoundary.scaleRows in
private theorem raw_poly : ComputableInPolyTime (fun q : (Energy × Nat) × Frame => raw q.1.2 q.2 q.1.1)
    (encPair (encPair E N) F) E := by
  let e := (fst (encPair E N) F).fst'
  let v := (fst (encPair E N) F).snd'
  let f := snd (encPair E N) F
  let remaining := kept_poly.comp (v.prod e.snd')
  let p := ports_poly.comp f
  let tab := table_poly.comp f
  let patch := TripleBoundary.emit_poly.comp (p.prod tab)
  let d := TripleBoundary.scale_poly.comp tab
  let tail := TripleBoundary.scale_rows_poly.comp (d.prod remaining)
  exact (intBin_sub' (intBin_mul' d e.fst') patch.fst').prod (listAppend' patch.snd' tail)

attribute [local irreducible] Budget.normalize frame ports valid spokes raw in
theorem rewrite_at_poly : ComputableInPolyTime (fun q : Energy × Nat => rewriteAt q.1 q.2) (encPair E N) X := by
  let e := fst E N
  let v := snd E N
  let ss := Batch.spokes_poly.comp (v.prod e.snd')
  let q := frame_poly.comp ss
  let three := beq ((length_list_binary S).comp ss) (const 3)
  let allow := bool_and' three (valid_poly.comp (ports_poly.comp q))
  let proposed := normalize_poly.comp (raw_poly.comp ((id' (encIn := encPair E N)).prod q))
  let names := CliqueBalance.live_poly.comp proposed.snd'
  let accept := (contains names v).ite (const none) ((optionSome E).comp proposed)
  exact allow.ite accept (const none)

attribute [local irreducible] rewriteAt liveNames in
theorem next_poly : ComputableInPolyTime next E X :=
  findSome_poly (offer := rewriteAt) (CliqueBalance.live_poly.comp (snd I Ws)) rewrite_at_poly

#print axioms rewrite_at_poly
#print axioms next_poly

namespace Closure

attribute [local irreducible] Cubic.next FiveBoundary.Closure.next in
theorem next_poly : ComputableInPolyTime (fun q : Nat × Energy => next q.1 q.2) Q X := by
  let early := Cubic.next_poly.comp (snd U E)
  have ready := optionElimWithInput (body := fun (_ : Nat × Energy) (e : Energy) => some e)
    early FiveBoundary.Closure.next_poly ((optionSome E).comp (snd Q E))
  exact ready.of_enc_eq (fun q => by cases h : Cubic.next q.2 <;> simp [next,h])

theorem potential_poly : ComputableInPolyTime potential E U := by
  let es := snd I Ws
  let length := (length_list W).comp es
  let names := (length_list N).comp (CliqueBalance.live_poly.comp es)
  exact unary_add' length names

theorem close_poly : ComputableInPolyTime (fun q : Nat × Energy => close q.1 q.2) Q E :=
  FourBoundary.Closure.measured_poly potential_poly next_poly (fun _ {_ _} hit => (next_properties hit).2.1)

attribute [local irreducible] close CliqueBalance.Residual.terminal CliqueBalance.Residual.run in
private theorem after_close_poly : ComputableInPolyTime (fun q : Nat × Energy => afterClose q.1 q.2) Q O :=
  FourBoundary.or_else_poly (CliqueBalance.Residual.terminal_poly.comp ((fst U E).prod close_poly))
    CliqueBalance.Residual.run_poly

attribute [local irreducible] CliqueBalance.TwoClasses.fast afterClose in
theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O :=
  FourBoundary.or_else_poly (CliqueBalance.TwoClasses.fast_poly.comp (snd U E)) after_close_poly

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms next_poly
#print axioms close_poly
#print axioms solve_poly

end Closure
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic
