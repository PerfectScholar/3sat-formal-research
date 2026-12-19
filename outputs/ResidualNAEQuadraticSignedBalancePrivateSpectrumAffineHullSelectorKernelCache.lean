import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelQuotient
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (encVector)
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

abbrev BindingTable := List (Nat×(Nat×Bool))

def bindingTable (ctx : Context) : BindingTable := ctx.1.map fun x=>(x,binding ctx x)

def cached (bt : BindingTable) (x : Nat) : Nat×Bool :=
  ((bt.find? fun p=>p.1==x).map Prod.snd).getD (0,false)

theorem cached_exact (ctx : Context) (x : Nat) (xm : x∈ctx.1) :
    cached (bindingTable ctx) x=binding ctx x := by
  unfold cached
  cases h : (bindingTable ctx).find? (fun p=>p.1==x) with
  | none =>
    have mem : (x,binding ctx x)∈bindingTable ctx := List.mem_map_of_mem xm
    exact False.elim ((List.find?_eq_none.mp h _ mem) (by simp))
  | some p =>
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have eq : y=x := beq_iff_eq.mp (List.find?_some (p:=fun (p : Nat×(Nat×Bool))=>p.1==x) h)
    simp [eq]

def movedCached (bt : BindingTable) (w : Weight) : Weight :=
  let p := cached bt w.1
  (p.1,if p.2 then -w.2 else w.2)

def compressedCached (ctx : Context) (vs : System) : System :=
  let bt := bindingTable ctx
  vs.map fun v=>canonical (v.map (movedCached bt))

theorem compressed_cached_exact (vs : System) :
    compressedCached (names vs,basis vs) vs=compressed (names vs,basis vs) vs := by
  unfold compressedCached compressed
  apply List.map_congr_left
  intro v vm
  congr 1
  unfold rekey
  apply List.map_congr_left
  intro w wm
  have xm := names_cover vs v vm (List.mem_map_of_mem wm)
  simp [movedCached,moved,cached_exact (names vs,basis vs) w.1 xm]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := encRat
private abbrev W := encList R
private abbrev Ws := encList W
private abbrev I := encIntBin
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev C := encPair Ns Ws
private abbrev K := encPair Ws (encPair U U)
private abbrev D := encPair U B
private abbrev F := encPair N D
private abbrev Bt := encList F
private abbrev A := encPair N I

theorem related_poly : ComputableInPolyTime (fun p : Words×Nat×Nat=>related p.1 p.2.1 p.2.2) K B :=
  bool_or' same_poly opposite_poly

attribute [local irreducible] related same in
theorem representative_poly : ComputableInPolyTime
    (fun p : Words×Nat×Nat=>representative p.1 p.2.1 p.2.2) K D := by
  let ctx := fst K U
  let j := snd K U
  let test := related_poly.comp (ctx.fst'.prod (ctx.snd'.snd'.prod j))
  let found := findWithInput (test:=fun (p : Words×Nat×Nat) j=>related p.1 p.2.2 j)
    (unary_range' (snd Ws (encPair U U)).fst') test
  let pick := optionElimWithInput (body:=fun (_ : Words×Nat×Nat) j=>j)
    found (snd Ws (encPair U U)).snd' (snd K U)
  let samePick := same_poly.comp ((fst K U).fst'.prod ((fst K U).snd'.snd'.prod (snd K U)))
  apply (((snd K U).prod (bool_not.comp samePick)).comp (id'.prod pick)).of_enc_eq
  intro p
  cases h : (List.range p.2.1).find? (related p.1 p.2.2) <;> simp [representative,h]

attribute [local irreducible] representative in
theorem binding_poly : ComputableInPolyTime (fun p : Context×Nat=>binding p.1 p.2) (encPair C N) D := by
  let ctx := fst C N
  let ix := idxOfWithInput ctx.fst' (snd C N)
  let n := (length_list N).comp ctx.fst'
  exact representative_poly.comp (ctx.snd'.prod (n.prod ix))

attribute [local irreducible] binding in
theorem binding_table_poly : ComputableInPolyTime bindingTable C Bt :=
  mapWithInput (f:=fun (ctx : Context) x=>(x,binding ctx x)) (fst Ns Ws)
    ((snd C N).prod binding_poly)

theorem cached_poly : ComputableInPolyTime (fun p : BindingTable×Nat=>cached p.1 p.2) (encPair Bt N) D := by
  let ctx := fst (encPair Bt N) F
  let item := snd (encPair Bt N) F
  let found := findWithInput (test:=fun (p : BindingTable×Nat) e=>e.1==p.2)
    (fst Bt N) (beq item.fst' ctx.snd')
  apply (optionElimWithInput (body:=fun (_ : BindingTable×Nat) e=>e.2) found
    (const (encOut:=D) (0,false)) ((snd (encPair Bt N) F).snd')).of_enc_eq
  intro p
  cases h : p.1.find? (fun e=>e.1==p.2) <;> simp [cached,h]

attribute [local irreducible] cached in
theorem moved_cached_poly : ComputableInPolyTime (fun p : BindingTable×Weight=>movedCached p.1 p.2) (encPair Bt A) A := by
  let bind := cached_poly.comp ((fst Bt A).prod (snd Bt A).fst')
  let stage := bind.prod (snd Bt A).snd'
  let p := fst D I
  let w := snd D I
  exact (((unary_to_binary.comp p.fst').prod (p.snd'.ite (intBin_neg.comp w) w)).comp stage)

theorem nonzero_poly : ComputableInPolyTime nonzero V V :=
  filter (bool_not.comp (beq (snd N I) (const 0)))

attribute [local irreducible] JointReach.coeffAt nonzero in
theorem canonical_poly : ComputableInPolyTime canonical V V := by
  let ns := (AutarkyProfile.dedup_poly N).comp TallyProject.names_poly
  let cell := (snd V N).prod JointReach.coeff_poly
  exact nonzero_poly.comp (mapWithInput (f:=fun (v : Vector) x=>(x,JointReach.coeffAt v x)) ns cell)

attribute [local irreducible] bindingTable movedCached canonical in
theorem compressed_cached_poly : ComputableInPolyTime (fun p : Context×System=>compressedCached p.1 p.2) (encPair C Vs) Vs := by
  let stage := (binding_table_poly.comp (fst C Vs)).prod (snd C Vs)
  let w := snd (encPair Bt Vs) V
  let weight := snd (encPair (encPair Bt Vs) V) A
  let bank := (fst (encPair (encPair Bt Vs) V) A).fst'.fst'
  have row : ComputableInPolyTime (fun p : (BindingTable×System)×Vector=>p.2.map (movedCached p.1.1))
      (encPair (encPair Bt Vs) V) V :=
    mapWithInput (f:=fun (p : (BindingTable×System)×Vector) w=>movedCached p.1.1 w)
    w (moved_cached_poly.comp (bank.prod weight))
  have canonicalRow : ComputableInPolyTime (fun p : (BindingTable×System)×Vector=>canonical (p.2.map (movedCached p.1.1)))
      (encPair (encPair Bt Vs) V) V := canonical_poly.comp row
  let rows := mapWithInput (f:=fun (p : BindingTable×System) v=>canonical (v.map (movedCached p.1)))
    (snd Bt Vs) canonicalRow
  exact rows.comp stage

#print axioms cached_exact
#print axioms compressed_cached_exact
#print axioms representative_poly
#print axioms binding_table_poly
#print axioms canonical_poly
#print axioms compressed_cached_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

