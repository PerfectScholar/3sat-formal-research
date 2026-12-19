import ResidualNAEQuadraticSignedBalanceClosure
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev F := encPair Ls Ls
private abbrev X := encPair Bs Ls

theorem erase_poly {α : Type} [BEq α] [LawfulBEq α] (E : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α×α=>p.1.erase p.2) (encPair (encList E) E) (encList E) := by
  let R := encList E
  let I := encPair R E
  let J := encPair E encUnary
  let env := fst I J
  let loc := snd I J
  have indices := (zipIdx E).comp (fst R E)
  have found := findWithInput (test:=fun (p : List α×α) q=>q.1==p.2)
    indices (beq loc.fst' env.snd')
  have rest := listAppend' (listTakeWithInput env.fst' loc.snd')
    (listDropWithInput env.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body:=fun p q=>p.1.take q.2++p.1.drop (q.2+1))
    found (fst R E) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q=>q.1==p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]; rfl

theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem push_poly : ComputableInPolyTime (fun p : Vertices×Vertex=>push p.1 p.2) (encPair Ls L) Ls := by
  let ls := fst Ls L
  let l := snd Ls L
  let other := opposite_poly.comp l
  exact (contains ls other).ite ((erase_poly L).comp (ls.prod other)) (cons' l ls)

theorem cancel_poly : ComputableInPolyTime cancel Ls Ls := by
  let scan := id' (encIn:=Ls)
  have step := push_poly.comp ((fst (encPair Ls Ls) L).snd'.prod (snd (encPair Ls Ls) L))
  refine foldlWith_of_bounded_growth (step:=fun (_ : Vertices) ls l=>push ls l)
    scan scan (const []) step scan.polyBounded_length ?_
  intro input ls l used
  have single := list_encoding_le L (List.singleton_sublist.mpr used)
  simp only [encList_cons,encList_nil,List.length_append,List.length_nil,Nat.add_zero] at single
  change (encList L (push ls l)).length≤(encList L ls).length+(encList L input).length
  unfold push
  split
  · exact (list_encoding_le L List.erase_sublist).trans (Nat.le_add_right ..)
  · simp only [encList_cons,List.length_append]
    omega

theorem flip_poly : ComputableInPolyTime flip Ls Ls := map opposite_poly

theorem minus_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>minus p.1 p.2) F Ls :=
  cancel_poly.comp (listAppend' (snd Ls Ls) (flip_poly.comp (fst Ls Ls)))

theorem plus_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>plus p.1 p.2) F Ls :=
  cancel_poly.comp (listAppend' (snd Ls Ls) (fst Ls Ls))

theorem exchange_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>exchange p.1 p.2) F Ls := by
  let r := fst Ls Ls
  let s := snd Ls Ls
  let size := length_list_binary L
  let left := size.comp minus_poly
  let right := size.comp plus_poly
  let even := beq (binary_mod' (size.comp r) (const 2)) (const 0)
  let shorter := bool_and' (binary_lt' left (size.comp s)) (binary_le' left right)
  let other := binary_lt' right (size.comp s)
  exact (even.ite (shorter.ite minus_poly (other.ite plus_poly s)) s).of_enc_eq (fun p=>by simp [exchange,Function.comp_apply])

theorem pick_for_poly : ComputableInPolyTime (fun p : Balances×Vertices=>pickFor p.1 p.2) X (encOption F) := by
  let arg := fst X Ls
  let pivot := snd X Ls
  let target := arg.snd'
  let changed := exchange_poly.comp (pivot.prod target)
  let test := binary_lt' ((length_list_binary L).comp changed) ((length_list_binary L).comp target)
  have found := findWithInput (test:=fun (p : Balances×Vertices) r=>decide ((exchange r p.2).length<p.2.length))
    (erase_poly Ls) test
  exact optionMapWithInput (f:=fun (p : Balances×Vertices) r=>(p.2,r)) found (target.prod pivot)

theorem pick_poly : ComputableInPolyTime pick Bs (encOption F) :=
  findSome_poly id' pick_for_poly

theorem step_poly : ComputableInPolyTime step Bs Bs := by
  let rs := fst Bs F
  let pair := snd Bs F
  let out := exchange_poly.comp (pair.snd'.prod pair.fst')
  let rest := (erase_poly Ls).comp (rs.prod pair.fst')
  have result := optionElimWithInput (body:=fun (rs : Balances) (q : Vertices×Vertices)=>
    exchange q.2 q.1::rs.erase q.1) pick_poly id' (cons' out rest)
  exact result.of_enc_eq (fun rs=>by cases h : pick rs <;> simp [step,h])

theorem positions_poly : ComputableInPolyTime positions Bs encUnary :=
  ((length_list L).comp (ComputableInPolyTime.flatten L)).of_enc_eq (fun rs=>by simp [positions,List.length_flatten])

theorem positions_size (rs : Balances) : positions rs≤(Bs rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have row : r.length≤(Ls r).length := length_le_length_encList L r
    rw [encList_cons,List.length_append,length_frame]
    change r.length+positions rs≤2*(Ls r).length+1+(Bs rs).length
    omega

theorem name_width (rs : Balances) {v : Nat} (h : v∈names rs) :
    (N v).length≤(Bs rs).length := by
  obtain ⟨r,rm,fits⟩ := List.mem_flatMap.mp h
  obtain ⟨l,lm,rfl⟩ := List.mem_map.mp fits
  exact ((length_le_encPair_left N B l).trans (length_le_encList_of_mem L lm)).trans
    (length_le_encList_of_mem Ls rm)

theorem row_size (rs : Balances) (row : Vertices) (sub : row.map Prod.fst⊆names rs) :
    (Ls row).length≤row.length*(4*(Bs rs).length+5) := by
  induction row with
  | nil => simp [Ls,Constraint.encVertices,encList_nil]
  | cons l rest ih =>
    have bits := name_width rs (v:=l.1) (sub (List.mem_map_of_mem List.mem_cons_self))
    have head : (L l).length≤2*(Bs rs).length+2 := by
      rw [length_encPair]
      have bit : (B l.2).length=1 := by cases l.2 <;> rfl
      omega
    have tail := ih (fun x hx=>sub (show x∈(l::rest).map Prod.fst from List.mem_cons_of_mem _ hx))
    rw [encList_cons,List.length_append,length_frame]
    change 2*(L l).length+1+(Ls rest).length≤(rest.length+1)*(4*(Bs rs).length+5)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem system_size (original out : Balances) (sub : names out⊆names original) :
    (Bs out).length≤2*positions out*(4*(Bs original).length+5)+out.length := by
  induction out with
  | nil => simp [Bs,Constraint.encBalances,encList_nil,positions]
  | cons r rest ih =>
    have head := row_size original r (fun x hx=>sub (List.mem_flatMap.mpr ⟨r,List.mem_cons_self,hx⟩))
    have tail := ih (fun x hx=>sub (show x∈names (r::rest) from List.mem_append_right _ hx))
    rw [encList_cons,List.length_append,length_frame]
    change 2*(Ls r).length+1+(Bs rest).length≤
      2*(r.length+positions rest)*(4*(Bs original).length+5)+(rest.length+1)
    have eq : 2*(r.length+positions rest)*(4*(Bs original).length+5)=
        2*r.length*(4*(Bs original).length+5)+2*positions rest*(4*(Bs original).length+5) := by ring
    rw [eq]
    have doubled := Nat.mul_le_mul_left 2 head
    rw [←Nat.mul_assoc] at doubled
    omega

def storage (n : Nat) : Nat := 2*n*(4*n+5)+n

theorem storage_poly : PolyBounded (fun rs : Balances=>(Bs rs).length)
    (fun rs=>storage (Bs rs).length) := by
  have size : PolyBounded (fun rs : Balances=>(Bs rs).length) (fun rs=>(Bs rs).length) := .self
  exact (((PolyBounded.const 2).mul size).mul (((PolyBounded.const 4).mul size).add (.const 5))).add size

theorem storage_reachable (rs : Balances) (i : Nat) :
    (Bs (step^[i] rs)).length ≤ storage (Bs rs).length := by
  obtain ⟨positions_le,rows,names_le⟩ := iterate_invariants rs i
  have size := system_size rs (step^[i] rs) names_le
  have p := positions_le.trans (positions_size rs)
  have r : rs.length≤(Bs rs).length := length_le_length_encList Ls rs
  have upper := Nat.mul_le_mul_right (4*(Bs rs).length+5) (Nat.mul_le_mul_left 2 p)
  unfold storage
  rw [rows] at size
  exact size.trans (Nat.add_le_add upper r)

theorem close_poly : ComputableInPolyTime close Bs Bs :=
  ComputableInPolyTime.iterate (count:=positions) (init:=id) (step:=step)
    positions_poly id' step_poly storage_poly (fun rs i _=>storage_reachable rs i)

theorem reduce_poly : ComputableInPolyTime reduce Bs Bs :=
  (filter (binary_lt' (const 1) (length_list_binary L))).comp (close_poly.comp (map cancel_poly))

#print axioms cancel_poly
#print axioms exchange_poly
#print axioms storage_reachable
#print axioms close_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange



