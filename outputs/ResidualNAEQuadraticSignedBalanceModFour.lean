import ModFourDenseNative
import ResidualNAEQuadraticSignedBalanceAffineFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices encBalances)
open Feedback (State Models scopeNames)
open ModFourDense (E)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def bit (b : Bool) : E := if b then 1 else 0

def positive (r : Vertices) (v : Nat) : Nat := r.countP (fun l=>l==(v,true))
def negative (r : Vertices) (v : Nat) : Nat := r.countP (fun l=>l==(v,false))

def coefficient (r : Vertices) (v : Nat) : E :=
  (positive r v : E)-(negative r v : E)

def signedCoefficient (l : Vertex) (v : Nat) : E :=
  if l.1=v then (if l.2 then 1 else -1) else 0

def rhs (r : Vertices) : E := (r.length/2 : Nat)-(r.countP (fun l=> !l.2) : Nat)

def read (a : Nat→Bool) (l : Vertex) : E :=
  if l.2 then bit (a l.1) else -bit (a l.1)

theorem coefficient_cons (l : Vertex) (r : Vertices) (v : Nat) :
    coefficient (l::r) v=signedCoefficient l v+coefficient r v := by
  rcases l with ⟨x,b⟩
  by_cases h : x=v <;> cases b <;>
    simp [coefficient,positive,negative,signedCoefficient,h] <;> ring

theorem literal_read (a : Nat→Bool) (l : Vertex) :
    bit (l.eval a)=read a l+bit (!l.2) := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [bit,read,Literal.eval,h]

theorem count_decomposition (a : Nat→Bool) (r : Vertices) :
    (r.countP (Literal.eval a):E)=(r.map (read a)).sum+(r.countP (fun l=> !l.2):E) := by
  have count_as_bit {α : Type} (xs : List α) (f : α→Bool) :
      (xs.countP f : E)=(xs.map (bit ∘ f)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons,List.map_cons,List.sum_cons,Function.comp_apply]
      cases h : f x <;> simp [ih,bit,Nat.cast_add,add_comm]
  rw [count_as_bit r (Literal.eval a),count_as_bit r (fun l=> !l.2)]
  simp only [Function.comp_def,literal_read,List.sum_map_add]

theorem single_column (a : Nat→Bool) (l : Vertex) (ns : List Nat) (nd : ns.Nodup) (inNames : l.1∈ns) :
    (ns.map (fun v=>signedCoefficient l v*bit (a v))).sum=read a l := by
  have outside (xs : List Nat) (no : l.1∉xs) :
      (xs.map (fun v=>signedCoefficient l v*bit (a v))).sum=0 := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      have hd : l.1≠v := fun eq=>no (by simp [eq])
      have tail : l.1∉vs := fun h=>no (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.sum_cons,ih tail]
      simp [signedCoefficient,hd]
  induction ns with
  | nil => contradiction
  | cons v vs ih =>
    have ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inNames with h | tail
    · have no : l.1∉vs := by rwa [h]
      rw [List.map_cons,List.sum_cons,outside vs no,add_zero,←h]
      simp [signedCoefficient,read]
    · have hd : l.1≠v := fun eq=>fresh (eq ▸ tail)
      rw [List.map_cons,List.sum_cons,ih nd' tail]
      simp [signedCoefficient,hd]
      
theorem coefficient_sum (a : Nat→Bool) (r : Vertices) (ns : List Nat) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) :
    (ns.map (fun v=>coefficient r v*bit (a v))).sum=(r.map (read a)).sum := by
  induction r with
  | nil => simp [coefficient,positive,negative]
  | cons l r ih =>
    have head : l.1∈ns := cover (List.mem_map_of_mem List.mem_cons_self)
    have tail : r.map Prod.fst⊆ns := fun _ h=>cover (List.mem_cons_of_mem _ h)
    simp only [coefficient_cons,add_mul,List.sum_map_add,List.map_cons,List.sum_cons]
    rw [single_column a l ns nd head,ih tail]

theorem dot_columns (a : Nat→Bool) (r : Vertices) (ns : List Nat) :
    ModFourDense.dot (ns.map (coefficient r)) (ns.map (bit ∘ a))=
      (ns.map (fun v=>coefficient r v*bit (a v))).sum := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.map_cons,ModFourDense.dot,List.map_cons,List.sum_cons,ih]
    rfl

def columns (s : State) : List Nat := (scopeNames s).dedup

def pinRow (p : Pin) : Vertices := [(p.1.1,true),(p.1.2,p.2)]

def rows (s : State) : Balances :=
  s.1.map pinRow++s.2.filter (fun r=>decide (r.length%2=0))

def encodeRow (ns : List Nat) (r : Vertices) : ModFourDense.Row :=
  ⟨ns.map (coefficient r),[],rhs r⟩

def compile (s : State) : ModFourDense.Input :=
  let ns := columns s
  ⟨ns.length,(rows s).map (encodeRow ns)⟩

theorem pin_balanced (a : Nat→Bool) (p : Pin) (fit : edgeBit a p.1=p.2) :
    |tally a (pinRow p)|≤1 := by
  rcases p with ⟨⟨v,w⟩,b⟩
  cases b <;> cases hv : a v <;> cases hw : a w <;>
    simp [pinRow,tally,Literal.eval,edgeBit,hv,hw] at fit ⊢

theorem rows_even (s : State) (r : Vertices) (used : r∈rows s) : r.length%2=0 := by
  rcases List.mem_append.mp used with pins | even
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp pins
    simp [pinRow]
  · exact of_decide_eq_true (List.mem_filter.mp even).2

theorem rows_cover (s : State) (r : Vertices) (used : r∈rows s) : r.map Prod.fst⊆columns s := by
  intro x hx
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp used with pins | bal
  · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp pins
    have pscope := Feedback.base_scope s pm
    obtain ⟨first,second⟩ := (Feedback.pool_mem _ _).mp pscope
    simp [pinRow] at hx
    rcases hx with rfl | rfl
    · exact first
    · exact second
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp bal).1,hx⟩)

theorem rows_sound (s : State) (a : Nat→Bool) (fit : Models s a) (r : Vertices) (used : r∈rows s) :
    |tally a r|≤1 := by
  rcases List.mem_append.mp used with pins | bal
  · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp pins
    exact pin_balanced a p ((pins_hold _ _).mp fit.1 p pm)
  · exact fit.2 r (List.mem_filter.mp bal).1

theorem row_sound (a : Nat→Bool) (r : Vertices) (ns : List Nat) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) (even : r.length%2=0) (fit : |tally a r|≤1) :
    ModFourDense.value (encodeRow ns r) (ns.map (bit ∘ a)) []=(encodeRow ns r).rhs := by
  have zero := even_zero a r even fit
  have half : r.countP (Literal.eval a)=r.length/2 := by unfold tally at zero; omega
  have decomp := count_decomposition a r
  rw [half] at decomp
  change ModFourDense.dot (ns.map (coefficient r)) (ns.map (bit ∘ a))+
    ModFourDense.dot [] []=rhs r
  rw [dot_columns,coefficient_sum a r ns nd cover]
  simp only [ModFourDense.dot,add_zero,rhs]
  rw [decomp]
  ring

theorem compile_width (s : State) : ModFourDense.Width (compile s).width (ModFourDense.start (compile s)) := by
  intro r used
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp used
  simp [compile,ModFourDense.start,encodeRow]

theorem compile_sound (s : State) (a : Nat→Bool) (fit : Models s a) :
    ModFourDense.Feasible (compile s).width (ModFourDense.start (compile s)) := by
  refine ⟨(columns s).map (bit ∘ a),[],by simp [compile],rfl,?_⟩
  intro r used
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp used
  exact row_sound a q (columns s) (List.nodup_dedup _) (rows_cover s q qm)
    (rows_even s q qm) (rows_sound s a fit q qm)

def consistent (s : State) : Bool := ModFourDense.decide (compile s)

theorem consistent_of_model (s : State) (a : Nat→Bool) (fit : Models s a) : consistent s=true :=
  (ModFourDense.decide_exact _ (compile_width s)).mpr (compile_sound s a fit)

theorem rejects (s : State) (h : consistent s=false) : ¬∃ a,Models s a := by
  rintro ⟨a,fit⟩
  have yes := consistent_of_model s a fit
  rw [h] at yes
  contradiction

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev L := encPair N B
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev S := Feedback.encState
private abbrev X := ModFourDense.encElem
private abbrev Xs := ModFourDense.encWord
private abbrev R := ModFourDense.encRow
private abbrev Rs := ModFourDense.encSystem

theorem nat_cast_poly : ComputableInPolyTime (fun n : Nat=>(n:E)) N X := by
  let rem := binary_mod' id' (const 4)
  let out := (beq rem (const 0)).ite (const (encOut:=X) 0)
    ((beq rem (const 1)).ite (const 1) ((beq rem (const 2)).ite (const 2) (const 3)))
  refine out.of_enc_eq ?_
  intro n
  have less := Nat.mod_lt n (by decide : 0<4)
  rw [←ZMod.natCast_mod n 4]
  have opt : n%4=0∨n%4=1∨n%4=2∨n%4=3 := by omega
  rcases opt with h|h|h|h <;> simp [h]

theorem sub_poly : ComputableInPolyTime (fun p : E×E=>p.1-p.2) (encPair X X) X :=
  ComputableInPolyTime.of_finite _

theorem coefficient_poly : ComputableInPolyTime (fun p : Vertices×Nat=>coefficient p.1 p.2)
    (encPair Ls N) X := by
  let J := encPair Ls N
  let l := snd J L
  let v := (fst J L).snd'
  let positive := filterWithInput (test:=fun (p : Vertices×Nat) l=>l==(p.2,true))
    (fst Ls N) (beq l (v.prod (const (encOut:=B) true)))
  let negative := filterWithInput (test:=fun (p : Vertices×Nat) l=>l==(p.2,false))
    (fst Ls N) (beq l (v.prod (const (encOut:=B) false)))
  let pos := nat_cast_poly.comp ((length_list_binary L).comp positive)
  let neg := nat_cast_poly.comp ((length_list_binary L).comp negative)
  refine (sub_poly.comp (pos.prod neg)).of_enc_eq ?_
  intro p
  simp only [coefficient,ModFour.positive,ModFour.negative,List.countP_eq_length_filter,Function.comp_apply]

theorem rhs_poly : ComputableInPolyTime rhs Ls X := by
  let half := nat_cast_poly.comp (binary_div' (length_list_binary L) (const 2))
  let neg := nat_cast_poly.comp ((length_list_binary L).comp (filter (bool_not.comp (snd N B))))
  refine (sub_poly.comp (half.prod neg)).of_enc_eq ?_
  intro p
  simp only [rhs,List.countP_eq_length_filter,Function.comp_apply]
  rfl

theorem pin_row_poly : ComputableInPolyTime pinRow P Ls := by
  let key := fst encKey B
  exact cons' (key.fst'.prod (const true)) (cons' (key.snd'.prod (snd encKey B)) (const []))

theorem columns_poly : ComputableInPolyTime columns S Ns :=
  (AutarkyProfile.dedup_poly N).comp Feedback.scope_poly

theorem rows_poly : ComputableInPolyTime rows S Bs := by
  let pins := (map pin_row_poly).comp (fst Ps Bs)
  let even := (filter (beq (binary_mod' (length_list_binary L) (const 2)) (const 0))).comp (snd Ps Bs)
  exact listAppend' pins even

theorem encode_row_poly : ComputableInPolyTime (fun p : List Nat×Vertices=>encodeRow p.1 p.2) (encPair Ns Ls) R := by
  let J := encPair Ns Ls
  let r := (fst J N).snd'
  let v := snd J N
  let coeffs := mapWithInput (f:=fun (p : List Nat×Vertices) v=>coefficient p.2 v)
    (fst Ns Ls) (coefficient_poly.comp (r.prod v))
  exact ModFourDense.rowMk_poly.comp (coeffs.prod ((const (encOut:=Xs) []).prod (rhs_poly.comp (snd Ns Ls))))

theorem compile_poly : ComputableInPolyTime compile S ModFourDense.encInput := by
  let J := encPair Ns Bs
  let ns := (fst J Ls).fst'
  let r := snd J Ls
  let encoded := mapWithInput (f:=fun (p : List Nat×Balances) r=>encodeRow p.1 r)
    (snd Ns Bs) (encode_row_poly.comp (ns.prod r))
  exact ModFourDense.inputMk_poly.comp (((length_list N).comp columns_poly).prod
    (encoded.comp (columns_poly.prod rows_poly)))

theorem consistent_poly : ComputableInPolyTime consistent S B :=
  ModFourDense.decide_poly.comp compile_poly

#print axioms row_sound
#print axioms compile_sound
#print axioms consistent_of_model
#print axioms rejects
#print axioms consistent_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFour



