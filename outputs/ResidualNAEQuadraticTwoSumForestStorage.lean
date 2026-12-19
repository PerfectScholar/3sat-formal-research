import ResidualNAEQuadraticTwoSumForestEntry
import ResidualNAEQuadraticTwoSumForestMenusNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM
open TernaryProfile (Spin)

set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

abbrev configCode := encPair (encPair Match.rowsCode Match.layoutCode) encCoords
abbrev commandCode := encOption Match.keyCode
abbrev programCode := encList commandCode
abbrev frameCode := encPair (encPair Match.keyCode Match.rosterCode) rootCode
abbrev stackCode := encOption (encList frameCode)
abbrev sourceCode := encPair (encPair Match.rowsCode Match.layoutCode) programCode

private def names (st : List Frame) : List Key := st.flatMap fun c => c.1.2

private theorem advance_names {cfg : Config} {cmd : Option Key} {old new : List Frame}
    (h : advance cfg (some old) cmd = some new) {p : Key} (hp : p ∈ names new) :
    some p = cmd ∨ p ∈ names old := by
  cases cmd with
  | some q =>
    obtain rfl : atom cfg q::old = new := Option.some.inj h
    simpa [names,atom] using hp
  | none =>
    cases old with
    | nil => cases h
    | cons b old =>
      cases old with
      | nil => cases h
      | cons a old =>
        change (if apart cfg.1.1 cfg.1.2 a.1 b.1 then some (weld cfg a b::old) else none) = some new at h
        split at h
        next =>
          obtain rfl : weld cfg a b::old = new := Option.some.inj h
          simp only [names,List.flatMap_cons,weld,List.mem_append] at hp ⊢
          tauto
        next => cases h

private theorem run_names {cfg : Config} {code : Program} {st : List Frame} (h : run cfg code = some st)
    {p : Key} (hp : p ∈ names st) : some p ∈ code := by
  have pass (code : Program) (old : Stack) {st : List Frame} (hit : code.foldl (advance cfg) old = some st)
      (hp : p ∈ names st) : some p ∈ code ∨ ∃ cs, old = some cs ∧ p ∈ names cs := by
    induction code generalizing old with
    | nil => exact .inr ⟨st,hit,hp⟩
    | cons cmd rest ih =>
      rcases ih (advance cfg old cmd) hit with yes | ⟨mid,hs,hm⟩
      · exact .inl (List.mem_cons_of_mem _ yes)
      · cases old with
        | none => cases hs
        | some prev =>
          exact (advance_names hs hm).elim (fun same => .inl (List.mem_cons.mpr (.inl same)))
            (fun h => .inr ⟨prev,rfl,h⟩)
  rcases pass code (some []) h hp with yes | ⟨cs,eq,hc⟩
  · exact yes
  · obtain rfl : [] = cs := Option.some.inj eq
    cases hc

private theorem abs_from_width {w : Int} {n : Nat} (cap : (encIntBin w).length ≤ n) : w.natAbs ≤ 2^n := by
  rw [length_encIntBin] at cap
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem width_from_abs {w : Int} {n : Nat} (cap : w.natAbs ≤ 2^n) : (encIntBin w).length ≤ n+2 := by
  rw [length_encIntBin]
  have size := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self n)))
  omega

private theorem weight_bound {es : List Coupling} {n : Nat} (cap : (Match.rowsCode es).length ≤ n) (p q : Nat) :
    (TwoClasses.lookupWeight es p q).natAbs ≤ 2^n := by
  unfold TwoClasses.lookupWeight
  cases h : es.find? (fun r => r.1 == edge p q) with
  | none => simp
  | some r =>
    have inRows := List.mem_of_find?_eq_some h
    exact abs_from_width ((length_le_encPair_right encKey encIntBin r).trans
      ((length_le_encList_of_mem encCoupling inRows).trans cap))

private theorem rate_bound {l : Layout} {n : Nat} (cap : (Match.layoutCode l).length ≤ n) (p q : Key) :
    (rate l p q).natAbs ≤ 2^n := by
  have inner := (length_le_encPair_right Match.rosterCode Match.rateCode l).trans cap
  have rest := (length_le_encPair_right encIntBin (encPair encIntBin encIntBin) l.2).trans inner
  have a := abs_from_width ((length_le_encPair_left encIntBin (encPair encIntBin encIntBin) l.2).trans inner)
  have b := abs_from_width ((length_le_encPair_left encIntBin encIntBin l.2.2).trans rest)
  have c := abs_from_width ((length_le_encPair_right encIntBin encIntBin l.2.2).trans rest)
  unfold rate
  split <;> split <;> assumption

private theorem coefficients {es : List Coupling} {l : Layout} {n : Nat}
    (e : (Match.rowsCode es).length ≤ n) (g : (Match.layoutCode l).length ≤ n) (p q : Key) :
    (price es l p).natAbs ≤ 2^(n+3) ∧ (Chain.edgeCorrection es l p q).natAbs ≤ 2^(n+3) := by
  have prior := rate_bound g p p
  have base := rate_bound g p q
  have one := weight_bound e p.1 p.2
  have left := weight_bound e p.1 q.1
  have right := weight_bound e p.1 q.2
  have power : 2^(n+3) = 8*2^n := by rw [pow_add]; ring
  rw [power]
  constructor
  · have h := Int.natAbs_add_le (-2*lock es p) (-(rate l p p))
    change (-2*TwoClasses.lookupWeight es p.1 p.2+ -(rate l p p)).natAbs ≤ _
    simp only [lock,Int.natAbs_mul,Int.natAbs_neg] at h
    omega
  · have ab := Int.natAbs_add_le (parallel es p q) (-(crossed es p q))
    have gap := Int.natAbs_add_le (bias es p q) (-(rate l p q))
    simp only [bias,sub_eq_add_neg,parallel,crossed,Int.natAbs_neg] at ab gap
    simp only [Chain.edgeCorrection,bias,sub_eq_add_neg,parallel,crossed,Int.natAbs_mul,
      show (2 : Int).natAbs = 2 from rfl]
    omega

private theorem offer_bound {es : List Coupling} {l : Layout} {ks : List Coord} {a : Plan} (B : Nat)
    (unary : ∀ p, (price es l p).natAbs ≤ B)
    (bond : ∀ p q, (Chain.edgeCorrection es l p q).natAbs ≤ B) {s : Spin} {o : Offer}
    (seen : o ∈ read (compile es l ks a) s) : o.2.natAbs+B ≤ 2*a.keys.length*B := by
  induction a generalizing s o with
  | atom p =>
    rw [compile,initial,read_pack,List.mem_singleton] at seen
    subst o
    have spin : (TernaryProfile.signed s).natAbs ≤ 1 := by fin_cases s <;> decide
    have cap : (price es l p*(TernaryProfile.signed s)^2).natAbs ≤ B := by
      rw [Int.natAbs_mul,Int.natAbs_pow]
      exact (Nat.mul_le_mul (unary p) (Nat.pow_le_pow_left spin 2)).trans (by simp)
    change _ + B ≤ 2*1*B
    simp only [two_mul]
    omega
  | attach a b ha hb =>
    obtain ⟨t,x,y,hx,hy,rfl⟩ := fuse_attained seen
    have pa := ha hx
    have pb := hb hy
    have w := (abs_link_le (Chain.edgeCorrection es l a.root b.root) s t).trans (bond a.root b.root)
    have h := Int.natAbs_add_le x.2 y.2
    have k := Int.natAbs_add_le (x.2+y.2) (link (Chain.edgeCorrection es l a.root b.root) s t)
    simp only [Plan.keys,List.length_append,Nat.mul_add,Nat.add_mul]
    omega

private theorem frame_count {cfg : Config} {code : Program} {st : List Frame} (h : run cfg code = some st) :
    st.length ≤ (names st).length := by
  have live (c : Frame) (hc : c ∈ st) : 1 ≤ c.1.2.length := by
    obtain ⟨a,rfl,_⟩ := run_realized h c hc
    obtain ⟨xs,eq⟩ := a.first
    change 1 ≤ a.keys.length
    simp [eq]
  clear h
  induction st with
  | nil => simp [names]
  | cons c cs ih =>
    have b := ih (fun c hc => live c (List.mem_cons_of_mem _ hc))
    have a := live c List.mem_cons_self
    simp only [names,List.length_cons,List.flatMap_cons,List.length_append] at *
    omega

def coordWidth (n : Nat) : Nat := 3*n+7
def offerWidth (n : Nat) : Nat := 2*coordWidth n+1+(2*n+6)
def menuWidth (n : Nat) : Nat := (2*n+1)^2*(2*offerWidth n+1)
def frameWidth (n : Nat) : Nat := 2*(2*n+1+n*(2*n+1))+1+(5*menuWidth n+2)
def storageCap (n : Nat) : Nat := 1+n*(2*frameWidth n+1)

theorem run_storage (es : List Coupling) (l : Layout) (code scanned : Program) (subcode : scanned ⊆ code)
    (count : scanned.length ≤ code.length) :
    (stackCode (run ((es,l),grid code.length) scanned)).length ≤ storageCap (sourceCode ((es,l),code)).length := by
  let n := (sourceCode ((es,l),code)).length
  have weights := length_le_encPair_left (encPair Match.rowsCode Match.layoutCode) programCode ((es,l),code)
  have esSize := (length_le_encPair_left Match.rowsCode Match.layoutCode (es,l)).trans weights
  have layoutSize := (length_le_encPair_right Match.rowsCode Match.layoutCode (es,l)).trans weights
  have csSize := length_le_encPair_right (encPair Match.rowsCode Match.layoutCode) programCode ((es,l),code)
  have codes : code.length ≤ n := (SizedListEncoding.length_le (encA := commandCode) code).trans csSize
  let cfg : Config := ((es,l),grid code.length)
  change (stackCode (run cfg scanned)).length ≤ storageCap n
  cases res : run cfg scanned with
  | none => simp [stackCode,encOption_none]
  | some st =>
    have vertices : (names st).length ≤ n := (run_vertices res).trans (count.trans codes)
    have frameCount : st.length ≤ n := (frame_count res).trans vertices
    have piece (c : Frame) (hc : c ∈ st) : (frameCode c).length ≤ frameWidth n := by
      have sub : c.1.2.Sublist (names st) := by
        change c.1.2.Sublist (st.map (fun c => c.1.2)).flatten
        exact List.sublist_flatten_of_mem (List.mem_map_of_mem hc)
      have kcount := sub.length_le.trans vertices
      have key (p : Key) (hp : p ∈ c.1.2) : (Match.keyCode p).length ≤ n := by
        have used := subcode (run_names res (sub.subset hp))
        have b := (length_le_encList_of_mem commandCode used).trans csSize
        rw [commandCode,encOption_some,List.length_cons] at b
        exact (Nat.le_succ _).trans b
      obtain ⟨a,rfl,_⟩ := run_realized res c hc
      have rosterBits : (Match.rosterCode a.keys).length ≤ n*(2*n+1) :=
        (length_encList_le Match.keyCode a.keys (fun p hp => key p hp)).trans (Nat.mul_le_mul_right _ kcount)
      have rootBits := key a.root a.root_mem
      have each (s : Spin) : (encMenu (read (a.frame cfg).2 s)).length ≤ menuWidth n := by
        have rowCount : (read (a.frame cfg).2 s).length ≤ (2*n+1)^2 := by
          cases a with
          | atom p =>
            rw [Plan.frame,compile,initial,read_pack,List.length_singleton]
            exact Nat.succ_le_of_lt (by positivity)
          | attach a b =>
            exact (fuse_rows ..).trans (by rw [grid_size]; gcongr)
        have row (o : Offer) (seen : o ∈ read (a.frame cfg).2 s) : (encOffer o).length ≤ offerWidth n := by
          have mag {i : Int} (lo : -(n : Int) ≤ i) (hi : i ≤ n) : (encIntBin i).length ≤ n+2 := by
            have b : i.natAbs ≤ n := by omega
            exact width_from_abs (b.trans (Nat.lt_two_pow_self.le))
          have coord : (encCoord o.1).length ≤ coordWidth n := by
            have h : InBox n o.1 := by
              change o ∈ read (compile es l (grid code.length) a) s at seen
              cases a with
              | atom p =>
                rw [compile,initial,read_pack,List.mem_singleton] at seen
                rw [seen]
                have b := initial_box l p s
                have one : 1 ≤ n := by simpa [Plan.frame,Plan.keys] using kcount
                unfold InBox at b ⊢
                dsimp only
                omega
              | attach a b =>
                rw [compile,fuse,read_pack] at seen
                have yes := present_iff.mp seen
                rw [table_cons,step] at yes
                obtain ⟨u,hu,eq⟩ := List.mem_map.mp yes
                have fixed : u = o.1 := congrArg Prod.fst eq
                rw [← fixed]
                have b := mem_grid.mp hu
                unfold InBox at b ⊢
                omega
            rw [encCoord,length_encPair,coordWidth]
            have ha := mag h.1 h.2.1
            have hb := mag h.2.2.1 h.2.2.2
            omega
          have paid : (encIntBin o.2).length ≤ 2*n+6 := by
            have bounded {v : Int} (eq : v.natAbs ≤ 2*a.keys.length*2^(n+3)) : (encIntBin v).length ≤ 2*n+6 := by
              have hi : 2*a.keys.length ≤ 2^(n+1) := by
                rw [pow_succ]
                exact (Nat.mul_le_mul_left _ (kcount.trans (Nat.lt_two_pow_self.le))).trans_eq (Nat.mul_comm ..)
              have cap : v.natAbs ≤ 2^(2*n+4) := by
                calc
                  _ ≤ 2*a.keys.length*2^(n+3) := eq
                  _ ≤ 2^(n+1)*2^(n+3) := Nat.mul_le_mul_right _ hi
                  _ = _ := by rw [← pow_add]; congr 1; omega
              exact width_from_abs cap
            have abs := offer_bound (es := es) (l := l) (a := a) (2^(n+3))
              (fun p => (coefficients esSize layoutSize p p).1) (fun p q => (coefficients esSize layoutSize p q).2) seen
            exact bounded ((Nat.le_add_right ..).trans abs)
          rw [encOffer,length_encPair,offerWidth]
          omega
        exact (length_encList_le encOffer _ (fun _ h => row _ h)).trans (Nat.mul_le_mul_right _ rowCount)
      have a0 : (encMenu (a.frame cfg).2.1).length ≤ menuWidth n := each 0
      have a1 : (encMenu (a.frame cfg).2.2.1).length ≤ menuWidth n := each 1
      have a2 : (encMenu (a.frame cfg).2.2.2).length ≤ menuWidth n := each 2
      have leftBits : ((encPair Match.keyCode Match.rosterCode) (a.frame cfg).1).length ≤ 2*n+1+n*(2*n+1) := by
        rw [length_encPair]
        change 2*(Match.keyCode a.root).length+1+(Match.rosterCode a.keys).length ≤ _
        omega
      have rightBits : (rootCode (a.frame cfg).2).length ≤ 5*menuWidth n+2 := by
        rw [rootCode,length_encPair,length_encPair]
        omega
      rw [frameCode,length_encPair,frameWidth]
      omega
    rw [stackCode,encOption_some,List.length_cons,storageCap]
    simpa [Nat.add_comm 1] using Nat.add_le_add_right
      ((length_encList_le frameCode st (fun c h => piece c h)).trans (Nat.mul_le_mul_right _ frameCount)) 1

#print axioms run_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
