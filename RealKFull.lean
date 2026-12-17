import RealKFull.Obstruction
import RealKFull.Principal
import RealKFull.Pivot
import RealKFull.Units
import RealKFull.Ring
import RealKFull.Endpoints

namespace RealKFull
abbrev Triple := Z × Z × Z

def catalog (D : Nat) : List (Triple × List Nat) :=
  match D with
  | 56 => [(((-15,4),(-1,0),(16,-4)),[5])]
  | 69 => [(((-23,14),(-9,-14),(32,0)),[5,5,5])]
  | _ => []

def full (k : Nat) (orders : List Nat) : Prop := ∀ n ∈ orders, k ≤ n

theorem lowerOrder {k j : Nat} {orders : List Nat} (hle : j ≤ k)
    (h : full k orders) : full j orders := fun n hn => Nat.le_trans hle (h n hn)

def filtered (D k : Nat) := (catalog D).filter (fun a => a.2.all (fun n => decide (k ≤ n)))

theorem finiteCounts :
    entries.map (fun x => [5,6,7,8,9].map fun k => (filtered x.D k).length) =
    [[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0]] := by decide +kernel

theorem terminal {k : Nat} (hk : 6 ≤ k) (x : Entry) (hx : x ∈ entries) :
    filtered x.D k = [] := by
  simp [entries] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp [filtered,catalog,show ¬k ≤ 5 by omega]

def heightSquared (d : Nat) (t : Triple) : Z :=
  let (x,y,z) := t
  let m := fun (a b c : Z) => larger d (ab d a) (larger d (ab d b) (ab d c))
  mul d (m x y z) (m (conj d x) (conj d y) (conj d z))

def inside (d : Nat) (t : Triple) : Prop :=
  pos d (add (heightSquared d t) (-(2^(2*bits)),0)) = false

theorem catalogHeights : entries.all (fun x => (catalog x.D).all (fun r =>
    !pos x.D (add (heightSquared x.D r.1) (-(2^(2*bits)),0)))) = true :=
  by decide +kernel

/-- The two supplied implications are respectively the comparison in the paper
and the order-five enumeration. The search returns the list of positive orders. -/
theorem classified (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (orders : List Nat) (h : full k orders)
    (spectral : 1000*num x k < bits*ltwo*den k → inside x.D t)
    (search : inside x.D t → full 5 orders → (t,orders) ∈ catalog x.D) :
    (t,orders) ∈ filtered x.D k := by
  apply List.mem_filter.mpr
  exact ⟨search (spectral (coverage x hx k hk)) (lowerOrder (by omega) h),
    List.all_eq_true.mpr (fun n hn => decide_eq_true (h n hn))⟩

theorem classifiedRange (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (orders : List Nat) (h : full k orders)
    (spectral : 1000*num x k < bits*ltwo*den k → inside x.D t)
    (search : inside x.D t → full 5 orders → (t,orders) ∈ catalog x.D) :
    False := by
  have hc := classified x hx k hk t orders h spectral search
  rw [terminal hk x hx] at hc
  contradiction

def primeBases : Nat → List Z
  | 56 => [(4,1)]
  | 69 => [(3,1),(4,-1),(2,0),(4,1)]
  | _ => []

theorem primeNorms :
    N 56 (4,1) = 2 ∧ N 69 (3,1) = -5 ∧ N 69 (4,-1) = -5 ∧
    N 69 (2,0) = 4 ∧ N 69 (4,1) = 3 ∧
    (List.range 2).all (fun n => decide ((n*n+n+1)%2 ≠ 0)) = true := by decide +kernel

/-- Return the number of exact divisions and the residual element. -/
def removeBase (d : Nat) (p : Z) : Nat → Z → Nat × Z
  | 0, x => (0,x)
  | fuel+1, x =>
    let n := N d p
    let y := mul d x (conj d p)
    if n != 0 && y.1%n == 0 && y.2%n == 0 then
      let r := removeBase d p fuel (y.1/n,y.2/n)
      (r.1+1,r.2)
    else (0,x)

def termOrders (d : Nat) (x : Z) : List Nat :=
  let r := (primeBases d).foldl (fun (state : List Nat × Z) p =>
    let w := removeBase d p 16 state.2
    (if w.1 == 0 then state.1 else state.1 ++ [w.1],w.2)) ([],x)
  if (N d r.2).natAbs == 1 then r.1 else [0]

theorem factorizations :
    termOrders 56 (16,-4) = [5] ∧ termOrders 69 (-23,14) = [5] ∧
    termOrders 69 (-9,-14) = [5] ∧ termOrders 69 (32,0) = [5] := by decide +kernel

theorem unitExceptions :
    add (1,0) (unit 56) = (16,4) ∧ termOrders 56 (16,4) = [5] ∧
    mul 56 (16,4) (15,-4) = (16,-4) ∧
    add (1,0) (power 69 (unit 69) 3) = (6840,1872) ∧
    termOrders 69 (6840,1872) = [3,5] := by decide +kernel

def keepUnits (p : Nat × List (Nat × Bool × Nat)) :=
  p.2.filter fun r =>
    let t := power p.1 (unit p.1) r.1
    let x := add (1,0) (if r.2.1 then t else neg t)
    (termOrders p.1 x).all (fun n => decide (5 ≤ n))

theorem unitCatalog : (entries.map (fun x => (x.D,survivors x))).map keepUnits =
    [[],[(1,true,32)],[],[],[]] := by
  rw [unitSieve]
  decide +kernel

def rowWitness (D : Nat) (x y z a b h : Z) : Bool :=
  add (add x y) z == (0,0) && add (mul D x a) (mul D y b) == (1,0) &&
  heightSquared D (x,y,z) == h

theorem witnesses :
    rowWitness 56 (-15,4) (-1,0) (16,-4) (0,0) (-1,0) (32,0) &&
    rowWitness 69 (-23,14) (-9,-14) (32,0) (-46,37) (-147,47) (3413,448) :=
  by decide +kernel

def fixedByConj (d : Nat) (a : Triple × List Nat) : Bool :=
  let (x,y,z) := a.1
  [(1,0),conj d (unit d)].any fun u =>
    let f := fun v => mul d u (conj d v)
    (N d u).natAbs == 1 &&
      [(y,x,z),(z,y,x),(x,z,y)].contains (f x,f y,f z)

theorem conjugateClasses : entries.all (fun e => (catalog e.D).all (fixedByConj e.D)) = true :=
  by decide +kernel

def gcdOne (d : Nat) (x y : Z) : Bool :=
  let z := mul d x (conj d y)
  Nat.gcd (Nat.gcd (N d x).natAbs (N d y).natAbs) (Nat.gcd z.1.natAbs z.2.natAbs) == 1

def rowCheck (d : Nat) (a : Triple × List Nat) : Bool :=
  let (x,y,z) := a.1
  let orders := termOrders d x ++ termOrders d y ++ termOrders d z
  add (add x y) z == (0,0) && gcdOne d x y && orders == a.2 &&
    orders.all (fun n => decide (5 ≤ n))

theorem catalogProof : entries.all (fun x => (catalog x.D).all (rowCheck x.D)) = true :=
  by decide +kernel

/-- After sorting exponents and dividing out the smallest, each successive
gap is at most one by the two real triangle inequalities. -/
def unitBox (d : Nat) (e : Z) : List (Nat × Nat × Bool × Bool) :=
  [0,1].flatMap fun i => [0,1].flatMap fun j =>
    [false,true].flatMap fun b => [false,true].filterMap fun c =>
      let y := power d e i
      let z := power d e (i+j)
      let r := add (add (1,0) (if b then y else neg y)) (if c then z else neg z)
      if r == (0,0) then some (i,j,b,c) else none

theorem unitBoxes : entries.all (fun x => (unitBox x.D (unit x.D)).isEmpty) = true :=
  by decide +kernel

theorem consecutiveBounds (n j fuel l u : Nat) (h : between n j fuel l u = true) :
    ∃ a : Nat, a^j < n ∧ n < (a+1)^j := by
  induction fuel generalizing l u with
  | zero =>
    simp only [between, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨l,h.1.1,by rw [← h.2]; exact h.1.2⟩
  | succ fuel ih =>
    rw [between] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨l,h.1,by rw [← (beq_iff_eq.mp he)]; exact h.2⟩
    · dsimp only at h
      split at h <;> exact ih _ _ h

theorem gapExcludes (n j : Nat) (hj : j ∈ [5,6,7,8,9]) (h : gapTest n = true) (b : Nat) :
    b^j ≠ n := by
  obtain ⟨a,ha,hb⟩ := consecutiveBounds n j 33 0 (2^32) (List.all_eq_true.mp h j hj)
  by_cases e : b ≤ a
  · have := Nat.pow_le_pow_left e j
    omega
  · have := Nat.pow_le_pow_left (show a+1 ≤ b by omega) j
    omega
end RealKFull
