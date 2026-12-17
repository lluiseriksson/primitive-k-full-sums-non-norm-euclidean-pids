import RealKFull.Minimum
namespace RealKFull
set_option maxHeartbeats 6000000

/-- Ideals over the rational prime p, expressed in basis coordinates. -/
structure PrimeAbove (D : Nat) (p : Int) (I : Z → Prop) : Prop where
  over : I (p,0)
  proper : ¬ I (1,0)
  sub : ∀ {x y}, I x → I y → I (add x (neg y))
  absorb : ∀ {x}, I x → ∀ y, I (mul D x y)
  prime : ∀ {x y}, I (mul D x y) → I x ∨ I y

def span (D : Nat) (g x : Z) := ∃ y, x = mul D g y
def quotientBy (D : Nat) (g x : Z) : Z :=
  let v := mul D (conj D g) x
  (v.1/N D g,v.2/N D g)
def dividesCheck (D : Nat) (g x : Z) := decide (x = mul D g (quotientBy D g x))

theorem dividesSound {D : Nat} {g x : Z} (h : dividesCheck D g x = true) :
    span D g x := ⟨_,of_decide_eq_true h⟩

def grid (p : Int) : List Z :=
  (List.range p.toNat).flatMap fun (i : Nat) => (List.range p.toNat).map fun (j : Nat) => ((i:Int),(j:Int))
def maximalCheck (D : Nat) (p : Int) (g : Z) :=
  dividesCheck D g (p,0) && (grid p).all fun x =>
    dividesCheck D g x || (grid p).any fun y =>
      dividesCheck D g (add (mul D x y) (-1,0))

theorem maximalSound {D : Nat} {p : Int} {I : Z → Prop} (hp : 0 < p)
    (hi : PrimeAbove D p I) {g : Z} (hg : I g) (tab : maximalCheck D p g = true) :
    ∀ x, I x ↔ span D g x := by
  intro x
  constructor
  · intro hx
    simp only [maximalCheck,Bool.and_eq_true,List.all_eq_true] at tab
    have mem : reduced x p ∈ grid p := by
      have m (a : Int) : (a%p).toNat < p.toNat ∧ ((a%p).toNat:Int) = a%p := by
        have := Int.emod_nonneg a (Int.ne_of_gt hp)
        have := Int.emod_lt_of_pos a hp
        omega
      exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (m x.1).1,
        List.mem_map.mpr ⟨_,List.mem_range.mpr (m x.2).1,Prod.ext (m x.1).2 (m x.2).2⟩⟩
    have test := tab.2 _ mem
    rw [reduce_eq] at test
    have rel : rest x p (quotient x p) = add x (neg (mul D (p,0) (quotient x p))) := by
      simp [rest,add,neg,mul,Int.sub_eq_add_neg]
    have hr : I (rest x p (quotient x p)) := rel.symm ▸ hi.sub hx (hi.absorb hi.over _)
    rcases Bool.or_eq_true_iff.mp test with ok|h
    · obtain ⟨a,ha⟩ := dividesSound tab.1
      obtain ⟨b,hb⟩ := dividesSound ok
      refine ⟨add b (mul D a (quotient x p)),?_⟩
      have eq : x = add (mul D g b) (mul D (p,0) (quotient x p)) := by
        rw [← hb,rel]
        apply Prod.ext <;> dsimp only [add,neg] <;> omega
      have f (y : Z) : add (mul D g b) (mul D (mul D g a) y) = mul D g (add b (mul D a y)) := by
        apply Prod.ext <;> dsimp only [add,mul] <;> expandInt
      exact eq.trans (by rw [ha,f])
    · obtain ⟨y,_,ok⟩ := List.any_eq_true.mp h
      obtain ⟨z,hz⟩ := dividesSound ok
      have f := hi.absorb hg z
      rw [← hz] at f
      have t := hi.sub (hi.absorb hr y) f
      have eq (a : Z) : add a (neg (add a (-1,0))) = (1,0) := by
        apply Prod.ext <;> dsimp only [add,neg] <;> omega
      rw [eq] at t
      exact False.elim (hi.proper t)
  · rintro ⟨z,rfl⟩
    exact hi.absorb hg z

def generators (D : Nat) (p : Int) : Z × Z :=
  if D = 56 ∧ p = 2 then ((4,1),(4,1))
  else if D = 61 ∧ p = 3 then ((3,1),(4,-1))
  else if D = 69 ∧ p = 3 then ((4,1),(4,1))
  else ((p,0),(p,0))

def primeCheck (D : Nat) (p : Int) :=
  let g := generators D p
  dividesCheck D (p,0) (mul D g.1 g.2) && maximalCheck D p g.1 && maximalCheck D p g.2

theorem minkowskiTable : entries.all (fun e =>
    decide (36 < e.D ∧ 25*e.D < 1936 ∧ e.D < 100) &&
    primeCheck e.D 2 && primeCheck e.D 3) = true := by decide +kernel

theorem smallPrimePrincipal (e : Entry) (he : e ∈ entries) (p : Int) (hp : p = 2 ∨ p = 3)
    (I : Z → Prop) (hi : PrimeAbove e.D p I) :
    ∃ g, (g = (generators e.D p).1 ∨ g = (generators e.D p).2) ∧
      ∀ x, I x ↔ span e.D g x := by
  have t := List.all_eq_true.mp minkowskiTable e he
  simp only [Bool.and_eq_true] at t
  have check : primeCheck e.D p = true := by
    rcases hp with rfl|rfl
    · exact t.1.2
    · exact t.2
  simp only [primeCheck,Bool.and_eq_true] at check
  obtain ⟨a,ha⟩ := dividesSound check.1.1
  have f := hi.absorb hi.over a
  rw [← ha] at f
  rcases hi.prime f with h|h
  · exact ⟨_,.inl rfl,maximalSound (by omega) hi h check.1.2⟩
  · exact ⟨_,.inr rfl,maximalSound (by omega) hi h check.2⟩

/-- Factorization of Minkowski representatives expressed as products of ideals. -/
def times (D : Nat) (I J : Z → Prop) (z : Z) :=
  ∃ terms : List (Z × Z), (∀ t ∈ terms, I t.1 ∧ J t.2) ∧
    z = terms.foldr (fun t w => add (mul D t.1 t.2) w) (0,0)

theorem productSpan (D : Nat) (a b : Z) (z : Z) :
    times D (span D a) (span D b) z ↔ span D (mul D a b) z := by
  constructor
  · rintro ⟨ts,h,rfl⟩
    induction ts with
    | nil => exact ⟨(0,0),by simp [mul]⟩
    | cons t ts ih =>
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h t (by simp)
      obtain ⟨w,hw⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      refine ⟨add (mul D x y) w,?_⟩
      rw [List.foldr_cons,hw,hx,hy]
      apply Prod.ext <;> dsimp only [add,mul] <;> expandInt
  · rintro ⟨x,rfl⟩
    refine ⟨[(a,mul D b x)],?_,?_⟩
    · intro t h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨(1,0),by simp [mul]⟩,x,rfl⟩
    · simp only [List.foldr_cons,List.foldr_nil]
      apply Prod.ext <;> simp only [add,mul,Int.add_zero] <;> expandInt

inductive SmallProduct (D : Nat) : (Z → Prop) → Prop where
  | one : SmallProduct D (span D (1,0))
  | prime {I p} : (p = 2 ∨ p = 3) → PrimeAbove D p I → SmallProduct D I
  | product {I J} : SmallProduct D I → SmallProduct D J → SmallProduct D (times D I J)

theorem smallPrincipal (e : Entry) (he : e ∈ entries) (I : Z → Prop) (h : SmallProduct e.D I) :
    ∃ g, I = span e.D g := by
  induction h with
  | one => exact ⟨_,rfl⟩
  | prime hp hi =>
    obtain ⟨g,_,hg⟩ := smallPrimePrincipal e he _ hp _ hi
    exact ⟨g,funext fun x => propext (hg x)⟩
  | product _ _ l r =>
    obtain ⟨a,rfl⟩ := l
    obtain ⟨b,rfl⟩ := r
    exact ⟨_,funext fun z => propext (productSpan _ a b z)⟩

/-- Every class has a representative supported above 2 and 3 by Minkowski
and ideal factorization. The class map here is only used on integral ideals. -/
theorem classNumberOne (e : Entry) (he : e ∈ entries) {Class : Type}
    (cls : (Z → Prop) → Class) (principal : Class)
    (spanClass : ∀ a, N e.D a ≠ 0 → cls (span e.D a) = principal)
    (minkowski : ∀ c, ∃ I, SmallProduct e.D I ∧ cls I = c ∧ ∃ x, I x ∧ N e.D x ≠ 0) :
    ∀ c, c = principal := by
  intro c
  obtain ⟨I,h,rfl,x,hx,hn⟩ := minkowski c
  obtain ⟨g,rfl⟩ := smallPrincipal e he _ h
  apply spanClass
  obtain ⟨y,rfl⟩ := hx
  rw [normStep] at hn
  intro h0
  exact hn (by rw [h0,Int.zero_mul])

/-- Cancel the generator of the numerator and denominator ideal. -/
theorem primitivePair (D : Nat) (x y g a b r s : Z) (hg : N D g ≠ 0)
    (hx : x = mul D g a) (hy : y = mul D g b)
    (hb : g = add (mul D x r) (mul D y s)) :
    mul D x b = mul D y a ∧ add (mul D a r) (mul D b s) = (1,0) := by
  subst x y
  constructor
  · apply Prod.ext <;> dsimp only [mul] <;> expandInt
  let v := add (mul D a r) (mul D b s)
  have f : mul D g v = g := by
    refine Eq.trans ?_ hb.symm
    apply Prod.ext <;> dsimp only [mul,v,add] <;> expandInt
  have gmul (u : Z) : mul D (conj D g) (mul D g u) = (N D g*u.1,N D g*u.2) := by
    apply Prod.ext <;> dsimp only [N,binaryNorm,conj,mul] <;> expandInt
  have h : mul D g v = mul D g (1,0) := by rw [f]; simp [mul]
  have w := congrArg (mul D (conj D g)) h
  rw [gmul,gmul] at w
  exact Prod.ext (Int.eq_of_mul_eq_mul_left hg (congrArg Prod.fst w))
    (Int.eq_of_mul_eq_mul_left hg (congrArg Prod.snd w))
end RealKFull
