import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Growth of increasing integer sequences commuting with a quadratic map

MathOverflow question 449289, https://mathoverflow.net/questions/449289
The constructions preserve the proposed prefix. The last theorem drops the prefix assumption.
The unused zeroth term is fixed to zero.
-/

namespace QuadraticGrowth

def f (n : ℕ) : ℕ := (n^2 + n + 4) / 2

lemma step (n : ℕ) : f (n+1) = f n + (n+1) := by
  unfold f
  rw [show (n+1)^2 + (n+1) + 4 = (n^2+n+4) + 2*(n+1) by ring]
  omega

lemma twice (n : ℕ) : 2 * f n = n^2+n+4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step]; nlinarith

lemma ahead (n : ℕ) : n+2 ≤ f n := by
  induction n with
  | zero => decide
  | succ n ih => rw [step]; omega

lemma mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  unfold f
  have := Nat.mul_self_le_mul_self h
  simp only [sq]
  omega

lemma gap {a b : ℕ} (h : a < b) : f a + a < f b := by
  have e := mono (show a+1 ≤ b by omega)
  rw [step] at e
  omega

lemma block_exists (n : ℕ) (h : 12 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ f k ≤ n ∧ n < f (k+1) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨4, by decide⟩
  | succ n hn ih =>
    obtain ⟨k,hk,hl,hu⟩ := ih
    by_cases e : n+1 < f (k+1)
    · exact ⟨k,hk,by omega,e⟩
    · refine ⟨k+1, by omega, by omega, ?_⟩
      rw [step (k+1)]
      omega

noncomputable def parent (n : ℕ) : ℕ :=
  if h : 12 ≤ n then (block_exists n h).choose else 0

lemma spec {n : ℕ} (h : 12 ≤ n) :
    4 ≤ parent n ∧ f (parent n) ≤ n ∧ n < f (parent n + 1) := by
  rw [parent, dif_pos h]
  exact (block_exists n h).choose_spec

lemma smaller {n : ℕ} (h : 12 ≤ n) : parent n + 1 < n := by
  have := (spec h).2.1
  have := ahead (parent n)
  omega

lemma identify {n k : ℕ} (hn : 12 ≤ n) (hl : f k ≤ n) (hu : n < f (k+1)) :
    parent n = k := by
  obtain ⟨_,a,b⟩ := spec hn
  by_cases e : k < parent n
  · have := mono (show k+1 ≤ parent n by omega)
    omega
  by_cases d : parent n < k
  · have := mono (show parent n + 1 ≤ k by omega)
    omega
  omega

def seed (fast : Bool) (n : ℕ) : ℕ :=
  if n < 9 then [0,5,9,17,29,47,73,109,155].getD n 0
  else (if fast then 391 else 147) + n

def extra (b : ℕ → Bool) (k d : ℕ) : ℕ :=
  if d = 0 then 0 else (b (k-4)).toNat

lemma extra_le (b : ℕ → Bool) (k d : ℕ) : extra b k d ≤ 1 := by
  unfold extra
  cases b (k-4) <;> split <;> decide

/-- Each block starts at a forced value. Elsewhere one optional unit is shared by the block. -/
noncomputable def g (fast : Bool) (b : ℕ → Bool) (n : ℕ) : ℕ :=
  if _h : 12 ≤ n then
    let k := parent n
    f (g fast b k) + (n - f k) + extra b k (n - f k)
  else seed fast n
termination_by n
decreasing_by exact Nat.lt_trans (Nat.lt_succ_self _) (smaller _h)

variable (s : Bool) (b : ℕ → Bool)

lemma initial {n : ℕ} (hn : n < 12) : g s b n = seed s n := by
  rw [g, dif_neg (by omega : ¬ 12 ≤ n)]

lemma block {k n : ℕ} (hk : 4 ≤ k) (hl : f k ≤ n) (hu : n < f (k+1)) :
    g s b n = f (g s b k) + (n - f k) + extra b k (n - f k) := by
  have hn : 12 ≤ n := le_trans (mono hk) hl
  rw [g, dif_pos hn, identify hn hl hu]

lemma commute {k : ℕ} (hk : 1 ≤ k) : g s b (f k) = f (g s b k) := by
  by_cases h : 4 ≤ k
  · rw [block s b h le_rfl (by rw [step]; omega)]
    simp [extra]
  · have he : f k < 12 := by have := mono (show k ≤ 3 by omega); norm_num [f] at this ⊢; omega
    rw [initial s b he, initial s b (by omega : k < 12)]
    interval_cases k <;> cases s <;> decide


lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    f n + 1 < g s b n ∧ g s b n + 1 < f (f n) ∧
    (4 ≤ n → f (n+1) < g s b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 12 ≤ n
    · obtain ⟨hk,hl,hu⟩ := spec h
      have lt := smaller h
      obtain ⟨_,upper,lower⟩ := ih (parent n) (by omega) (by omega)
      have x := gap (lower hk)
      have y := mono (show n+1 ≤ f (parent n+1) by omega)
      have z := gap (show g s b (parent n) < f (f (parent n)) by omega)
      have w := mono hl
      have v := mono w
      have p := extra_le b (parent n) (n - f (parent n))
      have q := ahead (parent n + 1)
      specialize lower hk
      rw [block s b hk hl hu]
      have t := step n
      omega
    · rw [initial s b (by omega : n < 12)]
      interval_cases n <;> cases s <;> decide

lemma increasing (n : ℕ) : g s b n < g s b (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 12 ≤ n
    · obtain ⟨hk,hl,hu⟩ := spec h
      have lt := smaller h
      have prev := ih (parent n) (by omega)
      have lower := (bounds s b (parent n) (by omega)).1
      have q := ahead (parent n)
      rw [block s b hk hl hu]
      have p := extra_le b (parent n) (n - f (parent n))
      by_cases e : n+1 = f (parent n + 1)
      · rw [e, commute s b (by omega : 1 ≤ parent n + 1)]
        have := gap prev
        rw [step] at e
        omega
      · rw [block s b hk (by omega : f (parent n) ≤ n+1) (by omega)]
        unfold extra
        split_ifs <;> omega
    · by_cases e : n = 11
      · subst n
        rw [show 11 + 1 = f 4 by decide, commute s b (by decide : 1 ≤ 4),
          initial s b (by decide : 11 < 12), initial s b (by decide : 4 < 12)]
        cases s <;> decide
      · rw [initial s b (by omega : n < 12), initial s b (by omega : n+1 < 12)]
        interval_cases n <;> cases s <;> decide

/-- The conditions in the question, together with the proposed eight values. -/
def Solution (u : ℕ → ℕ) : Prop :=
  u 0 = 0 ∧ StrictMono u ∧
  (∀ n : ℕ, 1 ≤ n → u (f n) = f (u n) ∧ f n + 1 < u n ∧
    u n + 1 < f (f n) ∧ u n ≠ n) ∧
  (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c*n < u n) ∧
  (∀ n : ℕ, n ≤ 8 → u n = [0,5,9,17,29,47,73,109,155].getD n 0)

theorem valid : Solution (g s b) := by
  refine ⟨?_, strictMono_nat_of_lt_succ (increasing s b), ?_, ?_, ?_⟩
  · rw [initial s b (by decide : 0 < 12)]
    rfl
  · intro n hn
    obtain ⟨l,r,_⟩ := bounds s b n hn
    have := ahead n
    exact ⟨commute s b hn,l,r,by omega⟩
  · intro c
    refine ⟨2*c+1, fun n hn => ?_⟩
    have h := (bounds s b n (by omega)).1
    have := twice n
    nlinarith
  · intro n hn
    rw [initial s b (by omega : n < 12), seed, if_pos (by omega : n < 9)]

/-- At the second point in each block we can recover its binary choice. -/
theorem independent : Function.Injective (g s) := by
  intro b₁ b₂ he
  funext i
  have hu : f (i+4) + 1 < f (i+4+1) := by rw [step (i+4)]; omega
  have e := congrFun he (f (i+4)+1)
  rw [block s b₁ (by omega : 4 ≤ i+4) (by omega) hu,
      block s b₂ (by omega : 4 ≤ i+4) (by omega) hu, he] at e
  simp [extra] at e
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp [h₁, h₂] at e ⊢



lemma cube_step (x y : ℕ) (hx : 17 ≤ x) (hy : 4*y ≤ x^3) :
    4 * (f y + x + 1) ≤ (f x)^3 := by
  have hy2 := Nat.pow_le_pow_left hy 2
  have hfx : (2 * f x)^3 = (x^2 + x + 4)^3 := by rw [twice]
  have hfy := twice y
  have h3 : x ≤ x^3 := by nlinarith [Nat.mul_le_mul_left (x^2) hx]
  have h4 : 17 * x^3 ≤ x^4 := by nlinarith [Nat.mul_le_mul_left (x^3) hx]
  nlinarith [Nat.zero_le (x^5)]

lemma small_step (k : ℕ) (hk : 5 ≤ k) (hu : k < 17) :
    4 * (f (g false b k) + k + 1) ≤ (f k)^3 := by
  by_cases h : k < 12
  · rw [initial false b h]
    interval_cases k <;> decide
  · have hl : f 4 ≤ k := by change 12 ≤ k; omega
    have hr : k < f (4+1) := hu
    have e := extra_le b 4 (k - f 4)
    have low := mono (show 12 ≤ k by omega)
    have bound : g false b k ≤ 442 := by
      rw [block false b (by decide : 4 ≤ 4) hl hr, initial false b (by decide : 4 < 12)]
      change 437 + (k - 12) + extra b 4 (k - 12) ≤ 442
      change extra b 4 (k - 12) ≤ 1 at e
      omega
    have w := mono bound
    have q := Nat.pow_le_pow_left low 3
    norm_num [f] at q w ⊢
    omega

theorem slow (n : ℕ) (hn : 17 ≤ n) : 4 * g false b n ≤ n^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨hk,hl,hu⟩ := spec (show 12 ≤ n by omega)
    have he : 5 ≤ parent n := by
      by_contra! h
      have r := mono (show parent n + 1 ≤ 5 by omega)
      change f (parent n + 1) ≤ 17 at r
      omega
    have hs : 4 * (f (g false b (parent n)) + parent n + 1) ≤ (f (parent n))^3 := by
      by_cases t : 17 ≤ parent n
      · have := smaller (show 12 ≤ n by omega)
        exact cube_step _ _ t (ih (parent n) (by omega) t)
      · exact small_step b _ he (by omega)
    rw [block false b hk hl hu]
    rw [step] at hu
    have := extra_le b (parent n) (n - f (parent n))
    have := Nat.pow_le_pow_left hl 3
    omega

/-- The lower bound on 4y/(x+1)^3 grows at least by one after applying f. -/
lemma jump (x y c : ℕ) (hx : 5 ≤ x) (hc : 2 ≤ c)
    (h : c * (x+1)^3 ≤ 4*y) : (c+1) * (f x + 1)^3 ≤ 4*f y := by
  have stepX : 2*(f x + 1) ≤ (x+1)^2 := by nlinarith [twice x]
  have stepC : c+1 ≤ c^2 := by nlinarith
  have h1 := Nat.mul_le_mul stepC (Nat.pow_le_pow_left stepX 3)
  have h2 := Nat.pow_le_pow_left h 2
  nlinarith only [h1,h2,twice y,Nat.zero_le y]

theorem large (m : ℕ) :
    ∃ n : ℕ, 47 + m ≤ n ∧ (m+2)*(n+1)^3 ≤ 4 * g true b n := by
  induction m with
  | zero =>
    refine ⟨f 9, by decide, ?_⟩
    rw [commute true b (by decide : 1 ≤ 9), initial true b (by decide : 9 < 12)]
    decide
  | succ m ih =>
    obtain ⟨n,hn,hg⟩ := ih
    have := ahead n
    refine ⟨f n, by omega, ?_⟩
    rw [commute true b (by omega : 1 ≤ n)]
    exact jump n _ (m+2) (by omega) (by omega) hg

theorem fast (C N : ℕ) : ∃ n : ℕ, N ≤ n ∧ C * n^3 < g true b n := by
  obtain ⟨n,hn,hu⟩ := large b (4*C+N)
  refine ⟨n,by omega,?_⟩
  have h1 := Nat.mul_le_mul (show 4*C+1 ≤ 4*C+N+2 by omega)
    (Nat.pow_le_pow_left (show n ≤ n+1 by omega) 3)
  have h2 : 0 < n := by omega
  nlinarith only [h1,hu,pow_pos h2 3]

/-- The two families use the very same eight initial values. -/
theorem growth_dichotomy :
    ∃ U V : (ℕ → Bool) → ℕ → ℕ, Function.Injective U ∧ Function.Injective V ∧
      (∀ b, Solution (U b) ∧ ∀ n ≥ 17, 4 * U b n ≤ n^3) ∧
      (∀ b, Solution (V b) ∧ ∀ C N : ℕ, ∃ n ≥ N, C * n^3 < V b n) :=
  ⟨g false, g true, independent false, independent true,
    fun a => ⟨valid false a, slow a⟩, fun a => ⟨valid true a, fast a⟩⟩

end QuadraticGrowth

namespace QuadraticGrowth

/-! Even the first two prescribed values prevent a single power law.
The comparisons use integers only. The two ratios are based on the
integer powers to avoid approximating any logarithms. -/

private lemma lowerSq (x : ℕ) : x^2 ≤ 2 * f x := by
  rw [twice]
  omega

private lemma upperSq (x : ℕ) (hx : 5 ≤ x) : 2 * (f x + 1) ≤ (x+1)^2 := by
  nlinarith [twice x]

private lemma amplify {p q A B X Y u v c : ℕ}
    (hc : 2 ≤ c) (hA : 0 < A)
    (bal : A * 2^p = B * 2^q)
    (hX : 2*u ≤ X^2) (hY : Y^2 ≤ 2*v)
    (h : c * A * X^p ≤ B * Y^q) :
    (c+1) * A * u^p ≤ B * v^q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A * 2^p by positivity)
  calc
    (A * 2^p) * ((c+1) * A * u^p)
        = (c+1) * A^2 * (2*u)^p := by rw [mul_pow]; ring
    _ ≤ c^2 * A^2 * (X^2)^p :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by nlinarith : c+1 ≤ c^2))
        (Nat.pow_le_pow_left hX p)
    _ = (c * A * X^p)^2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]; ring
    _ ≤ (B * Y^q)^2 := Nat.pow_le_pow_left h 2
    _ = B^2 * (Y^2)^q := by rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]
    _ ≤ B^2 * (2*v)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY q)
    _ = A * 2^p * (B * v^q) := by rw [bal, mul_pow]; ring


def Commutes (u : ℕ → ℕ) : Prop := ∀ i ≥ 1, u (f i) = f (u i)

def Crosses (u : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∀ C N : ℕ, (∃ x ≥ N, C * x^p < u x ^ q) ∧ (∃ y ≥ N, C * u y ^ q < y^p)

private lemma crossing {u : ℕ → ℕ} (com : Commutes u) {p q B a d : ℕ}
    (bal : 1 * 2^p = B * 2^q) (hb : 0 < B)
    (ha : 5 ≤ a) (hd : 5 ≤ d) (hud : 5 ≤ u d)
    (hi : 2 * 1 * (a+1)^p ≤ B * u a ^ q)
    (lo : 2 * B * (u d + 1)^q ≤ 1 * d^p) : Crosses u p q := by
  have up (m : ℕ) : ∃ x : ℕ, m+5 ≤ x ∧ (m+2) * 1 * (x+1)^p ≤ B * u x ^ q := by
    induction m with
    | zero => exact ⟨a,ha,hi⟩
    | succ m ih =>
      obtain ⟨x,hx,h⟩ := ih
      have := ahead x
      refine ⟨f x, by omega, ?_⟩
      rw [com x (by omega)]
      exact amplify (by omega : 2 ≤ m+2) (by decide : 0 < 1)
        bal (upperSq x (by omega)) (lowerSq (u x)) h
  have down (m : ℕ) :
      ∃ x : ℕ, m+5 ≤ x ∧ 5 ≤ u x ∧ (m+2) * B * (u x + 1)^q ≤ 1 * x^p := by
    induction m with
    | zero => exact ⟨d,hd,hud,lo⟩
    | succ m ih =>
      obtain ⟨x,hx,hy,h⟩ := ih
      have := ahead x
      have := ahead (u x)
      refine ⟨f x, by omega, ?_⟩
      rw [com x (by omega)]
      exact ⟨by omega, amplify (by omega : 2 ≤ m+2) hb
        bal.symm (upperSq (u x) hy) (lowerSq x) h⟩
  intro C N
  constructor
  · obtain ⟨x,hx,h⟩ := up (C * B + N)
    refine ⟨x,by omega,?_⟩
    have h₁ := Nat.mul_le_mul (show C * B + 1 ≤ (C * B + N + 2)*1 by omega)
      (Nat.pow_le_pow_left (show x ≤ x+1 by omega) p)
    have h₂ := pow_pos (show 0 < x by omega) p
    apply lt_of_mul_lt_mul_left _ hb.le
    nlinarith only [h₁.trans h, h₂]
  · obtain ⟨y,hy,hpos,h⟩ := down (C+N)
    refine ⟨y,by omega,?_⟩
    have h₁ := Nat.mul_le_mul (show C+1 ≤ (C+N+2)*B by nlinarith)
      (Nat.pow_le_pow_left (show u y ≤ u y+1 by omega) q)
    have h₂ := pow_pos (show 0 < u y by omega) q
    nlinarith only [h₁.trans h, h₂]

def sixth (x : ℕ) : ℕ := f (f (f (f (f (f x)))))

private lemma sixth_mono {x y : ℕ} (h : x ≤ y) : sixth x ≤ sixth y :=
  mono (mono (mono (mono (mono (mono h)))))

private lemma iterated {u : ℕ → ℕ} (com : Commutes u) {x : ℕ} (h : 1 ≤ x) :
    u (sixth x) = sixth (u x) := by
  have := ahead x
  have := ahead (f x)
  have := ahead (f (f x))
  have := ahead (f (f (f x)))
  have := ahead (f (f (f (f x))))
  unfold sixth
  rw [com _ (by omega), com _ (by omega), com _ (by omega),
      com _ (by omega), com _ (by omega), com _ h]

private lemma certificates {u : ℕ → ℕ} (com : Commutes u)
    {a d v w p q B : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hv : v ≤ u a) (hw : u d ≤ w)
    (bal : 1 * 2^p = B * 2^q) (hb : 0 < B)
    (hi : 2 * 1 * (sixth a + 1)^p ≤ B * sixth v ^ q)
    (lo : 2 * B * (sixth w + 1)^q ≤ 1 * sixth d ^ p) : Crosses u p q := by
  apply crossing com bal hb (a := sixth a) (d := sixth d)
  · exact le_trans (by decide : 5 ≤ sixth 1) (sixth_mono ha)
  · exact le_trans (by decide : 5 ≤ sixth 1) (sixth_mono hd)
  · rw [iterated com hd]
    exact le_trans (by decide : 5 ≤ sixth 0) (sixth_mono (Nat.zero_le _))
  · rw [iterated com ha]
    exact hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sixth_mono hv) q))
  · rw [iterated com hd]
    exact le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ (sixth_mono hw)) q)) lo

/-- The comparison for the proposed prefix uses only the first two entries. -/
theorem oscillation {u : ℕ → ℕ} (com : Commutes u) (h₁ : u 1 = 5) (h₂ : u 2 ≤ 9) :
    Crosses u 41 14 :=
  certificates com (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    h₁.ge h₂ (B := 2^27) (by decide) (by decide) (by decide) (by decide)

/-- Without any prefix, the value at 1 and the commutation identity already
force a crossing at one of four explicit exponents. -/
theorem universal {u : ℕ → ℕ} (com : Commutes u)
    (lb : f 1 + 1 < u 1) (ub : u 1 + 1 < f (f 1)) :
    Crosses u 41 14 ∨ Crosses u 3 1 ∨ Crosses u 33 10 ∨ Crosses u 27 8 := by
  change 4 < u 1 at lb
  change u 1 + 1 < 8 at ub
  by_cases h : u 1 = 5
  · by_cases e : u 2 ≤ 9
    · exact Or.inl (oscillation com h e)
    · right; left
      exact certificates com (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by omega : 10 ≤ u 2) h.le (B := 4) (by decide) (by decide) (by decide) (by decide)
  · have h₆ : u 1 = 6 := by omega
    right; right
    by_cases e : u 2 ≤ 11
    · left
      exact certificates com (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
        h₆.ge e (B := 2^23) (by decide) (by decide) (by decide) (by decide)
    · right
      exact certificates com (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by omega : 12 ≤ u 2) h₆.le (B := 2^19) (by decide) (by decide) (by decide) (by decide)

end QuadraticGrowth

