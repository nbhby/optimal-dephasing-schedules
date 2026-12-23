module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

section
namespace Clock
open Finset
def residue (n p t : ℕ) := (t*p)%n
def path (n p : ℕ) (k : ℕ → ℕ) (t a : ℕ) : ℤ :=
  let r := residue n p t
  if a < k r then (r:ℤ)-n else r

structure Legal (n p : ℕ) (h : ℕ → ℕ → ℤ) (s : ℕ) : Prop where
  start : ∀ a < s, h 0 a = 0
  finish : ∀ a < s, h n a = 0
  step : ∀ t < n, ∀ a < s, h (t+1) a - h t a = p ∨ h (t+1) a - h t a = (p:ℤ)-n

variable {n p s : ℕ} {k : ℕ → ℕ} {h : ℕ → ℕ → ℤ}

lemma step_mod (hp : p < n) (t : ℕ) :
    residue n p (t+1) = residue n p t + p ∨
    residue n p (t+1) + n = residue n p t + p := by
  have hr := Nat.mod_lt (t*p) (by omega : 0 < n)
  unfold residue
  rw [Nat.succ_mul,← Nat.mod_add_mod]
  by_cases hx : t*p%n+p < n
  · exact Or.inl (Nat.mod_eq_of_lt hx)
  · right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nested (hp : p < n) (hk : Monotone k) (hz : k 0 = 0) (s : ℕ) :
    Legal n p (path n p k) s := by
  constructor
  · intros; simp [path,residue,hz]
  · intros; simp [path,residue,hz]
  · intro t _ a _
    have hh := step_mod hp t
    unfold path
    dsimp only
    rcases hh with hh|hh
    · have := hk (show residue n p t ≤ residue n p (t+1) by omega)
      split_ifs <;> omega
    · have := hk (show residue n p (t+1) ≤ residue n p t by omega)
      split_ifs <;> omega

def down (h : ℕ → ℕ → ℤ) (p t a : ℕ) :=
  ((range t).filter (fun j => h (j+1) a - h j a ≠ (p:ℤ))).card

theorem displacement (hh : Legal n p h s) {a : ℕ} (ha : a < s) {t : ℕ} (ht : t ≤ n) :
    h t a = (t:ℤ)*p - (down h p t a:ℤ)*n := by
  induction t with
  | zero => simp [down,hh.start a ha]
  | succ t ih =>
    have he := ih (by omega)
    have hm := hh.step t ht a ha
    unfold down at *
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
      push_cast
      rw [show h (t+1) a = h t a + ((p:ℤ)-n) by omega,he]
      ring
    · push_cast
      rw [show h (t+1) a = h t a + (p:ℤ) by omega,he]
      ring

theorem counts (hh : Legal n p h s) (hn : 0 < n) {a : ℕ} (ha : a < s) :
    down h p n a = p ∧ n - down h p n a = n-p := by
  have he := displacement hh ha (le_refl n)
  rw [hh.finish a ha,eq_comm,sub_eq_zero,mul_comm (down h p n a:ℤ)] at he
  have hm := mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0) he
  have hd : p = down h p n a := by exact_mod_cast hm
  omega

theorem lift (hh : Legal n p h s) {a t : ℕ} (ha : a < s) (ht : t ≤ n) :
    ∃ b : ℤ, h t a = (residue n p t:ℤ) - (n:ℤ)*b := by
  refine ⟨(down h p t a:ℤ) - ↑(t*p/n),?_⟩
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (t*p) n)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  rw [displacement hh ha ht]
  unfold residue
  linarith

theorem permute (hn : 0 < n) (hc : Nat.gcd n p = 1) (f : ℕ → ℝ) :
    ∑ t ∈ range n, f (residue n p t) = ∑ r ∈ range n, f r := by
  have hi : Set.InjOn (residue n p) (range n : Set ℕ) := by
    intro a ha b hb he
    have h : a ≡ b [MOD n] := Nat.ModEq.cancel_right_of_coprime hc he
    exact h.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have hsub : (range n).image (residue n p) ⊆ range n := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hn)
  have he := eq_of_subset_of_card_le hsub (card_image_of_injOn hi).ge
  exact (sum_image hi (f:=f)).symm.trans (congrArg (fun t => ∑ i ∈ t, f i) he)
end Clock
end

section
namespace Clock
open Finset
noncomputable section

def F (n s : ℕ) (u v : ℝ) (r k : ℕ) :=
  u*((s:ℝ)*r-(n:ℝ)*k)^2 + v*(((s:ℝ)-k)*(r:ℝ)^2 + k*((r:ℝ)-n)^2)

def row (s : ℕ) (u v : ℝ) (x : ℕ → ℤ) :=
  u*(∑ i ∈ range s,(x i:ℝ))^2 + v*∑ i ∈ range s,(x i:ℝ)^2

variable {u v : ℝ} {n s r : ℕ}

def Best (n s : ℕ) (u v : ℝ) (r k : ℕ) :=
  k ≤ s ∧ ∀ l ≤ s, F n s u v r k ≤ F n s u v r l

theorem minimizer (n s : ℕ) (u v : ℝ) (r : ℕ) : ∃ k, Best n s u v r k :=
  Exists.elim (exists_min_image (range (s+1)) (F n s u v r)
    ⟨0, mem_range.mpr (Nat.zero_lt_succ s)⟩)
    (fun k h => ⟨k, Nat.le_of_lt_succ (mem_range.mp h.1),
      fun l hl => h.2 l (mem_range.mpr (Nat.lt_succ_of_le hl))⟩)

open Classical in
def chooseK (n s : ℕ) (u v : ℝ) (r : ℕ) := Nat.find (minimizer n s u v r)

theorem best (n s : ℕ) (u v : ℝ) (r : ℕ) : Best n s u v r (chooseK n s u v r) := by
  classical
  exact Nat.find_spec (minimizer n s u v r)

theorem least {k : ℕ} (h : Best n s u v r k) : chooseK n s u v r ≤ k := by
  classical
  exact Nat.find_min' (minimizer n s u v r) h

theorem initial (n s : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) : chooseK n s u v 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply least
  refine ⟨Nat.zero_le s,?_⟩
  intro j _
  simp [F]
  positivity

theorem monotone (n s : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Monotone (chooseK n s u v) := by
  intro a b hab
  let i := chooseK n s u v a
  let j := chooseK n s u v b
  have hi : Best n s u v a i := best _ _ _ _ _
  have hj : Best n s u v b j := best _ _ _ _ _
  by_contra! h
  have ha : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hb : (0:ℝ) ≤ (i:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast h.le)
  have hc : F n s u v a j ≤ F n s u v a i := by
    have hd : 0 ≤ 2*(n:ℝ)*(u*s+v)*((b:ℝ)-a)*((i:ℝ)-j) := by positivity
    have ht := hj.2 i hi.1
    unfold F at ht ⊢
    linarith
  exact h.not_ge (least (show Best n s u v a j from
    ⟨hj.1,fun l hl => hc.trans (hi.2 l hl)⟩))

lemma support_line (r n : ℝ) (b : ℤ) :
    r^2+(b:ℝ)*(n^2-2*r*n) ≤ (r-n*b)^2 := by
  have h : (0:ℝ) ≤ (b:ℝ)*((b:ℝ)-1) := by
    rcases le_or_gt b 0 with hb|hb
    · have ht : (b:ℝ) ≤ 0 := by exact_mod_cast hb
      exact mul_nonneg_of_nonpos_of_nonpos ht (by linarith)
    · have ht : (1:ℝ) ≤ b := by exact_mod_cast (show (1:ℤ) ≤ b by omega)
      exact mul_nonneg (by linarith) (by linarith)
  linarith [mul_nonneg h (sq_nonneg n)]

lemma tangent (s : ℕ) (y : ℕ → ℝ) (a : ℝ) :
    2*a*(∑ i ∈ range s,y i)-(s:ℝ)*a^2 ≤ ∑ i ∈ range s,(y i)^2 := by
  have h := sum_le_sum (s:=range s) (f:=fun i => 2*a*y i - a^2)
    (g:=fun i => (y i)^2) (fun i _ => by nlinarith [sq_nonneg (y i - a)])
  simpa only [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] using h

theorem lower (hr : r < n) (hu : 0 ≤ u) (hv : 0 ≤ v) (x : ℕ → ℤ)
    (hx : ∀ i < s, ∃ b : ℤ, x i = (r:ℤ) - (n:ℤ)*b) :
    F n s u v r (chooseK n s u v r) ≤ row s u v x := by
  classical
  let b := fun i => if h : i < s then (hx i h).choose else 0
  have he (i : ℕ) (hi : i ∈ range s) : (x i:ℝ) = (r:ℝ) - n*(b i:ℝ) := by
    have hh := mem_range.mp hi
    rw [(hx i hh).choose_spec]
    simp [b,hh]
  let K := ∑ i ∈ range s, b i
  let X := ∑ i ∈ range s, (x i:ℝ)
  have sumx : X = (s:ℝ)*r - (n:ℝ)*(K:ℝ) := by
    unfold X K
    rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,Int.cast_sum,sum_const,card_range,nsmul_eq_mul]
  have reduce (k : ℕ) (hk : k ≤ s) (hc : ((s:ℝ)*r-n*(k:ℝ))^2 ≤ X^2)
      (hp : ((s:ℝ)-k)*(r:ℝ)^2 + k*((r:ℝ)-n)^2 ≤ ∑ i ∈ range s,(x i:ℝ)^2) :
      F n s u v r (chooseK n s u v r) ≤ row s u v x :=
    ((best n s u v r).2 k hk).trans
      (add_le_add (mul_le_mul_of_nonneg_left hc hu) (mul_le_mul_of_nonneg_left hp hv))
  by_cases h0 : K < 0
  · have hK : (K:ℝ) ≤ 0 := by exact_mod_cast h0.le
    have hX : (s:ℝ)*r ≤ X := by
      rw [sumx]; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) hK]
    apply reduce 0 (by omega)
    · simp only [Nat.cast_zero,mul_zero,sub_zero]
      exact pow_le_pow_left₀ (by positivity) hX 2
    · refine le_trans ?_ (tangent s (fun i => (x i:ℝ)) r)
      push_cast
      unfold X at hX
      linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α:=ℝ) r)]
  by_cases hs : (s:ℤ) < K
  · have hK : (s:ℝ) ≤ K := by exact_mod_cast hs.le
    have hnr : (r:ℝ) ≤ n := by exact_mod_cast hr.le
    have hX : X ≤ (s:ℝ)*r-(n:ℝ)*s := by
      rw [sumx]
      exact sub_le_sub_left (by gcongr) _
    apply reduce s le_rfl
    · have hN := mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg (α:=ℝ) s)
      nlinarith
    · refine le_trans ?_ (tangent s (fun i => (x i:ℝ)) ((r:ℝ)-n))
      unfold X at hX
      linarith [mul_le_mul_of_nonpos_left hX (sub_nonpos.mpr hnr)]
  have hh : (K.toNat:ℝ) = (K:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ K))
  apply reduce K.toNat (by omega)
  · rw [hh,sumx]
  · have hi := sum_le_sum (s:=range s) (f:=fun i =>
        (r:ℝ)^2+(b i:ℝ)*((n:ℝ)^2-2*r*n)) (g:=fun i => (x i:ℝ)^2)
        (fun i h => by rw [he i h]; exact support_line _ _ _)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← Int.cast_sum] at hi
    rw [hh]
    unfold K
    linarith
end
end Clock
end

section
namespace Clock
open Finset
noncomputable section

lemma split_sum (s k : ℕ) (hk : k ≤ s) (a b : ℝ) :
    (∑ i ∈ range s, if i < k then a else b) = k*a+((s:ℝ)-k)*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add]
  rw [sum_congr (s₂:=range k) (g:=fun _ => a) rfl (fun i hi => ite_eq_left (mem_range.mp hi))]
  rw [sum_congr (s₂:=range d) (g:=fun _ => b) rfl (fun i _ => ite_eq_right (by omega))]
  simp

theorem attain (n p s : ℕ) (u v : ℝ) (k : ℕ → ℕ) (hk : ∀ r, k r ≤ s) (t : ℕ) :
    row s u v (path n p k t) = F n s u v (residue n p t) (k (residue n p t)) := by
  let r := residue n p t
  have h₁ (i : ℕ) : (path n p k t i:ℝ) =
      if i < k r then (r:ℝ)-n else r := by
    unfold path
    simp only [r,apply_ite (Int.cast : ℤ → ℝ),Int.cast_sub,Int.cast_natCast]
  have h₂ (i : ℕ) : (path n p k t i:ℝ)^2 =
      if i < k r then ((r:ℝ)-n)^2 else (r:ℝ)^2 := by
    rw [h₁]; split <;> rfl
  unfold row F
  simp_rw [h₂,h₁,split_sum _ _ (hk r)]
  unfold r
  ring

def cost (n s : ℕ) (u v : ℝ) (h : ℕ → ℕ → ℤ) :=
  ∑ t ∈ range n, row s u v (h t)

def formula (n s : ℕ) (u v : ℝ) :=
  ∑ r ∈ range n, F n s u v r (chooseK n s u v r)

theorem exact {n p : ℕ} (s : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p < n) (hc : Nat.gcd n p = 1) :
    IsLeast {z : ℝ | ∃ h, Legal n p h s ∧ cost n s u v h = z} (formula n s u v) ∧
    (∀ a < s, down (path n p (chooseK n s u v)) p n a = p) := by
  let k := chooseK n s u v
  have hn : 0 < n := by omega
  have hl := nested hp (monotone n s hu hv) (initial n s hu hv) s
  have hq := permute hn hc (fun r => F n s u v r (k r))
  refine ⟨⟨⟨path n p k,hl,?_⟩,?_⟩,fun _ ha => (counts hl hn ha).1⟩
  · refine Eq.trans ?_ hq
    exact sum_congr rfl (fun t _ => attain n p s u v k (fun r => (best n s u v r).1) t)
  · rintro z ⟨h,hL,rfl⟩
    refine le_trans (le_of_eq hq.symm) ?_
    apply sum_le_sum
    intro t ht
    exact lower (Nat.mod_lt _ hn) hu hv _ (fun _ ha => lift hL ha (mem_range.mp ht).le)

theorem convention {n p s : ℕ} {h : ℕ → ℕ → ℤ} (hh : Legal n p h s) (u v : ℝ) :
    cost n s u v h = ∑ t ∈ range n, row s u v (h (t+1)) := by
  have hf : row s u v (h 0) = row s u v (h n) := by
    unfold row
    have he : ∀ i ∈ range s, h 0 i = h n i := by
      intro i hi; rw [hh.start _ (mem_range.mp hi),hh.finish _ (mem_range.mp hi)]
    rw [sum_congr rfl (fun i hi => congrArg (Int.cast : ℤ → ℝ) (he i hi)),
        sum_congr rfl (fun i hi => congrArg (fun z : ℤ => (z:ℝ)^2) (he i hi))]
  have ht := sum_range_sub (fun t => row s u v (h t)) n
  rw [sum_sub_distrib,hf,sub_self] at ht
  exact (sub_eq_zero.mp ht).symm
end
end Clock
end

section
namespace Clock
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

abbrev law (w : ℝ≥0) := gaussianReal 0 w
abbrev noise (s : ℕ) (u v : ℝ≥0) :=
  (law u).prod (Measure.pi (fun _ : Fin s => law v))

def phase (a x : ℝ) : ℂ := Complex.exp (a*x*Complex.I)
def signal (s : ℕ) (h : ℕ → ℤ) (z : ℝ × (Fin s → ℝ)) : ℂ :=
  phase (∑ i ∈ range s, (h i:ℝ)) z.1 * ∏ i : Fin s, phase (h i.val) (z.2 i)

lemma scalar (u : ℝ≥0) (x : ℝ) :
    (∫ y, phase x y ∂law u) = ↑(Real.exp (-(u:ℝ)*x^2/2)) := by
  unfold phase law
  rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem joint (u v : ℝ≥0) (s : ℕ) (h : ℕ → ℤ) :
    (∫ z, signal s h z ∂noise s u v) = ↑(Real.exp (-(row s u v h)/2)) := by
  unfold signal noise
  rw [integral_prod_mul (phase _) (fun w : Fin s → ℝ => ∏ i, phase (h i.val) (w i)),
      integral_fintype_prod_eq_prod (fun i : Fin s => phase (h i.val))]
  simp_rw [scalar]
  rw [← Complex.ofReal_prod,← Real.exp_sum,← Complex.ofReal_mul,← Real.exp_add,
    Fin.sum_univ_eq_sum_range (fun i => -(v:ℝ)*(h i:ℝ)^2 / 2),← sum_div,← mul_sum]
  unfold row
  congr 2
  ring

def visibility (n s : ℕ) (u v : ℝ≥0) (h : ℕ → ℕ → ℤ) :=
  ‖∫ z, ∏ j : Fin n, signal s (h (j.val+1)) (z j)
    ∂Measure.pi (fun _ : Fin n => noise s u v)‖

theorem log_cost {n p s : ℕ} (u v : ℝ≥0) {h : ℕ → ℕ → ℤ} (hh : Legal n p h s) :
    -Real.log (visibility n s u v h) = cost n s u v h / 2 := by
  unfold visibility
  rw [integral_fintype_prod_eq_prod (fun j : Fin n => signal s (h (j.val+1)))]
  simp_rw [joint]
  rw [← Complex.ofReal_prod,← Real.exp_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp,
      Fin.sum_univ_eq_sum_range (fun i => -row s u v (h (i+1))/2),← sum_div,
      sum_neg_distrib,convention hh]
  ring

theorem physical_optimum {n p : ℕ} (s : ℕ) (u v : ℝ≥0)
    (hp : p < n) (hc : Nat.gcd n p = 1) :
    IsLeast {z : ℝ | ∃ h, Legal n p h s ∧ -Real.log (visibility n s u v h) = z}
      (formula n s u v / 2) := by
  obtain ⟨⟨⟨h,hh,he⟩,hmin⟩,_⟩ := Clock.exact s u.coe_nonneg v.coe_nonneg hp hc
  constructor
  · exact ⟨h,hh,by rw [log_cost u v hh,he]⟩
  rintro z ⟨x,hx,rfl⟩
  rw [log_cost u v hx]
  exact div_le_div_of_nonneg_right (hmin ⟨x,hx,rfl⟩) (by norm_num)
end
end Clock
end

section
namespace Clock
open Finset Filter Topology
noncomputable section

def B (n r : ℕ) (v : ℝ) := v*r*((n:ℝ)-r)
def slope (n r : ℕ) (v : ℝ) := v*(2*r-(n:ℝ))
def charge (n s r k : ℕ) := (s:ℝ)*r-(n:ℝ)*k

theorem decompose (n s r k : ℕ) (u v : ℝ) :
    F n s u v r k = s*B n r v + slope n r v * charge n s r k + u * charge n s r k ^ 2 := by
  unfold F B slope charge
  ring

theorem floor_charge {r n : ℕ} (hr : r < n) (s : ℕ) :
    s*r/n ≤ s ∧ 0 ≤ charge n s r (s*r/n) ∧ charge n s r (s*r/n) ≤ n := by
  refine ⟨Nat.div_le_of_le_mul (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ hr.le),?_⟩
  have h : charge n s r (s*r/n) = ((s*r%n:ℕ):ℝ) := by
    unfold charge
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (Nat.mod_add_div (s*r) n).symm
  rw [h]
  exact ⟨by positivity,by exact_mod_cast (Nat.mod_lt (s*r) (by omega : 0 < n)).le⟩

theorem lower_average {s : ℕ} (hs : 0 < s) (n r k : ℕ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    B n r v - (slope n r v ^ 2/4)/((s:ℝ)*u) ≤ F n s u v r k / s := by
  rw [decompose]
  have hs' : (0:ℝ) < s := by positivity
  field_simp
  linarith [sq_nonneg (2*u*charge n s r k+slope n r v)]

theorem upper_average {s r n : ℕ} (hs : 0 < s) (hr : r < n) {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    F n s u v r (chooseK n s u v r) / s ≤
      B n r v + (|slope n r v| * n)/s + (u/s)*(n:ℝ)^2 := by
  obtain ⟨hk,h0,hn⟩ := floor_charge hr s
  refine le_trans (div_le_div_of_nonneg_right ((best n s u v r).2 _ hk) (by positivity)) ?_
  rw [decompose,div_le_iff₀ (by positivity : (0:ℝ) < s)]
  have h₁ := mul_le_mul (le_abs_self (slope n r v)) hn h0 (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hn 2) hu
  have hs' : (0:ℝ) < s := by positivity
  field_simp
  linarith

variable {u : ℕ → ℝ} {n r : ℕ}

theorem limit_row (hr : r < n) (v : ℝ)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ => F n s (u s) v r (chooseK n s (u s) v r) / s) atTop (𝓝 (B n r v)) := by
  have pos : ∀ᶠ s in atTop, 0 < s ∧ 0 < u s := by
    filter_upwards [eventually_gt_atTop 0,hγ.eventually (eventually_gt_atTop 0)] with s hs ht
    exact ⟨hs,pos_of_mul_pos_right ht (by positivity : (0:ℝ) ≤ s)⟩
  have h₁ := (tendsto_const_nhds (x:=B n r v)).sub
    ((tendsto_const_nhds (x:=slope n r v ^ 2/4)).div_atTop hγ)
  have h₂ := ((tendsto_const_nhds (x:=B n r v)).add
    ((tendsto_const_nhds (x:=|slope n r v| * n)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).add (hδ.mul_const ((n:ℝ)^2))
  simp only [sub_zero,zero_mul,add_zero] at h₁ h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [pos] with s hs using lower_average hs.1 _ _ _ hs.2 v
  · filter_upwards [pos] with s hs using upper_average hs.1 hr hs.2.le v

lemma quadratic_sum (n m : ℕ) (v : ℝ) :
    (∑ r ∈ range m, B n r v) =
      v * m * ((m:ℝ)-1) * (3*n-2*(m:ℝ)+1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; unfold B; push_cast; ring

theorem strong_limit (n : ℕ) (v : ℝ)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ => formula n s (u s) v / s) atTop
      (𝓝 (v*n*((n:ℝ)^2-1)/6)) := by
  have ht := tendsto_finsetSum (f:=fun r (s : ℕ) =>
      F n s (u s) v r (chooseK n s (u s) v r) / s) (range n)
      (fun _ hr => limit_row (mem_range.mp hr) v hγ hδ)
  simp only [← sum_div,quadratic_sum] at ht
  unfold formula
  convert ht using 2
  ring
end
end Clock
end

section
namespace Clock
open Finset Filter Topology
noncomputable section

def nearest (n r : ℕ) := min ((r:ℝ)^2) (((r:ℝ)-n)^2)

lemma private_row (n s r : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    F n s 0 v r (chooseK n s 0 v r) = v*s*nearest n r := by
  let k := chooseK n s 0 v r
  have hk := best n s 0 v r
  have h : (k:ℝ) ≤ s := by exact_mod_cast hk.1
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left ((r:ℝ)^2) (((r:ℝ)-n)^2)) (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right ((r:ℝ)^2) (((r:ℝ)-n)^2))
    (Nat.cast_nonneg (α:=ℝ) k)
  apply le_antisymm
  · unfold nearest
    rcases le_total ((r:ℝ)^2) (((r:ℝ)-n)^2) with h'|h'
    · rw [min_eq_left h']
      refine (hk.2 0 (Nat.zero_le s)).trans ?_
      simp [F,mul_assoc]
    · rw [min_eq_right h']
      refine (hk.2 s le_rfl).trans ?_
      simp [F,mul_assoc]
  · unfold F nearest
    unfold k at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hv]

theorem private_only (n s : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    formula n s 0 v = v*s*∑ r ∈ range n, nearest n r := by
  unfold formula
  simp_rw [private_row _ _ _ hv, mul_sum]

lemma squares (m : ℕ) :
    (∑ i ∈ range m, ((i:ℝ)+1)^2) = (m:ℝ)*(m+1)*(2*m+1)/6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

theorem odd_sum (m : ℕ) :
    (∑ r ∈ range (2*m+1), nearest (2*m+1) r) =
      ((2*m+1:ℕ):ℝ)*(((2*m+1:ℕ):ℝ)^2-1)/12 := by
  rw [show 2*m+1 = m+1+m by omega,sum_range_add]
  have hl (i : ℕ) (hi : i ∈ range (m+1)) : nearest (m+1+m) i = (i:ℝ)^2 := by
    have h : (i:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    unfold nearest
    push_cast
    apply min_eq_left
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α:=ℝ) m)]
  have hr (i : ℕ) (hi : i ∈ range m) :
      nearest (m+1+m) (m+1+i) = (((m-1-i:ℕ):ℝ)+1)^2 := by
    have h := mem_range.mp hi
    have h' : ((m-1-i:ℕ):ℝ)+1+i = m := by exact_mod_cast (show m-1-i+1+i=m by omega)
    unfold nearest
    push_cast
    rw [min_eq_right (by nlinarith [show 0 ≤ (m:ℝ)*i by positivity])]
    rw [show ((m-1-i:ℕ):ℝ)+1 = (m:ℝ)-i by linarith]
    ring
  rw [sum_congr rfl hl,sum_congr rfl hr,sum_range_succ',
      sum_range_reflect (fun i => ((i:ℝ)+1)^2) m]
  push_cast
  rw [squares]
  ring

variable {u : ℕ → ℝ} {n p : ℕ}

lemma cost_split (n s : ℕ) (w v : ℝ) (h : ℕ → ℕ → ℤ) :
    cost n s w v h = cost n s w 0 h + cost n s 0 v h ∧
    cost n s w 0 h = 2*(cost n s w v h - cost n s (w/2) v h) := by
  unfold cost
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum]
  constructor <;> apply sum_congr rfl <;> intros <;> unfold row <;> ring

theorem separate (hp : p < n) (hc : Nat.gcd n p = 1) {v : ℝ} (hv : 0 ≤ v)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0))
    (h : ℕ → ℕ → ℕ → ℤ) (hl : ∀ s, Legal n p (h s) s)
    (he : ∀ s, cost n s (u s) v (h s) = formula n s (u s) v) :
    Tendsto (fun s : ℕ => cost n s (u s) 0 (h s) / s) atTop (𝓝 0) ∧
    Tendsto (fun s : ℕ => cost n s 0 v (h s) / s) atTop (𝓝 (v*n*((n:ℝ)^2-1)/6)) := by
  have h₁ := strong_limit n v hγ hδ
  have h₂ := strong_limit (u:=fun s => u s/2) n v
    (by simp_rw [← mul_div_assoc]; exact hγ.atTop_div_const (by norm_num))
    (by simp_rw [div_right_comm (u _) 2]; simpa using hδ.div_const 2)
  have hz := (h₁.sub h₂).const_mul 2
  simp only [sub_self,mul_zero] at hz
  have ht : Tendsto (fun s : ℕ => cost n s (u s) 0 (h s) / s) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    · filter_upwards [hγ.eventually (eventually_gt_atTop 0)] with s hs
      have hu := pos_of_mul_pos_right hs (by positivity : (0:ℝ) ≤ s)
      unfold cost row
      positivity
    · filter_upwards [hγ.eventually (eventually_gt_atTop 0)] with s hs
      have hu := pos_of_mul_pos_right hs (by positivity : (0:ℝ) ≤ s)
      have hb := (Clock.exact s (half_pos hu).le hv hp hc).1.2 ⟨h s,hl s,rfl⟩
      rw [(cost_split n s (u s) v (h s)).2,he,mul_div_assoc,sub_div]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (div_le_div_of_nonneg_right hb (by positivity)) _) (by norm_num)
  refine ⟨ht,?_⟩
  have hf := h₁.sub ht
  simp only [← he,fun s => (cost_split n s (u s) v (h s)).1,add_div,add_sub_cancel_left,sub_zero] at hf
  exact hf

theorem doubled {m : ℕ} (hp : p < 2*m+1) (hc : Nat.gcd (2*m+1) p = 1)
    {v : ℝ} (hv : 0 ≤ v)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0))
    (h : ℕ → ℕ → ℕ → ℤ) (hl : ∀ s, Legal (2*m+1) p (h s) s)
    (he : ∀ s, cost (2*m+1) s (u s) v (h s) = formula (2*m+1) s (u s) v) :
    Tendsto (fun s : ℕ => cost (2*m+1) s 0 v (h s) / s) atTop
      (𝓝 (2 * formula (2*m+1) 1 0 v)) := by
  rw [private_only _ _ hv,odd_sum]
  convert (separate hp hc hv hγ hδ h hl he).2 using 2
  push_cast
  ring
end
end Clock
end
