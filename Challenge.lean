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

/-!
# Individual return on the fastest clock

The named ports are a < s. A legal history has length n and increments p
or p-n on each port. The least minimizer uses a fixed ordering of ports.
u and v are variances per tick. The cost is twice the negative log
visibility for a same-sign product. The last two statements quantify over
all minimizing schedules. The selection below includes its elementary
existence proof so that the minimum is an actual finite minimum.
-/
namespace Clock
open Finset
/-- The representative of t*p modulo n in the interval from zero to n-1 for positive n. -/
def residue (n p t : ℕ) := (t*p)%n
/-- At time t the first k(r) port labels take r-n, the remaining labels take r, where r is the clock residue. -/
def path (n p : ℕ) (k : ℕ → ℕ) (t a : ℕ) : ℤ :=
  let r := residue n p t
  if a < k r then (r:ℤ)-n else r

/-- Every label below s begins and ends in mode zero, taking one of the two permitted steps at each of the n ticks. -/
structure Legal (n p : ℕ) (h : ℕ → ℕ → ℤ) (s : ℕ) : Prop where
  start : ∀ a < s, h 0 a = 0
  finish : ∀ a < s, h n a = 0
  step : ∀ t < n, ∀ a < s, h (t+1) a - h t a = p ∨ h (t+1) a - h t a = (p:ℤ)-n

variable {n p s : ℕ} {k : ℕ → ℕ} {h : ℕ → ℕ → ℤ}

/-- A monotone lower occupancy vanishing at residue zero gives legal paths on fixed labels. -/
theorem nested (hp : p < n) (hk : Monotone k) (hz : k 0 = 0) (s : ℕ) :
    Legal n p (path n p k) s := by
  sorry

/-- Number of steps other than +p among the first t moves of label a. -/
def down (h : ℕ → ℕ → ℤ) (p t a : ℕ) :=
  ((range t).filter (fun j => h (j+1) a - h j a ≠ (p:ℤ))).card

/-- Return forces p negative moves and n-p positive moves per label when p<n. -/
theorem counts (hh : Legal n p h s) (hn : 0 < n) {a : ℕ} (ha : a < s) :
    down h p n a = p ∧ n - down h p n a = n-p := by
  sorry

end Clock

namespace Clock
open Finset
noncomputable section

/-- Row cost for k of s modes at r-n and the others at r, for k at most s. -/
def F (n s : ℕ) (u v : ℝ) (r k : ℕ) :=
  u*((s:ℝ)*r-(n:ℝ)*k)^2 + v*(((s:ℝ)-k)*(r:ℝ)^2 + k*((r:ℝ)-n)^2)

/-- Common variance times the square of the mode sum plus private variance times the sum of squares. -/
def row (s : ℕ) (u v : ℝ) (x : ℕ → ℤ) :=
  u*(∑ i ∈ range s,(x i:ℝ))^2 + v*∑ i ∈ range s,(x i:ℝ)^2

variable {u v : ℝ} {n s r : ℕ}

/-- The feasible count k attains the smallest row cost among integers from zero through s. -/
def Best (n s : ℕ) (u v : ℝ) (r k : ℕ) :=
  k ≤ s ∧ ∀ l ≤ s, F n s u v r k ≤ F n s u v r l

/-- The row cost on the nonempty finite count set attains its minimum. -/
theorem minimizer (n s : ℕ) (u v : ℝ) (r : ℕ) : ∃ k, Best n s u v r k :=
  Exists.elim (exists_min_image (range (s+1)) (F n s u v r)
    ⟨0, mem_range.mpr (Nat.zero_lt_succ s)⟩)
    (fun k h => ⟨k, Nat.le_of_lt_succ (mem_range.mp h.1),
      fun l hl => h.2 l (mem_range.mpr (Nat.lt_succ_of_le hl))⟩)

open Classical in
/-- Least minimizing lower occupancy, including at a tie. -/
def chooseK (n s : ℕ) (u v : ℝ) (r : ℕ) := Nat.find (minimizer n s u v r)

/-- Twice the log loss, summed over times zero through n-1. On a legal path times zero and n give identical zero rows. -/
def cost (n s : ℕ) (u v : ℝ) (h : ℕ → ℕ → ℤ) :=
  ∑ t ∈ range n, row s u v (h t)

/-- Sum of separate finite row minima over residues from zero through n-1. -/
def formula (n s : ℕ) (u v : ℝ) :=
  ∑ r ∈ range n, F n s u v r (chooseK n s u v r)

/-- For coprime p,n with p<n, the row bound is the least total cost among legal histories. -/
theorem exact {n p : ℕ} (s : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p < n) (hc : Nat.gcd n p = 1) :
    IsLeast {z : ℝ | ∃ h, Legal n p h s ∧ cost n s u v h = z} (formula n s u v) ∧
    (∀ a < s, down (path n p (chooseK n s u v)) p n a = p) := by
  sorry

end
end Clock

namespace Clock
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

/-- Centered real Gaussian with variance w, allowing w=0. -/
abbrev law (w : ℝ≥0) := gaussianReal 0 w
/-- One centered common Gaussian of variance u and s independent private Gaussians of variance v, all independent within a tick. -/
abbrev noise (s : ℕ) (u v : ℝ≥0) :=
  (law u).prod (Measure.pi (fun _ : Fin s => law v))

/-- Unit complex number of angle a*x. -/
def phase (a x : ℝ) : ℂ := Complex.exp (a*x*Complex.I)
/-- The product phase at a tick, with common angle applied to the sum of modes and individual angles to their own modes. -/
def signal (s : ℕ) (h : ℕ → ℤ) (z : ℝ × (Fin s → ℝ)) : ℂ :=
  phase (∑ i ∈ range s, (h i:ℝ)) z.1 * ∏ i : Fin s, phase (h i.val) (z.2 i)

/-- Modulus of the expected product over ticks 1 through n, using independent draws of the entire one-tick noise vector. -/
def visibility (n s : ℕ) (u v : ℝ≥0) (h : ℕ → ℕ → ℤ) :=
  ‖∫ z, ∏ j : Fin n, signal s (h (j.val+1)) (z j)
    ∂Measure.pi (fun _ : Fin n => noise s u v)‖

/-- On a legal schedule the negative log visibility equals half the quadratic cost. -/
theorem log_cost {n p s : ℕ} (u v : ℝ≥0) {h : ℕ → ℕ → ℤ} (hh : Legal n p h s) :
    -Real.log (visibility n s u v h) = cost n s u v h / 2 := by
  sorry


/-- Minimum negative log visibility for the independent Gaussian model. -/
theorem physical_optimum {n p : ℕ} (s : ℕ) (u v : ℝ≥0)
    (hp : p < n) (hc : Nat.gcd n p = 1) :
    IsLeast {z : ℝ | ∃ h, Legal n p h s ∧ -Real.log (visibility n s u v h) = z}
      (formula n s u v / 2) := by
  sorry

end
end Clock

namespace Clock
open Filter Topology
variable {u : ℕ → ℝ} {n p : ℕ}


/-- Along any legal schedules attaining the row formula, common cost per label vanishes and private cost per label tends to v*n*(n^2-1)/6 in the stated regime. -/
theorem separate (hp : p < n) (hc : Nat.gcd n p = 1) {v : ℝ} (hv : 0 ≤ v)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0))
    (h : ℕ → ℕ → ℕ → ℤ) (hl : ∀ s, Legal n p (h s) s)
    (he : ∀ s, cost n s (u s) v (h s) = formula n s (u s) v) :
    Tendsto (fun s : ℕ => cost n s (u s) 0 (h s) / s) atTop (𝓝 0) ∧
    Tendsto (fun s : ℕ => cost n s 0 v (h s) / s) atTop (𝓝 (v*n*((n:ℝ)^2-1)/6)) := by
  sorry


/-- For odd periods in the same regime private cost per label tends to twice the isolated private optimum. -/
theorem doubled {m : ℕ} (hp : p < 2*m+1) (hc : Nat.gcd (2*m+1) p = 1)
    {v : ℝ} (hv : 0 ≤ v)
    (hγ : Tendsto (fun s : ℕ => (s:ℝ)*u s) atTop atTop)
    (hδ : Tendsto (fun s : ℕ => u s / (s:ℝ)) atTop (𝓝 0))
    (h : ℕ → ℕ → ℕ → ℤ) (hl : ∀ s, Legal (2*m+1) p (h s) s)
    (he : ∀ s, cost (2*m+1) s (u s) v (h s) = formula (2*m+1) s (u s) v) :
    Tendsto (fun s : ℕ => cost (2*m+1) s 0 v (h s) / s) atTop
      (𝓝 (2 * formula (2*m+1) 1 0 v)) := by
  sorry
end Clock
