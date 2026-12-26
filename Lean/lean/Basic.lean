/- Integer data and normalized checks for a finite WT witness.
   For each i, p_i = p i / pd, x_il = δ G_il = x i l / xd, y_ij = H_ij = y i j / yd.
   H is stored in the authors' reversed order. All arrays are zero-based. -/
namespace Sidon

structure Data where
  n : Nat
  k : Nat
  pd : Nat
  xd : Nat
  yd : Nat
  p : Nat → Nat
  x : Nat → Nat → Nat
  y : Nat → Nat → Nat

def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m+1 => sumN m f + f m

namespace Data

def cross (d : Data) (j : Nat) : Nat :=
  sumN d.k fun i => d.p i * sumN d.n (fun l => d.x i l * d.y i (j+l))

def mass (d : Data) : Nat := d.pd * d.xd * d.yd

def energyY (d : Data) : Nat :=
  sumN d.k fun i => d.p i * sumN (3*d.n) (fun l => (d.y i l)^2)

def energyX (d : Data) : Nat :=
  sumN d.k fun i => d.p i * sumN d.n (fun l => (d.x i l)^2)

/-- A = α / υ = an / ad. -/
def ad (d : Data) : Nat := d.pd * d.yd^2 * d.n
def an (d : Data) : Nat := d.energyY - 2*d.ad

/-- B = υ β = bn / bd. -/
def bd (d : Data) : Nat := d.pd * d.xd^2
def bn (d : Data) : Nat := d.n * d.energyX

structure Valid (d : Data) : Prop where
  npos : 0 < d.n
  kpos : 0 < d.k
  pdpos : 0 < d.pd
  xdpos : 0 < d.xd
  ydpos : 0 < d.yd
  psum : sumN d.k d.p = d.pd
  xsum : ∀ i < d.k, sumN d.n (d.x i) = d.xd
  middle : ∀ i < d.k, ∀ l < d.n, d.y i (d.n+l) = d.yd
  knots : ∀ j ≤ 2*d.n, d.mass ≤ d.cross j
  ypos : 2*d.ad < d.energyY
  xpos : 0 < d.energyX

end Data
end Sidon
