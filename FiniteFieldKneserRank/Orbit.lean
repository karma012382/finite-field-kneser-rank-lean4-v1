import Init
namespace FiniteFieldKneserRank.Orbit
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

-- Upper triangular edge encoding on vertices 1,...,5.
def edge (m i j : Nat) : Nat :=
  if i == j || i == 0 || j == 0 then 0 else
    let u := max i j
    let v := min i j
    (m >>> ((u-1)*(u-2)/2+v-1)) % 2

def reps := (List.range 512).filter fun m =>
  (List.range 5).all fun i =>
    ((List.range 5).foldl (fun d j => d + edge m (i+1) (j+1)) 0) == 2

def entry (m i j : Nat) : Nat :=
  if i == j then 0 else if i == 0 || j == 0 then 1 else 2 - edge m i j

def digit (x i : Nat) := (x / 3^i) % 3
def right (m x j : Nat) :=
  ((List.range 6).foldl (fun s i => s + entry m i j * digit x i) 0) % 3
def support (m x : Nat) :=
  (List.range 6).foldl (fun s i =>
    s + (if digit x i == 0 then 0 else 1 <<< i) +
      (if right m x i == 0 then 0 else 64 <<< i)) 0
def seed (m : Nat) :=
  (List.range 729).foldl (fun s x =>
    let w := support m x
    if ((List.range 12).foldl (fun c j => c + (w >>> j) % 2) 0) == 6
    then s ||| (1 <<< w) else s) 0
def seeds := reps.map seed
theorem cycleCheck : reps = [236,242,348,369,410,425] := by decide +kernel

def allBits : Nat := (1 <<< 4096) - 1
def highBit (i : Nat) : Nat :=
  let s := 64 <<< i
  (allBits / ((1 <<< s) + 1)) <<< s

def swap (i j x : Nat) : Nat :=
  let lo := (highBit i) &&& (allBits ^^^ highBit j)
  let gap := (64 <<< j) - (64 <<< i)
  let dif := (x ^^^ (x >>> gap)) &&& lo
  x ^^^ dif ^^^ (dif <<< gap)

def orbit (i : Nat) (xs : List Nat) : List Nat :=
  ((List.range (6-i)).flatMap fun t => xs.map (swap i (i+t)))

def family : List Nat := (List.range 5).foldl (fun xs i => orbit i xs) seeds
def keep : List Nat := family.filter fun x => (x &&& seeds.headD 0) == 0
def pairwise : Bool := keep.all fun x => keep.all fun y => (x &&& y) != 0
theorem certificate : keep.length = 120 ∧ pairwise = true := by decide +kernel
end FiniteFieldKneserRank.Orbit
