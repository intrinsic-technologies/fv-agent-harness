import Kernel.Spec.Guarantees.ProcessView.Rings
import Kernel.Spec.Guarantees.ProcessView.Steps

/-! A pipe count can change away from the next user boundary of the issuing process, and a retry
may run under a different page-table root. -/
set_option autoImplicit false
namespace Kernel.Spec.Guarantees.ProcessView
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.PageTable

def descriptor (x : PlatformState) (i : Slot) (fd : Fin 32) (o : Fin 128) : Prop :=
  (ramReadU16 x.cpu.external (Transport.fdAddr link i fd)).toNat = o.val + 1 ∧
    ramReadU32 x.cpu.external (Transport.openFileAddr link o.val) ≠ 0

/-- A descriptor can be duplicated. -/
def Endpoint (s : TraceStates) (i : Slot) (j : Nat) (p : Rings.Pipe) (write : Bool) : Prop :=
  let m := (s j).cpu.external
  Transport.bootPipe link s j p.val ∧
    ∃ (fd : Fin 32) (o : Fin 128), fd.val = (s j).cpu.GPR[7].toNat ∧ descriptor (s j) i fd o ∧
      let addr := Transport.openFileAddr link o.val
      ramReadU32 m (addr + 4) = (if write then 4 else 3) ∧
      (ramReadU32 m (addr + 8)).toNat = p.val

def scalar (write : Bool) : Nat := if write then 1 else 0

/-- The copy precedes the count store, even for a parked read. -/
def Copied (s : TraceStates) (i : Slot) (j t : Nat) (p : Rings.Pipe)
    (write : Bool) (data : List UInt8) : Prop :=
  let cap := min (s j).cpu.GPR[2].toNat Rings.capacity
  let va := (s j).cpu.GPR[6].toNat
  if write then data.length = cap ∧ BytesAt (s j) i va data
  else data.length = min cap (Rings.count s t p) ∧ BytesAt (s t) i va data

/-- Tick `t` is absolute; only the ring observation's clock starts at zero. -/
def Commit (s : TraceStates) (k t : Nat) (p : Rings.Pipe)
    (write : Bool) (data : List UInt8) : Prop :=
  k ≤ t ∧ Rings.Transfer s k (t-k) p write data

structure Issuer (a : KernelArtifact) (s : TraceStates) (k t : Nat) (p : Rings.Pipe)
    (write : Bool) (data : List UInt8) (i : Slot) (j : Nat) : Prop where
  order : k ≤ j ∧ j < t
  call : Call a s i j
  endpoint : Endpoint s i j p write
  waiting : Away s i j (t+1)
  identity : pid s t i = pid s j i
  operation : (nr s j = scalar write ∧ Copied s i j t p write data) ∨
    nr s j = scalar write + 2

abbrev Attribution := Nat → Slot × Nat

/-- Calls may overlap even when both buffers contain the same bytes. -/
structure PipeHistory (who : Attribution) (a : KernelArtifact) (s : TraceStates) (k stop : Nat) : Prop where
  origin : ∀ t < stop, ∀ p write data, Commit s k t p write data →
    Issuer a s k t p write data (who t).1 (who t).2
  once : ∀ t < stop, ∀ u < stop, ∀ p w xs ys i j,
    Commit s k t p w xs → Commit s k u p w ys →
    who t = (i,j) → who u = (i,j) →
    nr s j = scalar w → t = u

/-- The kernel checks every page of a copy before changing the destination. -/
def Accessible (x : PlatformState) (i : Slot) (va len : Nat) (store : Bool) : Prop :=
  ∀ d < len, ∃ w p, userByteAddress x.cpu.external i (va+d) w p ∧ (store = true → w = true)

/-- A zero-byte read can be EOF. The last writer (or reader, for EPIPE) may close while the
caller is parked. -/
def NoTransfer (s : TraceStates) (i : Slot) (j l : Nat) (p : Rings.Pipe) (write : Bool) : Prop :=
  let v := (s l).cpu.GPR[0]
  let cap := min (s j).cpu.GPR[2].toNat Rings.capacity
  (v = 0 ∧ (cap = 0 ∨ (write = false ∧ ∃ t, j < t ∧ t < l ∧
    Rings.count s t p = 0 ∧ ramReadU32 (s t).cpu.external (Rings.base p + 8) = 0))) ∨
  (v = 0xfffffffffffffff2 ∧ ∃ t, j < t ∧ t < l ∧
    ¬ Accessible (s j) i (s j).cpu.GPR[6].toNat (if write then cap else min cap (Rings.count s t p)) (!write)) ∨
  (write = true ∧ v = 0xffffffffffffffe0 ∧ ∃ t, j < t ∧ t < l ∧
    ramReadU32 (s t).cpu.external (Rings.base p + 4) = 0)

def PipeResult (who : Attribution) (a : KernelArtifact) (s : TraceStates) (k : Nat) (i : Slot)
    (j l : Nat) (p : Rings.Pipe) (write : Bool) : Prop :=
  let v := (s l).cpu.GPR[0]
  let va := (s j).cpu.GPR[6].toNat
  NoTransfer s i j l p write ∧
    Unchanged i (s j) (s l) ∧
    (∀ t < l, ∀ xs, Commit s k t p write xs → who t ≠ (i,j)) ∨
  ∃ t < l, ∃ xs, Commit s k t p write xs ∧ who t = (i,j) ∧ Issuer a s k t p write xs i j ∧
    Copied s i j t p write xs ∧ v.toNat = xs.length ∧
    Frame i (s j) (s l) (Buffer (s j) i va (if write then 0 else xs.length)) ∧
    (write = false → BytesAt (s l) i va xs)

/-- `0x2074f0` is the `RDTSC`; the sample is where it retires, after any interruptions there. -/
def Timestamp (e : PlatformEnv) (s : TraceStates) (t : Nat) : Prop :=
  (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x2074f0 ∧
    (s (t+1)).cpu.RIP = 0x2074f2 ∧
    (s (t+1)).cpu.GPR[0] = ((e.clock.sample t).extractLsb' 0 32).setWidth 64 ∧
    (s (t+1)).cpu.GPR[2] = ((e.clock.sample t).extractLsb' 32 32).setWidth 64

def clockByte (e : PlatformEnv) (boot now : Nat) (id : Word) (j : Nat) : UInt8 :=
  let ns := (e.clock.sample now - e.clock.sample boot).toNat * 1000 / 2900
  let sec := ns / 1000000000 + if id = 0 then e.bootEpochSec.toBitVec.toNat else 0
  if j < 8 then ⟨(BitVec.ofNat 64 sec).extractLsb' (8*j) 8⟩
  else ⟨(BitVec.ofNat 64 (ns % 1000000000)).extractLsb' (8*(j-8)) 8⟩

def ClockResult (e : PlatformEnv) (s : TraceStates) (i : Slot) (k j l : Nat) : Prop :=
  let v := (s l).cpu.GPR[0]
  let id := (s j).cpu.GPR[7]
  let ptr := (s j).cpu.GPR[6].toNat
  ((1 < id.toNat ∧ v = 0xffffffffffffffea ∨
    id.toNat ≤ 1 ∧ v = 0xfffffffffffffff2 ∧ ¬ Accessible (s j) i ptr 16 true) ∧
    Unchanged i (s j) (s l)) ∨
  (id.toNat ≤ 1 ∧ v = 0 ∧ Frame i (s j) (s l) (Buffer (s j) i ptr 16) ∧
    ∃ boot < k, ∃ now, j < now ∧ now < l ∧
    Timestamp e s boot ∧ Timestamp e s now ∧
    ramReadU64 (s j).cpu.external 0x629968 = e.clock.sample boot ∧
    ∀ d < 16, ∃ p, userByteAddress (s l).cpu.external i (ptr+d) true p ∧
      PhysicalMemory.read (s l).cpu.external p = some (clockByte e boot now id d))

/-- A child may later occupy the slot. -/
def Exit (s : TraceStates) (i : Slot) (j stop : Nat) : Prop :=
  ∀ t, j < t → t ≤ stop → User s t i → pid s t i ≠ pid s j i

end Kernel.Spec.Guarantees.ProcessView
