import Harness.Proofs.SpecSupport.Platform.StackFloor
import Harness.Proofs.NicSysBar
import Harness.Proofs.NicSysFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

abbrev B := BitVec 32
abbrev H := BitVec 16
abbrev Byte := BitVec 8
abbrev online : Word := 0x62a9d8
abbrev txHead : Word := 0x62a9e4
abbrev txTail : Word := 0x62a9e6
abbrev rxHead : Word := 0x62a9e8
abbrev rxTail : Word := 0x62a9ea
abbrev dmaBase : Word := 0x1600000
def Pool (a : Word) (n : Nat) :=
  (0x20d210 ≤ a.toNat ∧ a.toNat + n ≤ 0x210b10) ∨
  (0x62a9d8 ≤ a.toNat ∧ a.toNat + n ≤ 0x62a9ec) ∨
  (stackFloor ≤ a.toNat ∧ a.toNat + n ≤ 0x1630000)
def DriverPC (p : Word) := (0x209490 ≤ p.toNat ∧ p.toNat < 0x2095d1) ∨
  (0x209690 ≤ p.toNat ∧ p.toNat < 0x20989e)
def Room (sp : Word) := stackFloor + 0x60 ≤ sp.toNat ∧ sp.toNat + 8 ≤ 0x1600000

structure Runtime (r : KernelRun) (root : Word) : Prop where
  live : ∀ {k p}, Reached r k root p → DriverPC p → ∀ a n, Pool a n → Backed (M r k) a n
  txMap : ∀ {k}, Reached r k root 0x20959b → BarMap r k 0xa8001040
  rxMap : ∀ {k}, Reached r k root 0x20988d → BarMap r k 0xa8001044

theorem Room.off (room : Room sp) (n : Nat) (limit : n ≤ 96) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have stackMin := stackFloor_min
  have low := room.1
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem Runtime.wr (env : Runtime r root) (h : Reached r k root p)
    (pc : DriverPC p) (a : Word) (n : Nat) (pool : Pool a n) : Writable (M r k) a n := by
  have stackMax := stackFloor_max
  have rd := env.live h pc a n pool
  refine ⟨rd,?_⟩
  intro i hi ht
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 i).toNat := ht.1
  rw [rd.addr hi] at lo
  unfold Pool at pool; omega

theorem Runtime.cell (env : Runtime r root) (h : Reached r k root p)
    (pc : DriverPC p) (a : Word) (lo : stackFloor ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1600000) :
    Cell (M r k) a := ⟨Nat.le_trans stackFloor_min lo,hi,(env.live h pc a 8 (.inr (.inr ⟨lo,by omega⟩))).live⟩

theorem loadByte (r : KernelRun) (k : Nat) (a : Word) : D r k a 8 = (D r k a 16).setWidth 8 := by
  have h := X86Proofs.Refine.extractLsb'_memLoad (M r k) a (n := 16) 0 8 (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0 / 8) = a from BitVec.add_zero _] at h
  unfold D
  rw [←h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat]

theorem mergeByte (v : Byte) (x : Word) : (mergeGPR 8 v x).setWidth 8 = v := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) v x (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

theorem narrow (v : BitVec n) {i : Nat} (hi : i ≤ 64) :
    (v.setWidth 64).setWidth i = v.setWidth i := BitVec.setWidth_setWidth (by omega)

theorem negZ {s : Cpu} {b : Bool} (h : cc s 4 = b) : cc s 5 = !b := by
  rw [←h,cc,cc,condHolds_5,condHolds_4]

def boolWord (b : Bool) : Word := if b then 1 else 0
theorem setWord (b : Bool) : mergeGPR 8 (if b then 1 else 0) 0 = boolWord b := by
  cases b <;> rfl

def slotOffset (b : Byte) : Word := ((b.setWidth 32) <<< 4).setWidth 64
theorem slotBound (b : Byte) : (slotOffset b).toNat + 16 ≤ 4096 := by
  unfold slotOffset
  simp only [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

def bump (x : H) : H := x+1
theorem inc16 (x : H) : (x.setWidth 32 + 1).setWidth 16 = bump x := by
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq]; rfl

def Scratch (sp x : Word) := StackPart sp x
def Driver (x : Word) := 0x62a9d8 ≤ x.toNat ∧ x.toNat < 0x62a9ec
def Budget (x : Word) := 0x62a988 ≤ x.toNat ∧ x.toNat < 0x62a998
def Dma (x : Word) := 0x1600000 ≤ x.toNat ∧ x.toNat < 0x1630000
def Mmio (x : Word) := 0xa8000000 ≤ x.toNat ∧ x.toNat < 0xa8002000
def UserByte (x : Word) := 2^32 ≤ x.toNat
def All (sp x : Word) := StackPart sp x ∨ Driver x ∨ Budget x ∨ Dma x ∨ Mmio x ∨ UserByte x
theorem allConfinement (o : Ordinary r) (h : Trace r k l (All sp)) : Confinement r k l := by
  apply h.confinement o
  intro x hx
  unfold Tables at hx
  unfold All StackPart Driver Budget Dma Mmio UserByte
  omega

theorem scratchQuiet (o : Ordinary r) (room : Room sp) (h : Trace r k l (StackPart sp)) :
    Quiet r k l := h.quiet o fun _ hx => .inl (by have := hx.2; have := room.2; omega)

end JobChannel.HTTPS.Agent.Low.NicSys
