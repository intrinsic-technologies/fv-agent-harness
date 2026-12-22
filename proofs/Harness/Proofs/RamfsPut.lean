import Harness.Proofs.FdConfinement
import Harness.Proofs.SchedOps
import X86Proofs.Instructions.Rol.Generated.Cl.Triple
import X86Proofs.Instructions.And.Generated.MR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep cmpMem64Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b203270 : Slice 0x203270 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b203271 : Slice 0x203271 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b203274 : Slice 0x203274 [0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b203276 : Slice 0x203276 [0x48, 0x69, 0xc0, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20327d : Slice 0x20327d [0x31, 0xd2] := by constructor; decide; decide; kernel_rfl
private theorem b20327f : Slice 0x20327f [0xeb, 0x1b] := by constructor; decide; decide; kernel_rfl
private theorem b203290 : Slice 0x203290 [0x48, 0xff, 0xc2] := by constructor; decide; decide; kernel_rfl
private theorem b203293 : Slice 0x203293 [0x48, 0x81, 0xfa, 0x00, 0x08, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20329a : Slice 0x20329a [0x74, 0x2f] := by constructor; decide; decide; kernel_rfl
private theorem b20329c : Slice 0x20329c [0x8b, 0x8c, 0x90, 0x48, 0x2b, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032a3 : Slice 0x2032a3 [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2032a5 : Slice 0x2032a5 [0x74, 0xe9] := by constructor; decide; decide; kernel_rfl
private theorem b2032a7 : Slice 0x2032a7 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2032a9 : Slice 0x2032a9 [0x48, 0xc7, 0xc6, 0xfe, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b2032b0 : Slice 0x2032b0 [0x48, 0xd3, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b2032b3 : Slice 0x2032b3 [0xc1, 0xe9, 0x06] := by constructor; decide; decide; kernel_rfl
private theorem b2032b6 : Slice 0x2032b6 [0x48, 0x21, 0x34, 0xcd, 0x00, 0x93, 0x42, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032be : Slice 0x2032be [0xc7, 0x84, 0x90, 0x48, 0x2b, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032c9 : Slice 0x2032c9 [0xeb, 0xc5] := by constructor; decide; decide; kernel_rfl
private theorem b2032cb : Slice 0x2032cb [0x48, 0xc7, 0x80, 0xe8, 0x2a, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032d6 : Slice 0x2032d6 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2032d7 : Slice 0x2032d7 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem b2032e0 : Slice 0x2032e0 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b2032e1 : Slice 0x2032e1 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b2032e4 : Slice 0x2032e4 [0x85, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b2032e6 : Slice 0x2032e6 [0x74, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b2032e8 : Slice 0x2032e8 [0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b2032ea : Slice 0x2032ea [0x48, 0x69, 0xc0, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032f1 : Slice 0x2032f1 [0x48, 0x8d, 0x90, 0xe0, 0x2a, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032f8 : Slice 0x2032f8 [0x48, 0x83, 0x3a, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2032fc : Slice 0x2032fc [0x74, 0x09] := by constructor; decide; decide; kernel_rfl
private theorem b2032fe : Slice 0x2032fe [0x83, 0xb8, 0xfc, 0x2a, 0x22, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203305 : Slice 0x203305 [0x74, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b203307 : Slice 0x203307 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b203308 : Slice 0x203308 [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b203309 : Slice 0x203309 [0x83, 0xb8, 0x00, 0x2b, 0x22, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203310 : Slice 0x203310 [0x75, 0xf5] := by constructor; decide; decide; kernel_rfl
private theorem b203312 : Slice 0x203312 [0x31, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b203314 : Slice 0x203314 [0xeb, 0x16] := by constructor; decide; decide; kernel_rfl
private theorem b203320 : Slice 0x203320 [0x48, 0xff, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b203323 : Slice 0x203323 [0x48, 0x81, 0xfe, 0x00, 0x08, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20332a : Slice 0x20332a [0x74, 0x2f] := by constructor; decide; decide; kernel_rfl
private theorem b20332c : Slice 0x20332c [0x8b, 0x8c, 0xb0, 0x48, 0x2b, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203333 : Slice 0x203333 [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b203335 : Slice 0x203335 [0x74, 0xe9] := by constructor; decide; decide; kernel_rfl
private theorem b203337 : Slice 0x203337 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b203339 : Slice 0x203339 [0x48, 0xc7, 0xc7, 0xfe, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b203340 : Slice 0x203340 [0x48, 0xd3, 0xc7] := by constructor; decide; decide; kernel_rfl
private theorem b203343 : Slice 0x203343 [0xc1, 0xe9, 0x06] := by constructor; decide; decide; kernel_rfl
private theorem b203346 : Slice 0x203346 [0x48, 0x21, 0x3c, 0xcd, 0x00, 0x93, 0x42, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20334e : Slice 0x20334e [0xc7, 0x84, 0xb0, 0x48, 0x2b, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203359 : Slice 0x203359 [0xeb, 0xc5] := by constructor; decide; decide; kernel_rfl
private theorem b20335b : Slice 0x20335b [0x48, 0xc7, 0x80, 0xe8, 0x2a, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203366 : Slice 0x203366 [0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20336d : Slice 0x20336d [0xc7, 0x80, 0xf0, 0x2a, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b203377 : Slice 0x203377 [0xc6, 0x80, 0x08, 0x2b, 0x22, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20337e : Slice 0x20337e [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b20337f : Slice 0x20337f [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem b2021e0 : Slice 0x2021e0 [0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b2021e2 : Slice 0x2021e2 [0x48, 0x8d, 0x04, 0x40] := by constructor; decide; decide; kernel_rfl
private theorem b2021e6 : Slice 0x2021e6 [0x8b, 0x0c, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021ed : Slice 0x2021ed [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021ef : Slice 0x2021ef [0x74, 0x0e] := by constructor; decide; decide; kernel_rfl
private theorem b2021f1 : Slice 0x2021f1 [0x48, 0x8d, 0x14, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021f9 : Slice 0x2021f9 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021fb : Slice 0x2021fb [0x89, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b2021fd : Slice 0x2021fd [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b2021ff : Slice 0x2021ff [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202200 : Slice 0x202200 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202201 : Slice 0x202201 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202204 : Slice 0x202204 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202205 : Slice 0x202205 [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b202206 : Slice 0x202206 [0x48, 0x8d, 0x1c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20220e : Slice 0x20220e [0x8b, 0x0c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202215 : Slice 0x202215 [0x8d, 0x51, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202218 : Slice 0x202218 [0x83, 0xfa, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b20221b : Slice 0x20221b [0x72, 0x3e] := by constructor; decide; decide; kernel_rfl
private theorem b20221d : Slice 0x20221d [0x83, 0xf9, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b202220 : Slice 0x202220 [0x74, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b202222 : Slice 0x202222 [0x83, 0xf9, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b202225 : Slice 0x202225 [0x0f, 0x85, 0x82, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20222b : Slice 0x20222b [0x8b, 0x04, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202232 : Slice 0x202232 [0x48, 0x69, 0xc0, 0x18, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202239 : Slice 0x202239 [0x8b, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20223f : Slice 0x20223f [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202241 : Slice 0x202241 [0x89, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202247 : Slice 0x202247 [0x0b, 0x88, 0x64, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20224d : Slice 0x20224d [0x75, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b20224f : Slice 0x20224f [0xc7, 0x80, 0x60, 0x29, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202259 : Slice 0x202259 [0xeb, 0x47] := by constructor; decide; decide; kernel_rfl
private theorem b20225b : Slice 0x20225b [0x8b, 0x3c, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202262 : Slice 0x202262 [0x48, 0x69, 0xc7, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202269 : Slice 0x202269 [0xff, 0x88, 0x00, 0x2b, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20226f : Slice 0x20226f [0xe8, 0x6c, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202274 : Slice 0x202274 [0xeb, 0x37] := by constructor; decide; decide; kernel_rfl
private theorem b202276 : Slice 0x202276 [0x8b, 0x04, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20227d : Slice 0x20227d [0x48, 0x69, 0xc0, 0x18, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202284 : Slice 0x202284 [0xff, 0x88, 0x64, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20228a : Slice 0x20228a [0x75, 0x21] := by constructor; decide; decide; kernel_rfl
private theorem b20228c : Slice 0x20228c [0x83, 0xb8, 0x68, 0x29, 0x21, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202293 : Slice 0x202293 [0x75, 0x18] := by constructor; decide; decide; kernel_rfl
private theorem b202295 : Slice 0x202295 [0x48, 0x8d, 0x88, 0x60, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20229c : Slice 0x20229c [0xc7, 0x01, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022a2 : Slice 0x2022a2 [0x48, 0xc7, 0x80, 0x6c, 0x29, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022ad : Slice 0x2022ad [0xc7, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022b3 : Slice 0x2022b3 [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b2022b7 : Slice 0x2022b7 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b2022b8 : Slice 0x2022b8 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2022b9 : Slice 0x2022b9 [0xc3] := by constructor; decide; decide; kernel_rfl

open Sched (M D R)
open Dispatch (lowStoreFlow)
open Trap (mov64Imm32Step)
variable {a p q : Word} {m : Ram} {n : Nat}

def inoField (i : Fin 256) (off : Nat) := num (0x222ae0 + 8296 * i.val + off)
def inoBlock (i : Fin 256) (j : Nat) := inoField i (104 + 4*j)
def bitmapWord (j : Nat) := num (0x429300 + 8*j)
def blockMask (v : BitVec 32) : Word :=
  (0xfffffffffffffffe#64).rotateLeft ((v.toNat - 1) % 64)

def RamLive (m : Ram) := ∀ x : Word, 0x222ae0 ≤ x.toNat → x.toNat < 0x629300 → (m[x]?).isSome
def BlockBounds (m : Ram) (i : Fin 256) :=
  ∀ j < 2048, (memLoad m (inoBlock i j) 32).toNat ≤ 0x1000000
def BitmapBytes (x : Word) := 0x429300 ≤ x.toNat ∧ x.toNat < 0x629300
def InodeBytes (i : Fin 256) (x : Word) :=
  0x222ae0 + 8296*i.val ≤ x.toNat ∧ x.toNat < 0x222ae0 + 8296*(i.val+1)
def InodeWrites (i : Fin 256) (x : Word) := InodeBytes i x ∨ BitmapBytes x
def PutWrites (sp : Word) (i : Fin 256) (x : Word) := StackPart sp x ∨ InodeWrites i x

theorem RamLive.flow (live : RamLive (M r k)) (fl : Flow r k l P) : RamLive (M r l) :=
  fun x lo hi => fl.live x (.inl (by omega)) (live x lo hi)

theorem RamLive.wr (live : RamLive m) (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x629300) : Writable m a n := by
  refine ⟨⟨by omega, Nat.le_trans hi (by decide), ?_⟩, ?_⟩
  · intro j hj
    have := small_add (a := a) (i := j) (by omega)
    exact live _ (by omega) (by omega)
  · intro j hj hit
    have low := Nat.le_trans (show 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat by decide) hit.1
    have := small_add (a := a) (i := j) (by omega)
    omega

variable {i : Fin 256} {j : Nat}

theorem inoNat (i : Fin 256) {off : Nat} (h : off ≤ 8296) :
    (inoField i off).toNat = 0x222ae0 + 8296*i.val + off := by
  unfold inoField num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem blockNat (i : Fin 256) {j : Nat} (h : j < 2048) :
    (inoBlock i j).toNat = 0x222b48 + 8296*i.val + 4*j := by
  unfold inoBlock
  rw [inoNat i (by omega)]
  omega

theorem bitmapNat (h : j < 0x40000) :
    (bitmapWord j).toNat = 0x429300 + 8*j := by
  unfold bitmapWord num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem inoScale (i : Fin 256) :
    BitVec.ofInt 64 ((num i.val).toInt * ((0x2068#32).signExtend 64).toInt) = num (8296*i.val) := by
  have hi : (num i.val).toInt = (i.val : Int) := by
    unfold num
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]
  rw [hi, show ((0x2068#32).signExtend 64).toInt = 8296 from rfl,
    show (i.val : Int) * 8296 = ((8296 * i.val : Nat) : Int) by omega, BitVec.ofInt_natCast]
  rfl

theorem inoDisp (i : Fin 256) (off : Nat) :
    num (8296*i.val) + num (0x222ae0 + off) = inoField i off := by
  unfold inoField num
  rw [←BitVec.ofNat_add]
  congr 1
  omega

private theorem blockDisp (i : Fin 256) (j : Nat) :
    num (8296*i.val) + (num j <<< 2) + 0x222b48 = inoBlock i j := by
  unfold inoBlock inoField num
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl,
    ←BitVec.ofNat_mul, show (0x222b48 : Word) = BitVec.ofNat 64 0x222b48 from rfl,
    ←BitVec.ofNat_add, ←BitVec.ofNat_add]
  congr 1
  omega

private theorem bitmapDisp {v : BitVec 32} (ne : v ≠ 0) :
    (((v - 1) >>> 6).setWidth 64 <<< 3) + 0x429300 = bitmapWord ((v.toNat-1)/64) ∧
    (0xfffffffffffffffe#64).rotateLeft (shiftCount 64 (((v-1).setWidth 64).setWidth 8)) = blockMask v := by
  have nz : v.toNat ≠ 0 := fun h => ne (BitVec.eq_of_toNat_eq h)
  have h1 : (v-1).toNat = v.toNat-1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    change 1 ≤ v.toNat; omega))
  constructor
  · have e : ((v-1) >>> 6).setWidth 64 = BitVec.ofNat 64 ((v.toNat-1)/64) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
    rw [e, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,
      ←BitVec.ofNat_mul, show (0x429300 : Word) = BitVec.ofNat 64 0x429300 from rfl,
      ←BitVec.ofNat_add]
    unfold bitmapWord num
    congr 1
    omega
  · unfold blockMask
    congr 1
    simp only [shiftCount, ite_true, BitVec.toNat_setWidth, h1]
    omega

theorem inodeWrites_ramfs {x : Word} (h : InodeWrites i x) : RamfsBytes x := by
  unfold InodeWrites InodeBytes BitmapBytes at h
  unfold RamfsBytes
  omega

theorem putWrites_offTables {x : Word} (hx : x.toNat < 0x222ae0) :
    ¬ PutWrites sp i x := by
  rintro (h|h)
  · have := h.1; omega
  · have := (inodeWrites_ramfs h).1; omega

private theorem rotateStep (o : Ordinary r) (h : Reached r k root p) (modrm : UInt8)
    (hm : modrmMod modrm = 3) (hr : modrmReg modrm = 0)
    (part : Slice p [0x48,0xd3,modrm]) :
    let d := gprNumber 0 0 (modrmRm modrm)
    Changed r k root (p+3) d ((R r k d).rotateLeft (shiftCount 64 ((R r k 1).setWidth 8))) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p+3)
    (rol_r64_cl_effect_step p 0x48 modrm (by decide) hm hr)
    (rol_r64_cl_effect_exact p 0x48 modrm (by decide) hm hr) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

private theorem shiftStep (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0xc1,0xe9,6]) :
    Changed r k root (p+3) 1 (((lo (stage r k) 1) >>> 6).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step, e⟩ := plain h (p+3)
    (shr_r32_imm8_effect_step p 0xe9 6 rfl rfl)
    (shr_r32_imm8_effect_exact p 0xe9 6 rfl rfl) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl

private theorem bitmapAndStep (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (part : Slice p [0x48,0x21,(AddrMode.abs (some 1) 3 0x429300).modrm src,0xcd,0,0x93,0x42,0])
    (eq : (R r k 1 <<< 3) + 0x429300 = a)
    (wr : Writable (M r k) a 8) (hi : a.toNat+8 ≤ 0x629300)
    (mask : ∀ x, RangeMask a 8 x → BitmapBytes x) :
    Reached r (k+1) root (p+8) ∧
    (∀ d, R r (k+1) d = R r k d) ∧
    Flow r k (k+1) BitmapBytes ∧ Flow r k (k+1) (RangeMask a 8) ∧
    D r (k+1) a 64 = D r k a 64 &&& R r k (gprNumber 0 0 src) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  let am := AddrMode.abs (some 1) 3 0x429300
  have addr : am.addr (stage r k) (p+8) = a := eq
  rw [←addr] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p+8)) 8 := by
    rw [stage_ram]; exact wr
  have load : memLoad (stage r k).external (am.addr (stage r k) (p+8)) 64 =
      D r k (am.addr (stage r k) (p+8)) 64 := by
    rw [Backed.load (n := 64) wr'.toBacked, stage_ram]
  obtain ⟨_,step⟩ := store h (p+8) (D r k (am.addr (stage r k) (p+8)) 64 &&& R r k (gprNumber 0 0 src)) wr'
    (and_m64_r64_effect_step_data p 0x48 (by decide) src am (by decide) rfl rfl)
    (and_m64_r64_effect_exact_data p 0x48 (by decide) src am (by decide) rfl rfl)
    ⟨h.pc, wr'.valid root, wr'.toBacked⟩ part
    ((Lift.applyWrites_mem_external (stage r k) (am.addr (stage r k) (p+8))
      (memLoad (stage r k).external (am.addr (stage r k) (p+8)) 64 &&& R r k (gprNumber 0 0 src))).trans
      (by rw [load])) rfl (fun j => by rw [andMREffect_components]; simp)
  obtain ⟨dest,regs,fl,after⟩ := lowStoreFlow (P := RangeMask (am.addr (stage r k) (p+8)) 8) o h.covered step (by omega) (by
    intro j hj
    unfold RangeMask
    rw [small_add (by omega)]
    omega)
  exact ⟨dest,regs,fl.allow mask,fl,memLoad_after_store_self after (by omega) (by decide) (by decide)⟩

def ClearedAt (r : KernelRun) (k l : Nat) (v : BitVec 32) : Prop :=
  v ≠ 0 → ∃ t, k ≤ t ∧ t < l ∧
    D r (t+1) (bitmapWord ((v.toNat-1)/64)) 64 =
    D r t (bitmapWord ((v.toNat-1)/64)) 64 &&& blockMask v

def clearWord (b : Nat) (old : Word) (v : BitVec 32) : Word :=
  if v ≠ 0 ∧ (v.toNat-1)/64 = b then old &&& blockMask v else old

private def CellBitmap (r : KernelRun) (k l : Nat) (v : BitVec 32) :=
  ∀ b < 0x40000, D r l (bitmapWord b) 64 = clearWord b (D r k (bitmapWord b) 64) v

private theorem cellEmpty {v : BitVec 32} (st : Still r k l) (z : v = 0) :
    CellBitmap r k l v := by
  intro b hb
  have := bitmapNat hb
  refine (stillMemLoadEq st _ _ (by omega)).trans ?_
  simp [clearWord,z,D,M]

private theorem cellUpdate {u w : Nat} {v : BitVec 32} (nz : v ≠ 0)
    (bound : v.toNat ≤ 0x1000000) (hj : j < 2048)
    (pre : Still r k u)
    (fl : Flow r u w (RangeMask (bitmapWord ((v.toNat-1)/64)) 8))
    (write : D r w (bitmapWord ((v.toNat-1)/64)) 64 =
      D r u (bitmapWord ((v.toNat-1)/64)) 64 &&& blockMask v)
    (post : Flow r w l (RangeMask (inoBlock i j) 4)) : CellBitmap r k l v := by
  intro b hb
  have := bitmapNat hb
  have := bitmapNat (j := (v.toNat-1)/64) (by omega)
  have := blockNat i hj
  have postEq : D r l (bitmapWord b) 64 = D r w (bitmapWord b) 64 :=
    flowMemLoadEq post _ _ (by omega) (by
      intro a ha; unfold RangeMask; rw [small_add (by omega)]; omega)
  have preEq : D r u (bitmapWord b) 64 = D r k (bitmapWord b) 64 :=
    stillMemLoadEq pre _ _ (by omega)
  rw [postEq,←preEq]
  unfold clearWord
  by_cases eq : (v.toNat-1)/64 = b
  · rw [ite_eq_left ⟨nz,eq⟩,←eq,write]
  · rw [ite_eq_right (fun h => eq h.2)]
    apply flowMemLoadEq fl _ _ (by omega)
    intro a ha; unfold RangeMask; rw [small_add (by omega)]; omega

private theorem CellBitmap.still {u : Nat} {v : BitVec 32} (f : CellBitmap r k l v)
    (st : Still r l u) : CellBitmap r k u v := by
  intro b hb
  have := bitmapNat hb
  exact (stillMemLoadEq st _ _ (by omega)).trans (f b hb)

private structure CellDone (r : KernelRun) (k l : Nat) (i : Fin 256) (j : Nat) : Prop where
  flow : Flow r k l (fun x => BitmapBytes x ∨ RangeMask (inoBlock i j) 4 x)
  clear : D r l (inoBlock i j) 32 = 0
  released : ClearedAt r k l (D r k (inoBlock i j) 32)
  bitmap : CellBitmap r k l (D r k (inoBlock i j) 32)

set_option maxHeartbeats 6400000 in
private theorem truncCell (o : Ordinary r) (h : Reached r k root 0x20329c)
    (ax : R r k 0 = num (8296*i.val)) (ix : R r k 2 = num j) (hj : j < 2048)
    (live : RamLive (M r k)) (bound : (D r k (inoBlock i j) 32).toNat ≤ 0x1000000) :
    ∃ l, Reached r l root 0x203290 ∧
      (∀ z, z ≠ 1 → z ≠ 6 → R r l z = R r k z) ∧ CellDone r k l i j := by
  have bn := blockNat i hj
  have wr := live.wr (a := inoBlock i j) (n := 4) (by omega) (by omega)
  have e : (AddrMode.sib 0 (some 2) 2 (.d32 0x222b48)).addr (stage r k) 0x2032a3 = inoBlock i j := by
    change R r k 0 + (R r k 2 <<< 2) + 0x222b48 = _
    erw [ax, ix, blockDisp]
  have u := load32LowStep o h 1 (.sib 0 (some 2) 2 (.d32 0x222b48))
    (by decide) rfl rfl b20329c e wr.toBacked
  let v := D r k (inoBlock i j) 32
  have cx : lo (stage r (k+1)) 1 = v := by
    unfold lo
    erw [u.val, num_word_eq_memLoad32, lo_of_setWidth64]
  obtain ⟨b,f⟩ := test32SelfStep o u.dest 0xc9 rfl rfl b2032a3
  change cc (stage r (k+2)) 4 = decide (lo (stage r (k+1)) 1 = 0) at f
  rw [cx] at f
  have c := cond8 o b.dest 4 0xe9 _ f b2032a5 (by decide)
  have st := (u.still.trans b.still).trans c.still
  by_cases z : v = 0
  · have dest := c.dest
    erw [decide_eq_true z] at dest
    refine ⟨k+3,dest,fun a na _ => (c.regs a).trans ((b.regs a).trans (u.other a na)),
      .plain st, (stillMemLoadEq st _ 32 (by omega)).trans z, ?_, cellEmpty st z⟩
    exact fun ne => False.elim (ne z)
  have dest : Reached r (k+3) root 0x2032a7 := by
    have dest := c.dest
    erw [decide_eq_false z] at dest
    exact dest
  obtain ⟨g,_⟩ := dec32Step o dest 0xc9 rfl rfl b2032a7
  have x4 : reg (stage r (k+4)) 1 = (v-1).setWidth 64 := by
    erw [g.val]
    change ((reg (stage r (k+3)) 1).setWidth 32 - 1).setWidth 64 = _
    erw [c.regs, b.regs, show (reg (stage r (k+1)) 1).setWidth 32 = v from cx]
  have y := mov64Imm32Step o g.dest 0x48 0xc6 (by decide) rfl rfl 0xfffffffe b2032a9
  have w := rotateStep o y.dest 0xc6 rfl rfl b2032b0
  have s := shiftStep o w.dest b2032b3
  have st7 : Still r k (k+7) := (((st.trans g.still).trans y.still).trans w.still).trans s.still
  have msk : R r (k+7) 6 = blockMask v := by
    unfold R
    erw [s.other 6 (by decide),w.val]
    change (reg (stage r (k+5)) 6).rotateLeft (shiftCount 64 ((reg (stage r (k+5)) 1).setWidth 8)) = _
    erw [y.val, y.other 1 (by decide), x4]
    exact (bitmapDisp z).2
  have sel : (R r (k+7) 1 <<< 3) + 0x429300 = bitmapWord ((v.toNat-1)/64) := by
    unfold R
    erw [s.val, lo, w.other 1 (by decide), y.other 1 (by decide),x4,lo_of_setWidth64]
    exact (bitmapDisp z).1
  change v.toNat ≤ 0x1000000 at bound
  have bm := bitmapNat (j := (v.toNat-1)/64) (by omega)
  have live7 := live.flow (P := fun _ => False) (.plain st7)
  obtain ⟨d8, regs8, fl8, exact8, val8⟩ := bitmapAndStep o s.dest 6 b2032b6 sel
    (live7.wr (by omega) (by omega)) (by omega) (by
      intro a ha
      unfold BitmapBytes
      unfold RangeMask at ha
      omega)
  have keep : ∀ a, a ≠ 1 → a ≠ 6 → reg (stage r (k+8)) a = reg (stage r k) a := by
    intro a n1 nt
    unfold R at regs8
    erw [regs8,s.other a n1,w.other a nt,y.other a nt,g.other a n1,c.regs,b.regs,u.other a n1]
  have e8 : (AddrMode.sib 0 (some 2) 2 (.d32 0x222b48)).addr (stage r (k+8)) 0x2032c9 = inoBlock i j := by
    change reg (stage r (k+8)) 0 + (reg (stage r (k+8)) 2 <<< 2) + 0x222b48 = _
    unfold R at ax ix
    erw [keep 0 (by decide) (by decide), keep 2 (by decide) (by decide),ax,ix,blockDisp]
  obtain ⟨d9,regs9,fl9,after⟩ := store32ImmStep (P := RangeMask (inoBlock i j) 4) o d8
    (.sib 0 (some 2) 2 (.d32 0x222b48)) (by decide) rfl rfl 0 b2032be e8
    ((live7.flow fl8).wr (by omega) (by omega)) (by omega) (by
      intro a ha
      unfold RangeMask
      rw [small_add (by omega)]
      omega)
  have e9 := jump8 o d9 0xc5 b2032c9 (by decide)
  have write : D r (k+8) (bitmapWord ((v.toNat-1)/64)) 64 =
      D r (k+7) (bitmapWord ((v.toNat-1)/64)) 64 &&& blockMask v :=
    val8.trans (congrArg (fun x => D r (k+7) (bitmapWord ((v.toNat-1)/64)) 64 &&& x) msk)
  refine ⟨k+10,e9.dest,fun a n1 nt => (e9.regs a).trans ((regs9 a).trans (keep a n1 nt)),
    ((Flow.plain st7).trans (fl8.join fl9)).trans (.plain e9.still), ?_, ?_, ?_⟩
  · exact (stillMemLoadEq e9.still _ _ (by omega)).trans
      (memLoad_after_store_self after (by omega) (by decide) (by decide))
  · exact fun _ => ⟨k+7,by omega,by omega,write⟩
  · exact cellUpdate z bound hj st7 exact8 write (fl9.trans (.plain e9.still))

set_option maxHeartbeats 6400000 in
private theorem putCell (o : Ordinary r) (h : Reached r k root 0x20332c)
    (ax : R r k 0 = num (8296*i.val)) (ix : R r k 6 = num j) (hj : j < 2048)
    (live : RamLive (M r k)) (bound : (D r k (inoBlock i j) 32).toNat ≤ 0x1000000) :
    ∃ l, Reached r l root 0x203320 ∧
      (∀ z, z ≠ 1 → z ≠ 7 → R r l z = R r k z) ∧ CellDone r k l i j := by
  have bn := blockNat i hj
  have wr := live.wr (a := inoBlock i j) (n := 4) (by omega) (by omega)
  have e : (AddrMode.sib 0 (some 6) 2 (.d32 0x222b48)).addr (stage r k) 0x203333 = inoBlock i j := by
    change R r k 0 + (R r k 6 <<< 2) + 0x222b48 = _
    erw [ax, ix, blockDisp]
  have u := load32LowStep o h 1 (.sib 0 (some 6) 2 (.d32 0x222b48))
    (by decide) rfl rfl b20332c e wr.toBacked
  let v := D r k (inoBlock i j) 32
  have cx : lo (stage r (k+1)) 1 = v := by
    unfold lo
    erw [u.val, num_word_eq_memLoad32, lo_of_setWidth64]
  obtain ⟨b,f⟩ := test32SelfStep o u.dest 0xc9 rfl rfl b203333
  change cc (stage r (k+2)) 4 = decide (lo (stage r (k+1)) 1 = 0) at f
  rw [cx] at f
  have c := cond8 o b.dest 4 0xe9 _ f b203335 (by decide)
  have st := (u.still.trans b.still).trans c.still
  by_cases z : v = 0
  · have dest := c.dest
    erw [decide_eq_true z] at dest
    refine ⟨k+3,dest,fun a na _ => (c.regs a).trans ((b.regs a).trans (u.other a na)),
      .plain st, (stillMemLoadEq st _ 32 (by omega)).trans z, ?_, cellEmpty st z⟩
    exact fun ne => False.elim (ne z)
  have dest : Reached r (k+3) root 0x203337 := by
    have dest := c.dest
    erw [decide_eq_false z] at dest
    exact dest
  obtain ⟨g,_⟩ := dec32Step o dest 0xc9 rfl rfl b203337
  have x4 : reg (stage r (k+4)) 1 = (v-1).setWidth 64 := by
    erw [g.val]
    change ((reg (stage r (k+3)) 1).setWidth 32 - 1).setWidth 64 = _
    erw [c.regs, b.regs, show (reg (stage r (k+1)) 1).setWidth 32 = v from cx]
  have y := mov64Imm32Step o g.dest 0x48 0xc7 (by decide) rfl rfl 0xfffffffe b203339
  have w := rotateStep o y.dest 0xc7 rfl rfl b203340
  have s := shiftStep o w.dest b203343
  have st7 : Still r k (k+7) := (((st.trans g.still).trans y.still).trans w.still).trans s.still
  have msk : R r (k+7) 7 = blockMask v := by
    unfold R
    erw [s.other 7 (by decide),w.val]
    change (reg (stage r (k+5)) 7).rotateLeft (shiftCount 64 ((reg (stage r (k+5)) 1).setWidth 8)) = _
    erw [y.val, y.other 1 (by decide), x4]
    exact (bitmapDisp z).2
  have sel : (R r (k+7) 1 <<< 3) + 0x429300 = bitmapWord ((v.toNat-1)/64) := by
    unfold R
    erw [s.val, lo, w.other 1 (by decide), y.other 1 (by decide),x4,lo_of_setWidth64]
    exact (bitmapDisp z).1
  change v.toNat ≤ 0x1000000 at bound
  have bm := bitmapNat (j := (v.toNat-1)/64) (by omega)
  have live7 := live.flow (P := fun _ => False) (.plain st7)
  obtain ⟨d8, regs8, fl8, exact8, val8⟩ := bitmapAndStep o s.dest 7 b203346 sel
    (live7.wr (by omega) (by omega)) (by omega) (by
      intro a ha
      unfold BitmapBytes
      unfold RangeMask at ha
      omega)
  have keep : ∀ a, a ≠ 1 → a ≠ 7 → reg (stage r (k+8)) a = reg (stage r k) a := by
    intro a n1 nt
    unfold R at regs8
    erw [regs8,s.other a n1,w.other a nt,y.other a nt,g.other a n1,c.regs,b.regs,u.other a n1]
  have e8 : (AddrMode.sib 0 (some 6) 2 (.d32 0x222b48)).addr (stage r (k+8)) 0x203359 = inoBlock i j := by
    change reg (stage r (k+8)) 0 + (reg (stage r (k+8)) 6 <<< 2) + 0x222b48 = _
    unfold R at ax ix
    erw [keep 0 (by decide) (by decide), keep 6 (by decide) (by decide),ax,ix,blockDisp]
  obtain ⟨d9,regs9,fl9,after⟩ := store32ImmStep (P := RangeMask (inoBlock i j) 4) o d8
    (.sib 0 (some 6) 2 (.d32 0x222b48)) (by decide) rfl rfl 0 b20334e e8
    ((live7.flow fl8).wr (by omega) (by omega)) (by omega) (by
      intro a ha
      unfold RangeMask
      rw [small_add (by omega)]
      omega)
  have e9 := jump8 o d9 0xc5 b203359 (by decide)
  have write : D r (k+8) (bitmapWord ((v.toNat-1)/64)) 64 =
      D r (k+7) (bitmapWord ((v.toNat-1)/64)) 64 &&& blockMask v :=
    val8.trans (congrArg (fun x => D r (k+7) (bitmapWord ((v.toNat-1)/64)) 64 &&& x) msk)
  refine ⟨k+10,e9.dest,fun a n1 nt => (e9.regs a).trans ((regs9 a).trans (keep a n1 nt)),
    ((Flow.plain st7).trans (fl8.join fl9)).trans (.plain e9.still), ?_, ?_, ?_⟩
  · exact (stillMemLoadEq e9.still _ _ (by omega)).trans
      (memLoad_after_store_self after (by omega) (by decide) (by decide))
  · exact fun _ => ⟨k+7,by omega,by omega,write⟩
  · exact cellUpdate z bound hj st7 exact8 write (fl9.trans (.plain e9.still))

theorem ClearedAt.extend {u w : Nat} {v : BitVec 32} (c : ClearedAt r k l v)
    (lo : u ≤ k) (hi : l ≤ w) : ClearedAt r u w v := by
  intro nz
  obtain ⟨t,h,g,e⟩ := c nz
  exact ⟨t,by omega,by omega,e⟩

private def ScanStep (r : KernelRun) (root p q : Word) (d t : BitVec 5) :=
  ∀ (k : Nat) (i : Fin 256) (j : Nat), Reached r k root p →
    R r k 0 = num (8296*i.val) → R r k d = num j → j < 2048 →
    RamLive (M r k) → (D r k (inoBlock i j) 32).toNat ≤ 0x1000000 →
    ∃ l, Reached r l root (if j+1 = 2048 then q else p) ∧ R r l d = num (j+1) ∧
      (∀ z, z ≠ 1 → z ≠ d → z ≠ t → R r l z = R r k z) ∧ CellDone r k l i j

private theorem truncIter (o : Ordinary r) :
    ScanStep r root 0x20329c 0x2032cb 2 6 := by
  intro k i j h ax ix hj live bound
  obtain ⟨l,dest,keep,done⟩ := truncCell o h ax ix hj live bound
  have inc := inc64Step o dest 0x48 0xc2 (by decide) rfl rfl b203290
  have ix' : R r (l+1) 2 = num (j+1) := inc.val.trans (by
    change R r l 2 + num 1 = _
    rw [keep 2 (by decide) (by decide),ix,num_add])
  obtain ⟨cmp,f⟩ := cmp64Imm32Step o inc.dest 0x48 0xfa 2048 (by decide) rfl rfl b203293
  have cf : cc (stage r (l+2)) 4 = decide (j+1 = 2048) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (R r (l+1) 2 == 2048) = _
    rw [ix',Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
    change (BitVec.ofNat 64 (j+1)).toNat = 2048 ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have br := cond8 o cmp.dest 4 0x2f _ cf b20329a (by decide)
  have st := (inc.still.trans cmp.still).trans br.still
  have fl := done.flow.trans (.plain st)
  have bn := blockNat i hj
  refine ⟨l+3,?_,?_,?_,fl,(stillMemLoadEq st _ _ (by omega)).trans done.clear,?_,done.bitmap.still st⟩
  · have e := br.dest
    by_cases last : j+1 = 2048
    · rw [ite_eq_left last]; rw [decide_eq_true last] at e; exact e
    · rw [ite_eq_right last]; rw [decide_eq_false last] at e; exact e
  · exact (br.regs 2).trans ((cmp.regs 2).trans ix')
  · intro z n1 nd nt
    exact (br.regs z).trans ((cmp.regs z).trans ((inc.other z nd).trans (keep z n1 nt)))
  · exact done.released.extend (Nat.le_refl _) (by omega)

private theorem putIter (o : Ordinary r) :
    ScanStep r root 0x20332c 0x20335b 6 7 := by
  intro k i j h ax ix hj live bound
  obtain ⟨l,dest,keep,done⟩ := putCell o h ax ix hj live bound
  have inc := inc64Step o dest 0x48 0xc6 (by decide) rfl rfl b203320
  have ix' : R r (l+1) 6 = num (j+1) := inc.val.trans (by
    change R r l 6 + num 1 = _
    rw [keep 6 (by decide) (by decide),ix,num_add])
  obtain ⟨cmp,f⟩ := cmp64Imm32Step o inc.dest 0x48 0xfe 2048 (by decide) rfl rfl b203323
  have cf : cc (stage r (l+2)) 4 = decide (j+1 = 2048) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (R r (l+1) 6 == 2048) = _
    rw [ix',Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
    change (BitVec.ofNat 64 (j+1)).toNat = 2048 ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have br := cond8 o cmp.dest 4 0x2f _ cf b20332a (by decide)
  have st := (inc.still.trans cmp.still).trans br.still
  have fl := done.flow.trans (.plain st)
  have bn := blockNat i hj
  refine ⟨l+3,?_,?_,?_,fl,(stillMemLoadEq st _ _ (by omega)).trans done.clear,?_,done.bitmap.still st⟩
  · have e := br.dest
    by_cases last : j+1 = 2048
    · rw [ite_eq_left last]; rw [decide_eq_true last] at e; exact e
    · rw [ite_eq_right last]; rw [decide_eq_false last] at e; exact e
  · exact (br.regs 6).trans ((cmp.regs 6).trans ix')
  · intro z n1 nd nt
    exact (br.regs z).trans ((cmp.regs z).trans ((inc.other z nd).trans (keep z n1 nt)))
  · exact done.released.extend (Nat.le_refl _) (by omega)

def bitmapAfter (m : Ram) (i : Fin 256) (b : Nat) : Nat → Word
  | 0 => memLoad m (bitmapWord b) 64
  | n+1 => clearWord b (bitmapAfter m i b n) (memLoad m (inoBlock i n) 32)

def Scanned (r : KernelRun) (k l : Nat) (i : Fin 256) (n : Nat) :=
  (∀ j < n, D r l (inoBlock i j) 32 = 0 ∧ ClearedAt r k l (D r k (inoBlock i j) 32)) ∧
  ∀ b < 0x40000, D r l (bitmapWord b) 64 = bitmapAfter (M r k) i b n

private def ScanWrites (i : Fin 256) (n : Nat) (x : Word) :=
  BitmapBytes x ∨ (0x222b48 + 8296*i.val ≤ x.toNat ∧ x.toNat < 0x222b48 + 8296*i.val + 4*n)

private theorem scan {d t : BitVec 5} (step : ScanStep r root p q d t)
    (d0 : 0 ≠ d) (t0 : 0 ≠ t)
    (h : Reached r k root p) (ax : R r k 0 = num (8296*i.val)) (ix : R r k d = 0)
    (live : RamLive (M r k)) (bounds : BlockBounds (M r k) i) (n : Nat) (hn : n ≤ 2048) :
    ∃ l, Reached r l root (if n = 2048 then q else p) ∧ R r l d = num n ∧
      (∀ z, z ≠ 1 → z ≠ d → z ≠ t → R r l z = R r k z) ∧
      Flow r k l (ScanWrites i n) ∧ Scanned r k l i n := by
  induction n with
  | zero => exact ⟨k,h,ix,fun _ _ _ _ => rfl,.refl,(fun _ h => by omega),fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨l,hl,sl,keep,fl,clear⟩ := ih (by omega)
    rw [ite_eq_right (by omega : n ≠ 2048)] at hl
    have bn := blockNat i (j := n) (by omega)
    have eq : D r l (inoBlock i n) 32 = D r k (inoBlock i n) 32 := by
      apply flowMemLoadEq fl _ _ (by omega)
      intro j hj
      unfold ScanWrites BitmapBytes
      rw [small_add (by omega)]
      omega
    obtain ⟨u,hu,su,kept,done⟩ := step l i n hl ((keep 0 (by decide) d0 t0).trans ax)
      sl (by omega) (live.flow fl) (by rw [eq]; exact bounds n (by omega))
    have f : Flow r k u (ScanWrites i (n+1)) := by
      apply (fl.join done.flow).allow
      intro x hx
      unfold ScanWrites RangeMask BitmapBytes at hx
      unfold ScanWrites BitmapBytes
      omega
    refine ⟨u,hu,su,fun z a b c => (kept z a b c).trans (keep z a b c),f,?_,?_⟩
    case refine_2 =>
      intro b hb
      rw [done.bitmap b hb,eq,clear.2 b hb,bitmapAfter]
      <;> rfl
    intro j hj
    by_cases last : j = n
    · subst j
      exact ⟨done.clear,by rw [←eq]; exact done.released.extend fl.order (Nat.le_refl _)⟩
    obtain ⟨old,rel⟩ := clear.1 j (by omega)
    have bj := blockNat i (j := j) (by omega)
    refine ⟨Eq.trans ?_ old,rel.extend (Nat.le_refl _) done.flow.order⟩
    apply flowMemLoadEq done.flow _ _ (by omega)
    intro a ha
    unfold BitmapBytes RangeMask
    rw [small_add (by omega)]
    omega

private theorem cSafe {z : BitVec 5} (hc : callee z) :
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 ∧ z ≠ 7 := by
  rw [callee_saved_mem] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private structure Stem (r : KernelRun) (k l : Nat) (sp ret : Word) : Prop where
  flow : Flow r k l (StackPart sp)
  saved : Words (M r l) (sp-8) [R r k 5, ret]
  keep : ∀ z, callee z → z ≠ 5 → R r l z = (if z = 4 then sp-8 else R r k z)

private theorem stemStart (o : Ordinary r) (h : Reached r k root p) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (room : Space (M r k) sp 1)
    (b : Slice p [0x55]) (c : Slice (p+1) [0x48,0x89,0xe5]) :
    Stem r k (k+2) sp ret ∧ Reached r (k+2) root (p+4) ∧
    R r (k+2) 7 = R r k 7 := by
  have start : Stack r k 1 [ret] := Stack.start (by unfold R at ptr; rw [ptr]; exact room) (by unfold R at ptr; rw [ptr]; exact top)
  have u := push o h rfl start.free.fst 0x55 (by unfold PushOpcode; decide) b
  have v := mov64RRStep o u.dest 0x48 0xe5 (by decide) rfl c
  have saved := ((start.push u).still v.still (v.other 4 (by decide))).words
  have pos : reg (stage r (k+2)) 4 = sp-8 := (v.other 4 (by decide)).trans
    (u.ptr.trans (congrArg (·-8) ptr))
  erw [pos] at saved
  refine ⟨⟨(pushFlow u (by unfold R at ptr; rw [ptr]; exact Nat.le_refl _)).trans (.plain v.still),
    saved,?_⟩,?_,(v.other 7 (by decide)).trans (u.regs 7 (by decide))⟩
  · intro z _ ne
    split
    · subst z; exact pos
    · exact (v.other z ne).trans (u.regs z (by assumption))
  · rw [show p+4 = p+1+3 by rw [BitVec.add_assoc]; rfl]
    exact v.dest

private theorem Stem.more {u : Nat} (s : Stem r k l sp ret) (st : Still r l u)
    (keep : ∀ z, callee z → z ≠ 5 → R r u z = R r l z) : Stem r k u sp ret :=
  ⟨s.flow.trans (.plain st), s.saved.above (.plain st.frame),
    fun z hc hn => (keep z hc hn).trans (s.keep z hc hn)⟩

private theorem Stem.read (s : Stem r k l sp ret) (a : Word) (bits : Nat)
    (bd : a.toNat + bits/8 ≤ 0x1200000) : D r l a bits = D r k a bits := by
  apply flowMemLoadEq s.flow _ _ (by omega)
  intro x hx hs
  have := hs.1
  have := small_add (a := a) (i := x) (by omega)
  omega

private theorem Stem.bounds (s : Stem r k l sp ret) (bb : BlockBounds (M r k) i) :
    BlockBounds (M r l) i := by
  intro j hj
  change (D r l (inoBlock i j) 32).toNat ≤ _
  rw [s.read _ _ (by have := blockNat i hj; omega)]
  exact bb j hj

private theorem stemFinish {u : Nat} (o : Ordinary r) (h : Reached r l root p)
    (s : Stem r k u sp ret) (low : ret.toNat < 2^32)
    (fl : Flow r u l P) (below : ∀ x, P x → x.toNat < 0x1200000)
    (keep : ∀ z, callee z → z ≠ 5 → R r l z = R r u z)
    (b : Slice p [0x5d]) (c : Slice (p+1) [0xc3]) :
    OfilePutResult r k (l+2) root ret sp (fun x => StackPart sp x ∨ P x) ∧ Still r l (l+2) := by
  have saved : Words (M r l) (sp-8) [R r k 5,ret] := s.saved.above (by
    intro x lo hi
    have := s.saved.first.lo
    exact fl.frame x (.inl hi) (fun hx => by have := below x hx; omega))
  have pos : R r l 4 = sp-8 := (keep 4 (by decide) (by decide)).trans (s.keep 4 (by decide) (by decide))
  have u1 := pop o h pos saved.first 0x5d (by unfold PopOpcode; decide) (by decide) b
  have v := leave o u1.dest u1.ptr (saved.rest.first.move u1.below) low c
  have st := u1.still.trans v.still
  refine ⟨⟨v.dest,v.val.trans (by rw [BitVec.sub_add_cancel]),?_,(s.flow.join fl).trans (.plain st)⟩,st⟩
  intro z hc z4
  by_cases z5 : z = 5
  · subst z; exact (v.other 5 (by decide)).trans u1.val
  exact (v.other z z4).trans ((u1.regs z z5 z4).trans ((keep z hc z5).trans
    ((s.keep z hc z5).trans (ite_eq_right z4))))

private theorem early {p : Word} (o : Ordinary r) (h : Reached r l root p)
    (s : Stem r k l sp ret) (low : ret.toNat < 2^32)
    (b : Slice p [0x5d]) (c : Slice (p+1) [0xc3]) :
    OfilePutResult r k (l+2) root ret sp (StackPart sp) := by
  have t := (stemFinish (P := fun _ => False) o h s low .refl (fun _ => False.elim)
    (fun _ _ _ => rfl) b c).1
  exact ⟨t.dest,t.rsp,t.callee,t.flow.allow fun _ e => e.elim id False.elim⟩

def Truncated (r : KernelRun) (k l : Nat) (i : Fin 256) :=
  Scanned r k l i 2048 ∧ D r l (inoField i 8) 64 = 0

def Released (r : KernelRun) (k l : Nat) (i : Fin 256) :=
  Truncated r k l i ∧ D r l (inoField i 0) 64 = 0 ∧
    D r l (inoField i 16) 32 = 0 ∧ D r l (inoField i 40) 8 = 0

def FinalRef (m : Ram) (i : Fin 256) :=
  i.val ≠ 0 ∧ memLoad m (inoField i 0) 64 ≠ 0 ∧
    memLoad m (inoField i 28) 32 = 0 ∧ memLoad m (inoField i 32) 32 = 0

private def Header (i : Fin 256) (x : Word) :=
  0x222ae0 + 8296*i.val ≤ x.toNat ∧ x.toNat < 0x222b48 + 8296*i.val

private theorem endScan {u v : Nat} (s : Stem r k u sp ret)
    (scan : Scanned r u v i 2048) (fl : Flow r v l (Header i)) :
    Scanned r k l i 2048 := by
  constructor
  case right =>
    intro b hb
    have := bitmapNat hb
    have postEq : D r l (bitmapWord b) 64 = D r v (bitmapWord b) 64 :=
      flowMemLoadEq fl _ _ (by omega) (by
        intro a ha; unfold Header; rw [small_add (by omega)]; omega)
    rw [postEq,scan.2 b hb]
    suffices e : ∀ n ≤ 2048, bitmapAfter (M r u) i b n = bitmapAfter (M r k) i b n from
      e 2048 (by decide)
    intro n hn
    induction n with
    | zero => exact s.read _ _ (by omega)
    | succ n ih =>
      have := blockNat i (j := n) (by omega)
      rw [bitmapAfter,bitmapAfter,ih (by omega)]
      exact congrArg (clearWord _ _) (s.read _ _ (by omega))
  intro j hj
  have bn := blockNat i hj
  obtain ⟨clear,rel⟩ := scan.1 j hj
  refine ⟨Eq.trans ?_ clear,by rw [←s.read _ _ (by omega)]; exact rel.extend s.flow.order fl.order⟩
  apply flowMemLoadEq fl _ _ (by omega)
  intro a ha
  unfold Header
  rw [small_add (by omega)]
  omega

private theorem headerFlow {off n : Nat} (h : off+n ≤ 104)
    (fl : Flow r k l (RangeMask (inoField i off) n)) : Flow r k l (Header i) := by
  apply fl.allow
  intro x hx
  have := inoNat i (off := off) (by omega)
  unfold RangeMask at hx
  unfold Header
  omega

private theorem fieldMask (a : Word) (n : Nat) (bd : a.toNat+n ≤ 0x1200000) :
    ∀ j < n, RangeMask a n (a + BitVec.ofNat 64 j) := by
  intro j hj
  unfold RangeMask
  rw [small_add (by omega)]
  omega

private theorem inodeFlow {u : Nat} (f : Flow r k l (ScanWrites i 2048)) (g : Flow r l u (Header i)) :
    Flow r k u (InodeWrites i) := by
  apply (f.join g).allow
  intro x hx
  unfold ScanWrites Header BitmapBytes at hx
  unfold InodeWrites InodeBytes BitmapBytes
  omega

private theorem inodeBelow (i : Fin 256) (x : Word) (h : InodeWrites i x) : x.toNat < 0x1200000 :=
  Nat.lt_trans (inodeWrites_ramfs h).2 (by decide)

private theorem startScale (o : Ordinary r) (h : Reached r l root p) (s : Stem r k l sp ret)
    (arg : lo (stage r l) 7 = BitVec.ofNat 32 i.val)
    (b : Slice p [0x89,0xf8]) (c : Slice (p+2) [0x48,0x69,0xc0,0x68,0x20,0,0]) :
    Stem r k (l+2) sp ret ∧ Reached r (l+2) root (p+9) ∧ R r (l+2) 0 = num (8296*i.val) := by
  have mv := mov32RRStep o h 0xf8 rfl b
  have ax : reg (stage r (l+1)) 0 = num i.val := mv.val.trans (by
    change (lo (stage r l) 7).setWidth 64 = _
    rw [arg, ofNat32_setWidth64 (by omega)])
  have mul := imul64Imm32Step o mv.dest 0x48 0xc0 (by decide) rfl 0x2068 c
  refine ⟨s.more (mv.still.trans mul.still) (fun z hc _ =>
    (mul.other z (cSafe hc).1).trans (mv.other z (cSafe hc).1)),?_,mul.val.trans ?_⟩
  · rw [show p+9 = p+2+7 by rw [BitVec.add_assoc]; rfl]; exact mul.dest
  · erw [ax]; exact inoScale i

private theorem zeroSize (o : Ordinary r) (h : Reached r k root p) (live : RamLive (M r k))
    (ax : R r k 0 = num (8296*i.val))
    (b : Slice p [0x48,0xc7,0x80,0xe8,0x2a,0x22,0,0,0,0,0]) :
    Reached r (k+1) root (p+11) ∧ (∀ z, R r (k+1) z = R r k z) ∧
      Flow r k (k+1) (Header i) ∧ D r (k+1) (inoField i 8) 64 = 0 := by
  have bn := inoNat i (off := 8) (by decide)
  have e : (AddrMode.base 0 (.d32 0x222ae8)).addr (stage r k) (p+11) = inoField i 8 := by
    change R r k 0 + 0x222ae8 = _
    rw [ax]; exact inoDisp i 8
  obtain ⟨dest,regs,f,v⟩ := store64Imm32Step o h 0x48 (by decide) (.base 0 (.d32 0x222ae8))
    (by decide) rfl rfl 0 b e (live.wr (by omega) (by omega)) (by omega)
    (fieldMask _ 8 (by omega))
  exact ⟨dest,regs,headerFlow (by decide) f,memLoad_after_store_self v (by omega) (by decide) (by decide)⟩

theorem ramfs_truncate (o : Ordinary r) (h : Reached r k root 0x203270)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 1)
    (low : ret.toNat < 2^32) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (live : RamLive (M r k)) (bb : BlockBounds (M r k) i) :
    ∃ l, OfilePutResult r k l root ret sp (PutWrites sp i) ∧ Truncated r k l i := by
  obtain ⟨s,h2,di⟩ := stemStart o h ptr top room b203270 b203271
  obtain ⟨s4,h4,ax⟩ := startScale o h2 s (i := i)
    (by change (R r (k+2) 7).setWidth 32 = _; rw [di]; exact arg) b203274 b203276
  have z := xor32SelfStep o h4 0xd2 rfl rfl b20327d
  have b := jump8 o z.dest 0x1b b20327f (by decide)
  have s6 := s4.more (z.still.trans b.still) (fun a hc _ =>
    (b.regs a).trans (z.other a (cSafe hc).2.2.1))
  obtain ⟨l,hl,_,keep,fl,clear⟩ := scan (truncIter o) (by decide) (by decide) b.dest
    ((b.regs 0).trans ((z.other 0 (by decide)).trans ax)) ((b.regs 2).trans z.val)
    (live.flow s6.flow) (s6.bounds bb) 2048 (by decide)
  have endpc : Reached r l root 0x2032cb := hl
  obtain ⟨dest,regs,fs,size⟩ := zeroSize o endpc ((live.flow s6.flow).flow fl)
    ((keep 0 (by decide) (by decide) (by decide)).trans ((b.regs 0).trans ((z.other 0 (by decide)).trans ax)))
    b2032cb
  obtain ⟨result,st⟩ := stemFinish o dest s6 low (inodeFlow fl fs) (inodeBelow i)
    (fun a hc _ => (regs a).trans (keep a (cSafe hc).2.1 (cSafe hc).2.2.1 (cSafe hc).2.2.2.1))
    b2032d6 b2032d7
  have bn := inoNat i (off := 8) (by decide)
  exact ⟨_,result,endScan s6 clear (fs.trans (.plain st)),(stillMemLoadEq st _ _ (by omega)).trans size⟩

private theorem releaseHeader (o : Ordinary r) (h : Reached r k root 0x20335b)
    (live : RamLive (M r k)) (ax : R r k 0 = num (8296*i.val))
    (dx : R r k 2 = inoField i 0) :
    Reached r (k+4) root 0x20337e ∧ (∀ z, R r (k+4) z = R r k z) ∧
    Flow r k (k+4) (Header i) ∧ D r (k+4) (inoField i 8) 64 = 0 ∧
      D r (k+4) (inoField i 0) 64 = 0 ∧ D r (k+4) (inoField i 16) 32 = 0 ∧
      D r (k+4) (inoField i 40) 8 = 0 := by
  have n0 := inoNat i (off := 0) (by decide)
  have n8 := inoNat i (off := 8) (by decide)
  have n16 := inoNat i (off := 16) (by decide)
  have n40 := inoNat i (off := 40) (by decide)
  obtain ⟨d1,r1,f1,v1⟩ := zeroSize o h live ax b20335b
  have e1 : (AddrMode.base 2 .none).addr (stage r (k+1)) 0x20336d = inoField i 0 := by
    change R r (k+1) 2 + 0 = _
    rw [r1,dx]; exact BitVec.add_zero _
  obtain ⟨d2,r2,f2,v2⟩ := store64Imm32Step o d1 0x48 (by decide) (.base 2 .none)
    (by decide) rfl rfl 0 b203366 e1 ((live.flow f1).wr (by omega) (by omega)) (by omega)
    (fieldMask _ 8 (by omega))
  have e2 : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r (k+2)) 0x203377 = inoField i 16 := by
    change reg (stage r (k+2)) 0 + 0x222af0 = _
    rw [r2]; change R r (k+1) 0 + 0x222af0 = _
    rw [r1,ax]; exact inoDisp i 16
  have lv := (live.flow f1).flow f2
  obtain ⟨d3,r3,f3,v3⟩ := store32ImmStep o d2 (.base 0 (.d32 0x222af0))
    (by decide) rfl rfl 0 b20336d e2 (lv.wr (by omega) (by omega)) (by omega)
    (fieldMask _ 4 (by omega))
  have e3 : (AddrMode.base 0 (.d32 0x222b08)).addr (stage r (k+3)) 0x20337e = inoField i 40 := by
    change reg (stage r (k+3)) 0 + 0x222b08 = _
    rw [r3,r2]; change R r (k+1) 0 + 0x222b08 = _
    rw [r1,ax]; exact inoDisp i 40
  obtain ⟨d4,r4,f4,v4⟩ := store8ImmStep o d3 (.base 0 (.d32 0x222b08))
    (by decide) rfl rfl 0 b203377 e3 ((lv.flow f3).wr (by omega) (by omega)) (by omega)
    (fieldMask _ 1 (by omega))
  refine ⟨d4,fun z => (r4 z).trans ((r3 z).trans ((r2 z).trans (r1 z))),
    ((f1.trans (headerFlow (by decide) f2)).trans (headerFlow (by decide) f3)).trans
      (headerFlow (by decide) f4),?_,?_,?_,?_⟩
  · unfold D M
    rw [memLoad_after_store_disjoint _ v4 (by omega) (by omega) (by omega),
        memLoad_after_store_disjoint _ v3 (by omega) (by omega) (by omega),
        memLoad_after_store_disjoint _ v2 (by omega) (by omega) (by omega)]
    exact v1
  · unfold D M
    rw [memLoad_after_store_disjoint _ v4 (by omega) (by omega) (by omega),
        memLoad_after_store_disjoint _ v3 (by omega) (by omega) (by omega)]
    exact memLoad_after_store_self v2 (by omega) (by decide) (by decide)
  · unfold D M
    rw [memLoad_after_store_disjoint _ v4 (by omega) (by omega) (by omega)]
    exact memLoad_after_store_self v3 (by omega) (by decide) (by decide)
  · exact memLoad_after_store_self v4 (by omega) (by decide) (by decide)

private theorem releaseLoop (o : Ordinary r) (h : Reached r l root 0x203312)
    (s : Stem r k l sp ret) (low : ret.toNat < 2^32) (live : RamLive (M r k))
    (bb : BlockBounds (M r k) i) (ax : R r l 0 = num (8296*i.val)) (dx : R r l 2 = inoField i 0) :
    ∃ u, OfilePutResult r k u root ret sp (PutWrites sp i) ∧ Released r k u i := by
  have z := xor32SelfStep o h 0xf6 rfl rfl b203312
  have b := jump8 o z.dest 0x16 b203314 (by decide)
  have s2 := s.more (z.still.trans b.still) (fun a hc _ =>
    (b.regs a).trans (z.other a (cSafe hc).2.2.2.1))
  obtain ⟨u,hu,_,keep,fl,clear⟩ := scan (putIter o) (by decide) (by decide) b.dest
    ((b.regs 0).trans ((z.other 0 (by decide)).trans ax)) ((b.regs 6).trans z.val)
    (live.flow s2.flow) (s2.bounds bb) 2048 (by decide)
  have endpc : Reached r u root 0x20335b := hu
  obtain ⟨dest,regs,fs,size,id0,mode,name⟩ := releaseHeader o endpc ((live.flow s2.flow).flow fl)
    ((keep 0 (by decide) (by decide) (by decide)).trans ((b.regs 0).trans ((z.other 0 (by decide)).trans ax)))
    ((keep 2 (by decide) (by decide) (by decide)).trans ((b.regs 2).trans ((z.other 2 (by decide)).trans dx)))
  obtain ⟨result,st⟩ := stemFinish o dest s2 low (inodeFlow fl fs) (inodeBelow i)
    (fun a hc _ => (regs a).trans (keep a (cSafe hc).2.1 (cSafe hc).2.2.2.1 (cSafe hc).2.2.2.2))
    b20337e b20337f
  have n0 := inoNat i (off := 0) (by decide)
  have n8 := inoNat i (off := 8) (by decide)
  have n16 := inoNat i (off := 16) (by decide)
  have n40 := inoNat i (off := 40) (by decide)
  exact ⟨_,result,⟨endScan s2 clear (fs.trans (.plain st)),(stillMemLoadEq st _ _ (by omega)).trans size⟩,
    (stillMemLoadEq st _ _ (by omega)).trans id0,(stillMemLoadEq st _ _ (by omega)).trans mode,
    (stillMemLoadEq st _ _ (by omega)).trans name⟩

def InodePutResult (r : KernelRun) (k l : Nat) (root ret sp : Word) (i : Fin 256) :=
  OfilePutResult r k l root ret sp (PutWrites sp i) ∧
  (FinalRef (M r k) i → Released r k l i) ∧
  (¬ FinalRef (M r k) i → Flow r k l (StackPart sp))

private theorem earlyPut (o : Ordinary r) (h : Reached r l root 0x203307)
    (s : Stem r k l sp ret) (low : ret.toNat < 2^32) (miss : ¬ FinalRef (M r k) i) :
    ∃ u, InodePutResult r k u root ret sp i := by
  have e := early o h s low b203307 b203308
  exact ⟨_,⟨e.dest,e.rsp,e.callee,e.flow.allow fun _ => Or.inl⟩,
    fun f => False.elim (miss f),fun _ => e.flow⟩

set_option maxHeartbeats 6400000 in
theorem ramfs_inode_put (o : Ordinary r) (h : Reached r k root 0x2032e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 1)
    (low : ret.toNat < 2^32) (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (live : RamLive (M r k)) (bb : FinalRef (M r k) i → BlockBounds (M r k) i) :
    ∃ l, InodePutResult r k l root ret sp i := by
  obtain ⟨s,h2,di⟩ := stemStart o h ptr top room b2032e0 b2032e1
  obtain ⟨test,f⟩ := test32SelfStep o h2 0xff rfl rfl b2032e4
  have cz : cc (stage r (k+3)) 4 = decide (i.val = 0) := by
    rw [f]
    change decide ((R r (k+2) 7).setWidth 32 = 0) = _
    rw [di,show (R r k 7).setWidth 32 = _ from arg,Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq,← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have b := cond8 o test.dest 4 0x1f _ cz b2032e6 (by decide)
  have s4 := s.more (test.still.trans b.still) (fun a _ _ => (b.regs a).trans (test.regs a))
  have d4 := b.dest
  by_cases nz : i.val = 0
  · rw [decide_eq_true nz] at d4
    exact earlyPut o d4 s4 low (fun f => f.1 nz)
  rw [decide_eq_false nz] at d4
  have di4 : R r (k+4) 7 = R r k 7 := (b.regs 7).trans ((test.regs 7).trans di)
  obtain ⟨s6,d6,ax⟩ := startScale o d4 s4 (i := i)
    (by change (R r (k+4) 7).setWidth 32 = _; rw [di4]; exact arg) b2032e8 b2032ea
  have lea := lea64Step o d6 0x48 (by decide) 2 (.base 0 (.d32 0x222ae0)) (by decide) rfl rfl b2032f1
  have dx : R r (k+7) 2 = inoField i 0 := lea.val.trans (by
    change R r (k+6) 0 + 0x222ae0 = _
    rw [ax]; exact inoDisp i 0)
  have ax7 : R r (k+7) 0 = num (8296*i.val) := (lea.other 0 (by decide)).trans ax
  have s7 := s6.more lea.still (fun a hc _ => lea.other a (cSafe hc).2.2.1)
  have n0 := inoNat i (off := 0) (by decide)
  have n28 := inoNat i (off := 28) (by decide)
  have n32 := inoNat i (off := 32) (by decide)
  have e7 : (AddrMode.base 2 .none).addr (stage r (k+7)) 0x2032fc = inoField i 0 := by
    change R r (k+7) 2 + 0 = _
    rw [dx]; exact BitVec.add_zero _
  obtain ⟨u,f8⟩ := cmpMem64Step o lea.dest 0x48 (by decide) (.base 2 .none) (by decide)
    rfl rfl 0 b2032f8 e7 ((live.flow s7.flow).wr (by omega) (by omega)).toBacked
  have c8 : cc (stage r (k+8)) 4 = decide (D r k (inoField i 0) 64 = 0) := by
    rw [cc,f8,condHolds_4,cmpSpec_ZF]
    change (D r (k+7) (inoField i 0) 64 == 0) = _
    rw [s7.read _ _ (by omega),Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have b8 := cond8 o u.dest 4 9 _ c8 b2032fc (by decide)
  have s9 := s7.more (u.still.trans b8.still) (fun a _ _ => (b8.regs a).trans (u.regs a))
  have d9 := b8.dest
  by_cases idz : D r k (inoField i 0) 64 = 0
  · rw [decide_eq_true idz] at d9
    exact earlyPut o d9 s9 low (fun f => f.2.1 idz)
  rw [decide_eq_false idz] at d9
  have ax9 : R r (k+9) 0 = num (8296*i.val) := (b8.regs 0).trans ((u.regs 0).trans ax7)
  have e9 : (AddrMode.base 0 (.d32 0x222afc)).addr (stage r (k+9)) 0x203305 = inoField i 28 := by
    change R r (k+9) 0 + 0x222afc = _
    rw [ax9]; exact inoDisp i 28
  obtain ⟨v,f10⟩ := cmpMem32LowStep o d9 (.base 0 (.d32 0x222afc)) (by decide)
    rfl rfl 0 b2032fe e9 ((live.flow s9.flow).wr (by omega) (by omega)).toBacked
  have c10 : cc (stage r (k+10)) 4 = decide (D r k (inoField i 28) 32 = 0) := by
    rw [cc,f10,condHolds_4,cmpSpec_ZF]
    change (D r (k+9) (inoField i 28) 32 == 0) = _
    rw [s9.read _ _ (by omega),Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have b10 := cond8 o v.dest 4 2 _ c10 b203305 (by decide)
  have s11 := s9.more (v.still.trans b10.still) (fun a _ _ => (b10.regs a).trans (v.regs a))
  have d11 := b10.dest
  by_cases link : D r k (inoField i 28) 32 = 0
  case neg =>
    rw [decide_eq_false link] at d11
    exact earlyPut o d11 s11 low (fun f => link f.2.2.1)
  rw [decide_eq_true link] at d11
  have ax11 : R r (k+11) 0 = num (8296*i.val) := (b10.regs 0).trans ((v.regs 0).trans ax9)
  have e11 : (AddrMode.base 0 (.d32 0x222b00)).addr (stage r (k+11)) 0x203310 = inoField i 32 := by
    change R r (k+11) 0 + 0x222b00 = _
    rw [ax11]; exact inoDisp i 32
  obtain ⟨w,f12⟩ := cmpMem32LowStep o d11 (.base 0 (.d32 0x222b00)) (by decide)
    rfl rfl 0 b203309 e11 ((live.flow s11.flow).wr (by omega) (by omega)).toBacked
  have c12 : cc (stage r (k+12)) 5 = !(decide (D r k (inoField i 32) 32 = 0)) := by
    rw [cc,f12,condHolds_5,cmpSpec_ZF]
    change (!(D r (k+11) (inoField i 32) 32 == 0)) = _
    rw [s11.read _ _ (by omega)]
    exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_eq]))
  have b12 := cond8 o w.dest 5 0xf5 _ c12 b203310 (by decide)
  have s13 := s11.more (w.still.trans b12.still) (fun a _ _ => (b12.regs a).trans (w.regs a))
  have d13 := b12.dest
  by_cases refs : D r k (inoField i 32) 32 = 0
  case neg =>
    rw [decide_eq_false refs] at d13
    exact earlyPut o d13 s13 low (fun f => refs f.2.2.2)
  rw [decide_eq_true refs] at d13
  have fin : FinalRef (M r k) i := ⟨nz,idz,link,refs⟩
  obtain ⟨l,back,release⟩ := releaseLoop o d13 s13 low live (bb fin)
    ((b12.regs 0).trans ((w.regs 0).trans ax11))
    ((b12.regs 2).trans ((w.regs 2).trans ((b10.regs 2).trans ((v.regs 2).trans
      ((b8.regs 2).trans ((u.regs 2).trans dx))))))
  exact ⟨l,back,fun _ => release,fun no => False.elim (no fin)⟩

private theorem ofileStoreMask (idx : Fin 128) (off n : Nat) (ho : off + n ≤ 24)
    (j : Nat) (hj : j < n) : OfileBytes idx (ofileAddr idx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := ofileAddr_bounds idx
  have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
  have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold OfileBytes RangeMask
  omega

private structure OfileEntry (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 5) root (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1)
  rax : reg (stage r (k + 5)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 5)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64
  keep : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 5)) j = reg (stage r k) j
  still : Still r k (k + 5)

private theorem ofile_put_entry (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val) :
    OfileEntry r k root idx := by
  have hi := idx.isLt
  have hb := ofileAddr_bounds idx
  have s0 := mov32RRStep o h 0xf8 rfl b2021e0
  have hra0 : reg (stage r (k + 1)) 0 = num idx.val :=
    s0.val.trans (by change (lo (stage r k) 7).setWidth 64 = _; rw [harg, ofNat32_setWidth64 (by omega)])
  have s1 := lea64Step o s0.dest 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) rfl rfl b2021e2
  have hra1 : reg (stage r (k + 2)) 0 = num idx.val + (num idx.val <<< 1) + 0 :=
    s1.val.trans (by change reg (stage r (k + 1)) 0 + (reg (stage r (k + 1)) 0 <<< 1) + 0 = _; rw [hra0])
  have eq2 : (AddrMode.abs (some 0) 3 0x211d60).addr (stage r (k + 2)) (0x2021e6 + num (2 + 5)) =
      ofileAddr idx := by
    change (reg (stage r (k + 2)) 0 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr idx
    rw [hra1]; exact ofile_index_addr idx
  have live2 : LiveTables (r.state (k + 2)).cpu.external := live.flow (P := fun _ => False) (.plain (s0.still.trans s1.still))
  have s2 := load32LowStep o s1.dest 1 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021e6 eq2
    (live2.backed (by omega) (by omega))
  have hrefs2 : ofileRefs (r.state (k + 2)).cpu.external idx = ofileRefs (r.state k).cpu.external idx :=
    stillMemLoadEq (s0.still.trans s1.still) (ofileAddr idx) 32 (by omega)
  have hrcx2 : reg (stage r (k + 3)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64 :=
    s2.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hrefs2)
  obtain ⟨s3, hf3⟩ := test32SelfStep o s2.dest 0xc9 rfl rfl b2021ed
  have hzf3 : cc (stage r (k + 4)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 0#32) := by
    rw [hf3]; change decide ((reg (stage r (k + 3)) 1).setWidth 32 = 0#32) = _
    rw [hrcx2, lo_of_setWidth64]
  have s4 := cond8 o s3.dest 4 0x0e (decide (ofileRefs (r.state k).cpu.external idx = 0#32)) hzf3
    b2021ef (by decide)
  have hdest : Reached r (k + 5) root
      (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1) := by
    have hd := s4.dest
    by_cases hz : ofileRefs (r.state k).cpu.external idx = 0#32
    · rw [decide_eq_true hz] at hd; rw [ite_eq_left hz]; exact hd
    · rw [decide_eq_false hz] at hd; rw [ite_eq_right hz]; exact hd
  refine ⟨hdest, ?_, ?_, ?_, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still⟩
  · rw [s4.regs, s3.regs, s2.other 0 (by decide), hra1]
  · rw [s4.regs, s3.regs, hrcx2]
  · intro j j0 j1
    rw [s4.regs, s3.regs, s2.other j j1, s1.other j j0, s0.other j j0]

private structure OfileDec (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 9) root (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff)
  rax : reg (stage r (k + 9)) 0 = num idx.val + (num idx.val <<< 1) + 0
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → reg (stage r (k + 9)) j = reg (stage r k) j
  flow : Flow r k (k + 9) (OfileBytes idx)
  refs : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1
  kind : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx
  link : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem ofile_put_step_dec (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hpos : ofileRefs (r.state k).cpu.external idx ≠ 0#32) :
    OfileDec r k root idx := by
  have hb := ofileAddr_bounds idx
  have e := ofile_put_entry o h live harg
  have hd5 : Reached r (k + 5) root 0x2021f1 := by simpa [hpos] using e.dest
  have s5 := lea64Step o hd5 0x48 (by decide) 2 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021f1
  have hrdx6 : reg (stage r (k + 6)) 2 = ofileAddr idx :=
    s5.val.trans (by change (reg (stage r (k + 5)) 0 <<< 3) + (0x211d60#32).signExtend 64 = _; rw [e.rax]; exact ofile_index_addr idx)
  obtain ⟨s6, hf6⟩ := dec32Step o s5.dest 0xc9 rfl rfl b2021f9
  have hrcx7 : lo (stage r (k + 7)) 1 = ofileRefs (r.state k).cpu.external idx - 1 := by
    have hv : reg (stage r (k + 7)) 1 = (lo (stage r (k + 6)) 1 - 1).setWidth 64 := s6.val
    unfold lo; rw [hv, lo_of_setWidth64]
    unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
  have hzf7 : cc (stage r (k + 7)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hf6]; change condHolds 4 (decSpec _ (lo (stage r (k + 6)) 1)).2 = _
    rw [decSpec_zf]
    have hlo6 : lo (stage r (k + 6)) 1 = ofileRefs (r.state k).cpu.external idx := by
      unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
    rw [hlo6]
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [h1]; decide
    · rw [decide_eq_false h1, decide_eq_false]
      intro hsub
      exact h1 (by have h := congrArg (· + 1) hsub; rw [BitVec.sub_add_cancel] at h; exact h.trans (by decide))
  have live7 : LiveTables (r.state (k + 7)).cpu.external :=
    live.flow (P := fun _ => False) (.plain ((e.still.trans s5.still).trans s6.still))
  have eq7 : (AddrMode.base 2 .none).addr (stage r (k + 7)) (0x2021fb + num (2 + 0)) = ofileAddr idx := by
    change reg (stage r (k + 7)) 2 + 0 = ofileAddr idx
    rw [s6.other 2 (by decide), hrdx6]; exact BitVec.add_zero _
  obtain ⟨hr8, hregs8, hfl8, hflow8, hafter8⟩ := store32LowStep (P := OfileBytes idx) o s6.dest 1
    (.base 2 .none) (by decide) rfl rfl b2021fb eq7
    (live7.writable (by omega) (by omega)) (by omega) (fun j hj => by
      have := ofileStoreMask idx 0 4 (by decide) j hj
      simpa [BitVec.add_zero] using this)
  have hzf8 : cc (stage r (k + 8)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hfl8]; exact hzf7
  have s8 := cond8 o hr8 4 0x01 (decide (ofileRefs (r.state k).cpu.external idx = 1#32)) hzf8
    b2021fd (by decide)
  have hd9 : Reached r (k + 9) root
      (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff) := by
    have hd := s8.dest
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [decide_eq_true h1] at hd; rw [ite_eq_left h1]; exact hd
    · rw [decide_eq_false h1] at hd; rw [ite_eq_right h1]; exact hd
  have flPre : Flow r k (k + 7) (OfileBytes idx) := Flow.plain ((e.still.trans s5.still).trans s6.still)
  have flAll : Flow r k (k + 9) (OfileBytes idx) := (flPre.trans hflow8).trans (.plain s8.still)
  have hrefs8 : ofileRefs (r.state (k + 8)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    have := memLoad_after_store_self hafter8 (by omega) (by decide) (by decide)
    rw [this]; exact hrcx7
  have hrefs9 : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    rw [stillMemLoadEq s8.still (ofileAddr idx) 32 (by omega)]
    exact hrefs8
  have hkind9 : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [stillMemLoadEq s8.still (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile4_toNat]; omega) (by omega)
      (.inr (by rw [ofile4_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)
  have hlink9 : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx := by
    unfold ofileIdx
    rw [stillMemLoadEq s8.still (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile8_toNat]; omega) (by omega)
      (.inr (by rw [ofile8_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)
  refine ⟨hd9, ?_, ?_, flAll, hrefs9, hkind9, hlink9⟩
  · rw [s8.regs, hregs8, s6.other 0 (by decide), s5.other 0 (by decide), e.rax]
  · intro j j0 j1 j2
    rw [s8.regs, hregs8, s6.other j j1, s5.other j j2, e.keep j j0 j1]

private structure FileStart (r : KernelRun) (k : Nat) (root ret sp : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 18) root 0x20225b
  rax : reg (stage r (k + 18)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 18)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64
  rbx : reg (stage r (k + 18)) 3 = ofileAddr idx + 4
  rsp : reg (stage r (k + 18)) 4 = sp - 24
  saved : Words (r.state (k + 18)).cpu.external (sp - 16)
    [reg (stage r k) 3, reg (stage r k) 5, ret]
  keepHigh : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 18)) j = reg (stage r k) j
  flow : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x)
  refs : ofileRefs (r.state (k + 18)).cpu.external idx = 0#32
  link : ofileIdx (r.state (k + 18)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem fileStart (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hfile : ofileKind (r.state k).cpu.external idx = 1#32 ∨
                ofileKind (r.state k).cpu.external idx = 2#32) :
    FileStart r k root ret sp idx := by
  have hb := ofileAddr_bounds idx
  have d := ofile_put_step_dec o h live harg (by rw [hone]; decide)
  have hd9 : Reached r (k + 9) root 0x202200 := by simpa [hone] using d.dest
  have hsp9 : reg (stage r (k + 9)) 4 = sp := (d.keep 4 (by decide) (by decide) (by decide)).trans hsp
  have hrbp9 : reg (stage r (k + 9)) 5 = reg (stage r k) 5 := d.keep 5 (by decide) (by decide) (by decide)
  have hrbx9 : reg (stage r (k + 9)) 3 = reg (stage r k) 3 := d.keep 3 (by decide) (by decide) (by decide)
  have hret9 : Contains (r.state (k + 9)).cpu.external sp ret :=
    flowContains d.flow hret fun j hj ho => by
      have := hret.lo; have := hret.hi; have := small_add (a := sp) (i := j) (by omega)
      unfold OfileBytes RangeMask at ho; omega
  have hsp9Space : Space (r.state (k + 9)).cpu.external sp 3 := flowSpace d.flow hspace
  have stk0 : Stack r (k + 9) 3 [ret] := by
    refine ⟨?_, ?_, True.intro⟩
    · rw [hsp9]; exact hsp9Space
    · rw [hsp9]; exact hret9
  have p0 := push o hd9 rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202200
  have stk1 := stk0.push p0
  have fl0 : Flow r (k + 9) (k + 10) (StackPart sp) := pushFlow p0 (by rw [hsp9]; exact Nat.le_refl _)
  have le10 : (reg (stage r (k + 10)) 4).toNat ≤ sp.toNat := by
    rw [p0.ptr, hsp9]; exact sub8_le hsp9Space.fst (Nat.le_refl _)
  have hd10 : Reached r (k + 10) root 0x202201 := p0.dest
  have p1 := mov64RRStep o hd10 0x48 0xe5 (by decide) rfl b202201
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le11 : (reg (stage r (k + 11)) 4).toNat ≤ sp.toNat := by
    rw [p1.other 4 (by decide)]; exact le10
  have hd11 : Reached r (k + 11) root 0x202204 := p1.dest
  have p2 := push o hd11 rfl stk2.free.fst 0x53 (by unfold PushOpcode; decide) b202204
  have stk3 := stk2.push p2
  have fl2 : Flow r (k + 11) (k + 12) (StackPart sp) := pushFlow p2 le11
  have le12 : (reg (stage r (k + 12)) 4).toNat ≤ sp.toNat := by
    rw [p2.ptr]; exact sub8_le stk2.free.fst le11
  have hd12 : Reached r (k + 12) root 0x202205 := p2.dest
  have p3 := push o hd12 rfl stk3.free.fst 0x50 (by unfold PushOpcode; decide) b202205
  have stk4 := stk3.push p3
  have fl3 : Flow r (k + 12) (k + 13) (StackPart sp) := pushFlow p3 le12
  have flP : Flow r (k + 9) (k + 13) (StackPart sp) :=
    ((fl0.trans (.plain p1.still)).trans fl2).trans fl3
  have hrsp13 : reg (stage r (k + 13)) 4 = sp - 24 := by
    rw [p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp9]
    apply BitVec.eq_of_toNat_eq
    have c1 := sub8Bound hsp9Space.fst
    have c2 := sub8Bound hsp9Space.rest.fst
    have c3 := sub8Bound hsp9Space.rest.rest.fst
    have hlo3 := hsp9Space.rest.rest.fst.lo
    have hhi := hret.hi
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 - 8 = sp.toNat - 24
    omega
  have hrax13 : reg (stage r (k + 13)) 0 = num idx.val + (num idx.val <<< 1) + 0 := by
    rw [p3.regs 0 (by decide), p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide), d.rax]
  have hrbx11 : reg (stage r (k + 11)) 3 = reg (stage r k) 3 := by
    rw [p1.other 3 (by decide), p0.regs 3 (by decide), hrbx9]
  have hsaved13 : Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    have w4 := stk4.words
    rw [hrsp13] at w4
    have hstep : sp - 24 + 8 = sp - 16 := by
      have c1 := sub8Bound hsp9Space.fst
      have c2 := sub8Bound hsp9Space.rest.fst
      have c3 := sub8Bound hsp9Space.rest.rest.fst
      have hlo3 := hsp9Space.rest.rest.fst.lo; have hhi := hret.hi
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega
    have wr := w4.rest
    rw [hstep] at wr
    change Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r (k + 11)) 3, reg (stage r (k + 9)) 5, ret] at wr
    rw [hrbx11, hrbp9] at wr
    exact wr
  have hd13 : Reached r (k + 13) root 0x202206 := p3.dest
  have s13 := lea64Step o hd13 0x48 (by decide) 3 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b202206
  have hrbx14 : reg (stage r (k + 14)) 3 = ofileAddr idx + 4 :=
    s13.val.trans (by change (reg (stage r (k + 13)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _; rw [hrax13]; exact ofile_kind_addr idx)
  have eq14 : (AddrMode.abs (some 0) 3 0x211d64).addr (stage r (k + 14)) (0x20220e + num (2 + 5)) =
      ofileAddr idx + 4 := by
    change (reg (stage r (k + 14)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _
    rw [s13.other 0 (by decide), hrax13]; exact ofile_kind_addr idx
  have flTo14 : Flow r k (k + 14) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain s13.still)
  have live14 : LiveTables (r.state (k + 14)).cpu.external := live.flow flTo14
  have hd14 : Reached r (k + 14) root 0x20220e := s13.dest
  have s14 := load32LowStep o hd14 1 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b20220e eq14
    (live14.backed (by rw [ofile4_toNat]; omega) (by rw [ofile4_toNat]; omega))
  have hkind14 : ofileKind (r.state (k + 14)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [flowMemLoadEq (flP.trans (.plain s13.still)) (ofileAddr idx + 4) 32
      (by rw [ofile4_toNat]; omega) (fun j hj hs => by
        have := hs.1
        have h1 := ofile4_toNat idx
        have h2 := small_add (a := ofileAddr idx + 4) (i := j) (by omega); omega)]
    exact d.kind
  have hrcx15 : reg (stage r (k + 15)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64 :=
    s14.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hkind14)
  have hd15 : Reached r (k + 15) root 0x202215 := s14.dest
  have s15 := lea32Step o hd15 2 (.base 1 (.d8 0xff)) (by decide) rfl rfl b202215
  have hrdx16 : lo (stage r (k + 16)) 2 = ofileKind (r.state k).cpu.external idx + 0xffffffff#32 := by
    have hv : reg (stage r (k + 16)) 2 = ((reg (stage r (k + 15)) 1 + (0xff#8).signExtend 64).setWidth 32).setWidth 64 := s15.val
    unfold lo; rw [hv, lo_of_setWidth64, hrcx15]
    apply BitVec.eq_of_toNat_eq
    have hk := (ofileKind (r.state k).cpu.external idx).isLt
    have hse : ((0xff#8).signExtend 64).toNat = 18446744073709551615 := by
      have h1 : ((0xff#8).signExtend 64).toInt = (0xff#8).toInt := BitVec.toInt_signExtend_of_le (by decide)
      have h2 : (0xff#8).toInt = -1 := by decide
      rw [h2, BitVec.toInt_eq_toNat_cond] at h1
      have hlt := ((0xff#8).signExtend 64).isLt
      by_cases hc : 2 * ((0xff#8).signExtend 64).toNat < 2^64
      · rw [ite_eq_left hc] at h1; omega
      · rw [ite_eq_right hc] at h1; omega
    have hff : (0xffffffff#32).toNat = 4294967295 := rfl
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add,
      hse, hff, Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat < 2^64)]
    by_cases hz : (ofileKind (r.state k).cpu.external idx).toNat = 0
    · rw [hz]
    · have h1 : (ofileKind (r.state k).cpu.external idx).toNat + 18446744073709551615 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^64 := by omega
      have h2 : (ofileKind (r.state k).cpu.external idx).toNat + 4294967295 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^32 := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat - 1 < 2^64)]
  have hd16 : Reached r (k + 16) root 0x202218 := s15.dest
  obtain ⟨s16, hf16⟩ := cmp32Imm8Step o hd16 0xfa 2 rfl rfl b202218
  have hcf17 : cc (stage r (k + 17)) 2 = true := by
    rw [cc, hf16]; change condHolds 2 (cmpSpec (lo (stage r (k + 16)) 2) ((2#8).signExtend 32)) = true
    rw [hrdx16, ofile_kind_file_cond]
    exact decide_eq_true hfile
  have hd17 : Reached r (k + 17) root 0x20221b := s16.dest
  have s17 := cond8 o hd17 2 0x3e true hcf17 b20221b (by decide)
  have st13_18 : Still r (k + 13) (k + 18) :=
    ((s13.still.trans s14.still).trans (s15.still.trans s16.still)).trans s17.still
  have fl18 : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain st13_18)
  refine ⟨s17.dest, ?_, ?_, ?_, ?_, hsaved13.above (.plain st13_18.frame), ?_, fl18, ?_, ?_⟩
  · rw [s17.regs, s16.regs, s15.other 0 (by decide), s14.other 0 (by decide), s13.other 0 (by decide), hrax13]
  · rw [s17.regs, s16.regs, s15.other 1 (by decide), hrcx15]
  · rw [s17.regs, s16.regs, s15.other 3 (by decide), s14.other 3 (by decide), hrbx14]
  · rw [s17.regs, s16.regs, s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), hrsp13]
  · intro j hc j3 j4 j5
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j2 : j ≠ 2 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s17.regs, s16.regs, s15.other j j2, s14.other j j1, s13.other j j3,
      p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4, d.keep j j0 j1 j2]
  · unfold ofileRefs
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx) 32 (by omega) (fun j hj hs => by
      have := hs.1; have := small_add (a := ofileAddr idx) (i := j) (by omega); omega)]
    change ofileRefs (r.state (k + 9)).cpu.external idx = 0#32
    rw [d.refs, hone]; rfl
  · unfold ofileIdx
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx + 8) 32
      (by rw [ofile8_toNat]; omega) (fun j hj hs => by
        have := hs.1; have h1 := ofile8_toNat idx
        have h2 := small_add (a := ofileAddr idx + 8) (i := j) (by omega); omega)]
    exact d.link

private theorem ofile_put_epilogue (o : Ordinary r) (h : Reached r k root 0x2022ad)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {rbx0 rbp0 : Word}
    (hrbx : reg (stage r k) 3 = ofileAddr idx + 4)
    (hrsp : reg (stage r k) 4 = sp - 24)
    (hsp_lo : 0x1200000 + 24 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hsaved : Words (r.state k).cpu.external (sp - 16) [rbx0, rbp0, ret])
    (hlow : ret.toNat < 2^32) :
    Reached r (k + 5) root ret ∧
    reg (stage r (k + 5)) 4 = sp + 8 ∧
    reg (stage r (k + 5)) 3 = rbx0 ∧
    reg (stage r (k + 5)) 5 = rbp0 ∧
    (∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 5)) j = reg (stage r k) j) ∧
    Flow r k (k + 5) (OfileBytes idx) ∧
    ofileKind (r.state (k + 5)).cpu.external idx = 0#32 ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 5)).cpu.external[x]? =
      (memStore (r.state k).cpu.external (ofileAddr idx + 4) 0#32)[x]?) := by
  have hb := ofileAddr_bounds idx
  have ha4 : (ofileAddr idx + 4).toNat = (ofileAddr idx).toNat + 4 := ofile4_toNat idx
  have eq0 : (AddrMode.base 3 .none).addr (stage r k) (0x2022ad + num (6 + 0)) = ofileAddr idx + 4 := by
    change reg (stage r k) 3 + 0 = ofileAddr idx + 4
    rw [hrbx]; exact BitVec.add_zero _
  obtain ⟨hr1, hregs1, hflow1, hafter1⟩ := store32ImmStep (P := OfileBytes idx) o h
    (.base 3 .none) (by decide) rfl rfl 0#32 b2022ad eq0
    (live.writable (by omega) (by omega)) (by omega)
    (fun j hj => ofileStoreMask idx 4 4 (by decide) j hj)
  have s1 := add64Imm8Step o hr1 0x48 0xc4 8 (by decide) rfl rfl b2022b3
  have hrsp2 : reg (stage r (k + 2)) 4 = sp - 16 :=
    s1.val.trans (by
      change reg (stage r (k + 1)) 4 + (8#8).signExtend 64 = sp - 16
      rw [hregs1 4, hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega)
  have fl02 : Flow r k (k + 2) (OfileBytes idx) := hflow1.trans (.plain s1.still)
  have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
  have hadd16 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp16, hsp8]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have hadd8 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have hsaved2 : Words (r.state (k + 2)).cpu.external (sp - 16) [rbx0, rbp0, ret] := by
    have keepC : ∀ a w, Contains (r.state k).cpu.external a w →
        Contains (r.state (k + 2)).cpu.external a w := fun a w hc =>
      flowContains fl02 hc fun j hj ho => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        unfold OfileBytes RangeMask at ho; omega
    exact ⟨keepC _ _ hsaved.1, keepC _ _ hsaved.2.1, keepC _ _ hsaved.2.2.1, True.intro⟩
  have s2 := pop o s1.dest hrsp2 hsaved2.1 0x5b (by unfold PopOpcode; decide) (by decide) b2022b7
  have hrsp3 : reg (stage r (k + 3)) 4 = sp - 8 := s2.ptr.trans hadd16
  have hrbpC3 : Contains (r.state (k + 3)).cpu.external (sp - 8) rbp0 := by
    have := hsaved2.2.1.move s2.below; rwa [hadd16] at this
  have s3 := pop o s2.dest hrsp3 hrbpC3 0x5d (by unfold PopOpcode; decide) (by decide) b2022b8
  have hrsp4 : reg (stage r (k + 4)) 4 = sp := s3.ptr.trans hadd8
  have hretC4 : Contains (r.state (k + 4)).cpu.external sp ret := by
    have := (hsaved2.2.2.1.move s2.below).move s3.below
    rw [hadd16, hadd8] at this; exact this
  have s4 := leave o s3.dest hrsp4 hretC4 hlow b2022b9
  have st15 : Still r (k + 1) (k + 5) := ((s1.still.trans s2.still).trans s3.still).trans s4.still
  refine ⟨s4.dest, s4.val, ?_, ?_, ?_, hflow1.trans (.plain st15), ?_, ?_⟩
  · exact (s4.other 3 (by decide)).trans ((s3.regs 3 (by decide) (by decide)).trans s2.val)
  · exact (s4.other 5 (by decide)).trans s3.val
  · intro j j3 j4 j5
    rw [s4.other j j4, s3.regs j j5 j4, s2.regs j j3 j4, s1.other j j4, hregs1 j]
  · unfold ofileKind
    rw [stillMemLoadEq st15 (ofileAddr idx + 4) 32 (by omega)]
    exact memLoad_after_store_self hafter1 (by omega) (by decide) (by decide)
  · intro x xlo
    rw [st15.frame x xlo, hafter1 x xlo]

theorem dropInode (o : Ordinary r) (h : Reached r k root p)
    (ptr : R r k 4 = sp) (room : Space (M r k) sp 2)
    (di : R r k 7 = num i.val) (live : RamLive (M r k)) (bb : BlockBounds (M r k) i)
    (rel : BitVec 32) (b : Slice p [0x48,0x69,0xc7,0x68,0x20,0,0])
    (c : Slice (p+7) [0xff,0x88,0,0x2b,0x22,0])
    (d : Slice (p+13) (encodeCallRel32 rel))
    (target : branchTarget (p+13) 5 (rel.signExtend 64) = 0x2032e0)
    (low : (p+18).toNat < 2^32) :
    ∃ l, Reached r l root (p+18) ∧ (∀ z, callee z → R r l z = R r k z) ∧
      Flow r k l (PutWrites sp i) ∧ D r (k+3) (inoField i 32) 32 = D r k (inoField i 32) 32 - 1 ∧
      InodePutResult r (k+3) l root (p+18) (sp-8) i := by
  have mul := imul64Imm32Step o h 0x48 0xc7 (by decide) rfl 0x2068 b
  have ax : R r (k+1) 0 = num (8296*i.val) := mul.val.trans (by
    change BitVec.ofInt 64 ((R r k 7).toInt * ((0x2068#32).signExtend 64).toInt) = _
    rw [di,inoScale])
  have num32 := inoNat i (off := 32) (by decide)
  have e : (AddrMode.base 0 (.d32 0x222b00)).addr (stage r (k+1)) (p+7+6) = inoField i 32 := by
    change R r (k+1) 0 + 0x222b00 = _
    rw [ax]; exact inoDisp i 32
  have lv := live.flow (P := fun _ => False) (.plain mul.still)
  obtain ⟨d2,r2,_,f2,v2⟩ := decMem32Step o mul.dest (.base 0 (.d32 0x222b00))
    (by decide) rfl rfl c e (lv.wr (by omega) (by omega)) (by omega) (fieldMask _ 4 (by omega))
  have h2 : Reached r (k+2) root (p+13) := by
    rw [show p+13 = p+7+6 by rw [BitVec.add_assoc]; rfl]; exact d2
  have ptr2 : reg (stage r (k+2)) 4 = sp := (r2 4).trans ((mul.other 4 (by decide)).trans ptr)
  have space := flowSpace f2 (flowSpace (P := fun _ => False) (.plain mul.still) room)
  have call2 := call o h2 (by rw [ptr2]) space.fst rel d (by rw [target]; decide)
  rw [target,show p+13+5 = p+18 by rw [BitVec.add_assoc]; rfl] at call2
  have f3 : Flow r (k+2) (k+3) (StackPart sp) := Flow.push call2 (sub8Bound space.fst)
  have f := (Flow.plain mul.still).trans (f2.join f3)
  have arg : lo (stage r (k+3)) 7 = BitVec.ofNat 32 i.val := by
    unfold lo
    rw [call2.regs 7 (by decide),r2,mul.other 7 (by decide)]
    change (R r k 7).setWidth 32 = _
    rw [di]
    exact (congrArg (BitVec.setWidth 32) (ofNat32_setWidth64 (n := i.val) (by omega)).symm).trans
      (lo_of_setWidth64 _)
  have bb3 : BlockBounds (M r (k+3)) i := by
    intro j hj
    have bn := blockNat i hj
    have eq := flowMemLoadEq f (inoBlock i j) 32 (by omega) (by
      intro x hx
      unfold RangeMask StackPart
      rw [small_add (by omega)]
      omega)
    exact Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat eq)) (bb j hj)
  obtain ⟨l,back⟩ := ramfs_inode_put o call2.dest call2.ptr ⟨call2.keep space.fst,call2.top⟩
    (flowSpace f3 space.rest) low arg (live.flow f) (fun _ => bb3)
  have node := back.1
  refine ⟨l,node.dest,?_,?_,?_,back⟩
  · intro z hc
    by_cases hz : z = 4
    · subst z
      exact node.rsp.trans ((BitVec.sub_add_cancel sp 8).trans ptr.symm)
    exact (node.callee z hc hz).trans ((call2.regs z hz).trans ((r2 z).trans (mul.other z (cSafe hc).1)))
  · apply (f.join node.flow).allow
    intro x hx
    have := sub8Bound space.fst
    unfold PutWrites StackPart InodeWrites InodeBytes BitmapBytes RangeMask at hx
    unfold PutWrites StackPart InodeWrites InodeBytes BitmapBytes
    omega
  · have self := memLoad_after_store_self v2 (by omega) (by decide) (by decide)
    have same := flowMemLoadEq f3 (inoField i 32) 32 (by omega) (by
      intro x hx
      unfold StackPart
      rw [small_add (by omega)]
      omega)
    exact (same.trans self).trans (congrArg (· - 1) (stillMemLoadEq mul.still _ 32 (by omega)))

def FileLink (m : Ram) (idx : Fin 128) :=
  RamLive m ∧ ∃ i : Fin 256, ofileIdx m idx = BitVec.ofNat 32 i.val ∧ BlockBounds m i

def ValidRamfsLinks (r : KernelRun) (root : Word) :=
  ∀ (k : Nat) (idx : Fin 128), Reached r k root 0x2021e0 →
    lo (stage r k) 7 = BitVec.ofNat 32 idx.val → ofileRefs (M r k) idx = 1 →
    (ofileKind (M r k) idx = 1 ∨ ofileKind (M r k) idx = 2) → FileLink (M r k) idx

theorem ofile_put_ramfs (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (space : Space (M r k) sp 5)
    (low : ret.toNat < 2^32) (live : LiveTables (M r k)) {idx : Fin 128}
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val) (one : ofileRefs (M r k) idx = 1)
    (kind : ofileKind (M r k) idx = 1 ∨ ofileKind (M r k) idx = 2)
    (valid : FileLink (M r k) idx) :
    ∃ l, OfilePutResult r k l root ret sp (fun x => StackPart sp x ∨ OfileBytes idx x ∨ RamfsBytes x) ∧
      ofileRefs (M r l) idx = 0 ∧ ofileKind (M r l) idx = 0 := by
  obtain ⟨rl,i,index,bb⟩ := valid
  have sl := fileStart o h ptr top (space.limit (by decide)) live arg one kind
  have hb := ofileAddr_bounds idx
  have eq : (AddrMode.abs (some 0) 3 0x211d68).addr (stage r (k+18)) 0x202262 = ofileAddr idx + 8 := by
    change (reg (stage r (k+18)) 0 <<< 3) + 0x211d68 = _
    rw [sl.rax]; exact ofile_link_addr idx
  have mv := load32LowStep o sl.dest 7 (.abs (some 0) 3 0x211d68) (by decide) rfl rfl b20225b eq
    ((live.flow sl.flow).backed (by rw [ofile8_toNat]; omega) (by rw [ofile8_toNat]; omega))
  have di : R r (k+19) 7 = num i.val := mv.val.trans (by
    rw [num_word_eq_memLoad32]
    change (ofileIdx (M r (k+18)) idx).setWidth 64 = _
    rw [sl.link,index,ofNat32_setWidth64 (by omega)])
  have c1 := sub8Bound space.fst
  have c2 := sub8Bound space.rest.fst
  have c3 := sub8Bound space.rest.rest.fst
  have bot := space.rest.rest.fst.lo
  have hi := top.hi
  have a24 : (sp-24).toNat = sp.toNat-24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have a16 : (sp-16).toNat = sp.toNat-16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have sub : sp-8-8-8 = sp-24 := by
    apply BitVec.eq_of_toNat_eq
    rw [a24,sub8_toNat (by omega),sub8_toNat (by omega),sub8_toNat (by omega)]
    omega
  have f19 := sl.flow.trans (.plain mv.still)
  have sp19 := flowSpace f19 space.rest.rest.rest
  rw [sub] at sp19
  have bb19 : BlockBounds (M r (k+19)) i := by
    intro j hj
    have bn := blockNat i hj
    have e := flowMemLoadEq f19 (inoBlock i j) 32 (by omega) (by
      intro x hx
      unfold StackPart OfileBytes RangeMask
      rw [small_add (by omega)]
      omega)
    exact Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat e)) (bb j hj)
  obtain ⟨l,back,kept,ff,_,_⟩ := dropInode o mv.dest
    ((mv.other 4 (by decide)).trans sl.rsp) sp19 di (rl.flow f19) bb19 0x106c
    b202262 b202269 b20226f (by decide) (by decide)
  have jmp := jump8 o back 0x37 b202274 (by decide)
  have f := ((Flow.plain mv.still).trans ff).trans (.plain jmp.still)
  have save : Words (M r (l+1)) (sp-16) [R r k 3,R r k 5,ret] := sl.saved.above (by
    intro x ge lt
    refine f.frame x (.inl lt) ?_
    rintro (s|u)
    · have := s.2; omega
    · have := inodeBelow i x u; omega)
  have endkeep : ∀ z, callee z → reg (stage r (l+1)) z = reg (stage r (k+18)) z :=
    fun z hc => (jmp.regs z).trans ((kept z hc).trans (mv.other z (cSafe hc).2.2.2.2))
  obtain ⟨dest,stack,rbx,rbp,keep,g,k0,after⟩ := ofile_put_epilogue o jmp.dest
    ((live.flow sl.flow).flow f) ((endkeep 3 (by unfold callee; decide)).trans sl.rbx)
    ((endkeep 4 (by unfold callee; decide)).trans sl.rsp) (by omega) hi save low
  refine ⟨_,⟨dest,stack,?_,?_⟩,?_,k0⟩
  · intro z hc z4
    by_cases z3 : z = 3
    · subst z; exact rbx
    by_cases z5 : z = 5
    · subst z; exact rbp
    exact (keep z z3 z4 z5).trans ((endkeep z hc).trans (sl.keepHigh z hc z3 z4 z5))
  · apply ((sl.flow.join f).join g).allow
    intro x hx
    rcases hx with ((s|b)|(s|u))|b
    · exact .inl s
    · exact .inr (.inl b)
    · exact .inl ⟨s.1,by have := s.2; omega⟩
    · exact .inr (.inr (inodeWrites_ramfs u))
    · exact .inr (.inl b)
  · have ov := ofile4_toNat idx
    refine (memLoad_after_store_disjoint 32 after (a := ofileAddr idx) (by omega) (by omega)
      (by omega)).trans (Eq.trans ?_ sl.refs)
    apply flowMemLoadEq f _ _ (by omega)
    intro x hx
    exact putWrites_offTables (by rw [small_add (by omega)]; omega)

theorem ofilePutNonPipe_discharged (o : Ordinary r) (links : ValidRamfsLinks r root)
    {depth : Nat} (deep : 5 ≤ depth) : OfilePutNonPipe r root depth := by
  intro k ret sp idx h ptr top space low live arg one kind
  obtain ⟨l,res,zero,_⟩ := ofile_put_ramfs o h ptr top (space.limit deep) low live arg one kind
    (links k idx h arg one kind)
  exact ⟨l,res,zero⟩

theorem ofile_put_any_verified {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp depth) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hvalid : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root) :
    ∃ l, OfilePutResult r k l root ret sp (OfilePutMask sp idx) ∧
      PipeIdxValid (r.state l).cpu.external :=
  ofile_put_any (by omega : 3 ≤ depth) o h hsp hret hspace hlow live harg hvalid
    (ofilePutNonPipe_discharged o links hdepth)

theorem sys_close_any_verified {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root) :
    ∃ l,
      SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot) ∧
      fdOfile (r.state l).cpu.external slot fd = 0 ∧
      fdFlags (r.state l).cpu.external slot fd = 0#8 ∧
      (∀ s' j', (s' ≠ slot ∨ j' ≠ fd) →
        fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
      PipeIdxValid (r.state l).cpu.external :=
  sys_close_any (by omega : 3 ≤ depth) o h hsp hret hspace hlow live hproc hfd hof hpv
    (ofilePutNonPipe_discharged o links hdepth)

theorem fd_close_all_verified {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32,
        fdOfile (r.state l).cpu.external slot j = 0 ∧
        fdFlags (r.state l).cpu.external slot j = 0#8) ∧
      (∀ s' : Fin 16, s' ≠ slot → ∀ j : Fin 32,
        fdOfile (r.state l).cpu.external s' j = fdOfile (r.state k).cpu.external s' j ∧
        fdFlags (r.state l).cpu.external s' j = fdFlags (r.state k).cpu.external s' j) ∧
      PipeIdxValid (r.state l).cpu.external :=
  fd_close_all (by omega : 3 ≤ depth) o h hsp hret hspace hlow live hproc hvalid hpv
    (ofilePutNonPipe_discharged o links hdepth)

theorem fd_close_on_exec_verified {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202310)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32,
        if (fdFlags (r.state k).cpu.external slot j &&& 3#8) ≠ 0#8 then
          fdOfile (r.state l).cpu.external slot j = 0 ∧ fdFlags (r.state l).cpu.external slot j = 0#8
        else
          fdOfile (r.state l).cpu.external slot j = fdOfile (r.state k).cpu.external slot j ∧
          fdFlags (r.state l).cpu.external slot j = fdFlags (r.state k).cpu.external slot j) ∧
      (∀ s' : Fin 16, s' ≠ slot → ∀ j : Fin 32,
        fdOfile (r.state l).cpu.external s' j = fdOfile (r.state k).cpu.external s' j ∧
        fdFlags (r.state l).cpu.external s' j = fdFlags (r.state k).cpu.external s' j) ∧
      PipeIdxValid (r.state l).cpu.external :=
  fd_close_on_exec (by omega : 3 ≤ depth) o h hsp hret hspace hlow live hproc hvalid hpv
    (ofilePutNonPipe_discharged o links hdepth)

theorem fd_close_all_preserves_confined_verified {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root)
    (hconf : ConfinedFds (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, fdOfile (r.state l).cpu.external slot j = 0) ∧
      ConfinedFds (r.state l).cpu.external :=
  fd_close_all_preserves_confined (by omega : 3 ≤ depth) o h hsp hret hspace hlow live hproc hvalid hpv
    (ofilePutNonPipe_discharged o links hdepth) hconf

end Channel
end JobChannel.HTTPS.Agent.Low
