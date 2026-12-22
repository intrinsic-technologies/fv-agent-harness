import Harness.Proofs.PipeScalarSteps

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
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

open _root_.JobChannel.Harness
variable {j : Nat} {d : Pipe}
theorem cut32 (i : Nat) : (num i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem widened (h : i ≤ 16384) : (BitVec.ofNat 32 i).setWidth 64 = num i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,num_small h]
  omega

theorem sum32 (h : i+j ≤ 16384) :
    ((num i).setWidth 32 + (num j).setWidth 32).setWidth 64 = num (i+j) := by
  rw [cut32,cut32,← BitVec.ofNat_add,widened h]

theorem mask (i : Nat) :
    ((num i).setWidth 32 &&& 4095).setWidth 64 = num (i % chunkMax) := by
  apply BitVec.eq_of_toNat_eq
  rw [cut32,BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ofNat]
  change ((i % 2^32 &&& (2^12 - 1)) % 2^64) = (i % 4096) % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem maskedSum (i j : Nat) :
    (((((num i + (num j <<< 0) + 0).setWidth 32).setWidth 64).setWidth 32)
      &&& 4095).setWidth 64 = num ((i+j) % chunkMax) := by
  erw [BitVec.shiftLeft_zero,BitVec.add_zero,num_add]
  have trunc (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega
  rw [trunc,mask]

def stride (d : Pipe) : Word := num ((Pipes.index d).val * 4120)

theorem scratchAt (i : Nat) : num i + 0x629980 = Pipes.scratch i :=
  BitVec.add_comm _ _

theorem fieldAt (d : Pipe) : stride d + 0x212960 = Pipes.base d :=
  (BitVec.add_comm _ _).trans (num_add 0x212960 _)

theorem cellAt (d : Pipe) (i : Nat) :
    stride d + (num i <<< 0) + 0x212978 = Pipes.cell d i := by
  rw [BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm (num i)]
  change stride d + (num 0x212978 + num i) = _
  rw [num_add,show 0x212978 + i = 0x212960 + (24+i) by omega,← num_add,← BitVec.add_assoc]
  change stride d + 0x212960 + num (24+i) = _
  rw [fieldAt]; rfl

theorem countAt (d : Pipe) : stride d + 0x212970 = Pipes.base d + 16 := by
  rw [←fieldAt,BitVec.add_assoc]
  rfl

theorem headerAt (d : Pipe) : stride d + 0x21296c = Pipes.base d + 12 := by
  rw [←fieldAt,BitVec.add_assoc]
  rfl

theorem prevHead (d : Pipe) :
    Pipes.base d + 16 + 0xfffffffffffffffc = Pipes.base d + 12 := by
  rw [BitVec.add_assoc]
  rfl

theorem truncate8 (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega

theorem byteAt (rd : Backed (stage r k).external.ram x 1) :
    UInt8.ofBitVec (((memLoad (stage r k).external x 8).setWidth 64).setWidth 8) =
      ramReadByte (r.state k).cpu.external x := by
  rw [truncate8,Backed.load (n := 8) rd,stage_ram,memLoad_8]
  rfl

theorem wordAt (rd : Backed (stage r k).external.ram x 4) :
    (memLoad (stage r k).external x 32).toNat =
      (ramReadU32 (r.state k).cpu.external x).toNat := by
  rw [Backed.load (n := 32) rd,stage_ram,Pipes.bits]

theorem wordNum (rd : Backed (stage r k).external.ram x 4) :
    (memLoad (stage r k).external x 32).setWidth 64 =
      num (ramReadU32 (r.state k).cpu.external x).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,wordAt rd,num,BitVec.toNat_ofNat]

end JobChannel.HTTPS.Agent.Low
