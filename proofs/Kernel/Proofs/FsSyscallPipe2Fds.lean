import Kernel.Proofs.FsSyscallPipe2Install
import Kernel.Proofs.ColdGuardSlotFcntlCopy
import Kernel.Proofs.ColdGuardSlotFcntlFlags

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open Kernel.Proofs.Direct.SlotModel.SysSeek.Body (avoid_high)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {U : Fin 4 → Prop}

theorem avoid_fd {a : Addr} {n : Nat} {v : BitVec n} (p : Fin 16)
    (lo : 0x20d210 + 912 * p.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * p.val + 904) :
    Avoids (ReleaseP U) (Write.store a v).journal :=
  Avoids.sub (FsRecovery.Close.avoid_fdArea p lo hi) fun _ hp => FsRecovery.Close.ReleaseAll.of hp

theorem fd_small {f : Nat} (hf : f < 32) : (BitVec.ofNat 64 f).toNat < 32 := by
  simp
  omega

theorem installFirst {y : View} {p : Fin 16} {f0 j1 : Nat} (pc : y.pc = 0x202d97)
    (bp : y.regs[5] = 0x123ff10) (r14 : y.regs[14] = procAddr p)
    (r13 : y.regs[13] = BitVec.ofNat 64 f0) (hf0 : f0 < 32)
    (rd : memLoad y.ram 0x123fee0 32 = BitVec.ofNat 32 j1) (hj1 : j1 < 128) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 5 y (fun z => z.pc = 0x202db1 ∧
      KeepsRegs [0,15] y.regs z.regs ∧
      z.regs[15].toNat = y.regs[15].toNat % 4294967296 / 524288 ∧
      ∃ (A : BitVec 16) (F : BitVec 8),
        z.ram = memStore (memStore y.ram (slotAddr (procAddr p) (BitVec.ofNat 64 f0)) A)
          (Fcntl.flagAddr p (BitVec.ofNat 64 f0)) F ∧
        A.toNat = j1 + 1 ∧ F.toNat = y.regs[15].toNat % 4294967296 / 524288 % 256) := by
  have small := fd_small hf0
  have base := Fcntl.slot_nat p small
  have flagb : (Fcntl.flagAddr p (BitVec.ofNat 64 f0)).toNat =
      (slotAddr (procAddr p) (BitVec.ofNat 64 f0)).toNat + 2 := by
    rw [Fcntl.flag_offset]
    exact addr_sum _ 2 (by omega)
  have b0 : (procAddr p + BitVec.ofNat 64 f0 <<< 2 + 776#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f0).toNat := base
  have b2 : (procAddr p + BitVec.ofNat 64 f0 <<< 2 + 778#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f0).toNat + 2 := by
    rw [show procAddr p + BitVec.ofNat 64 f0 <<< 2 + 778#64 = Fcntl.flagAddr p (BitVec.ofNat 64 f0)
      from rfl,flagb,base]
  have rd' : (memLoad y.ram 19136224#64 32).toNat = j1 := by
    rw [show (19136224#64 : Addr) = 0x123fee0 from rfl,rd]
    simp
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202d97 rfl unchanged) with [Direct.UserAlloc.shr32X]
  slot_avoid_step (mark _ _ ip202d9b rfl unchanged) with [Form.load32,bp]
  all_goals try (slot_guard [bp])
  slot_avoid_step (mark _ _ ip202d9e rfl unchanged) with [Form.inc32]
  slot_avoid_step (mark _ _ ip202da0 rfl unchanged) with [FsRun.Fcntl.store16X,r14,r13]
  · exact Fcntl.slot_word p small
  · exact avoid_fd p (by rw [b0]; omega) (by rw [b0]; omega)
  slot_avoid_step (mark _ _ ip202da9 rfl unchanged) with [Form.store8X,r14,r13]
  · exact Fcntl.flag_inside p small
  · exact avoid_fd p (by rw [b2]; omega) (by rw [b2]; omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,_,_,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [shrSpec,Nat.shiftRight_eq_div_pow] <;> omega
  · simp
    omega
  · simp [shrSpec,Nat.shiftRight_eq_div_pow] <;> omega

theorem installSecond {y : View} {p : Fin 16} {f1 j2 : Nat} (pc : y.pc = 0x202db1)
    (bp : y.regs[5] = 0x123ff10) (r14 : y.regs[14] = procAddr p)
    (r12 : y.regs[12] = BitVec.ofNat 64 f1) (hf1 : f1 < 32)
    (wr : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 j2) (hj2 : j2 < 128) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 4 y (fun z => z.pc = 0x202dc7 ∧
      KeepsRegs [0] y.regs z.regs ∧
      ∃ (B : BitVec 16) (F : BitVec 8),
        z.ram = memStore (memStore y.ram (slotAddr (procAddr p) (BitVec.ofNat 64 f1)) B)
          (Fcntl.flagAddr p (BitVec.ofNat 64 f1)) F ∧
        B.toNat = j2 + 1 ∧ F.toNat = y.regs[15].toNat % 256) := by
  have small := fd_small hf1
  have base := Fcntl.slot_nat p small
  have flagb : (Fcntl.flagAddr p (BitVec.ofNat 64 f1)).toNat =
      (slotAddr (procAddr p) (BitVec.ofNat 64 f1)).toNat + 2 := by
    rw [Fcntl.flag_offset]
    exact addr_sum _ 2 (by omega)
  have b0 : (procAddr p + BitVec.ofNat 64 f1 <<< 2 + 776#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f1).toNat := base
  have b2 : (procAddr p + BitVec.ofNat 64 f1 <<< 2 + 778#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f1).toNat + 2 := by
    rw [show procAddr p + BitVec.ofNat 64 f1 <<< 2 + 778#64 = Fcntl.flagAddr p (BitVec.ofNat 64 f1)
      from rfl,flagb,base]
  have wr' : (memLoad y.ram 19136228#64 32).toNat = j2 := by
    rw [show (19136228#64 : Addr) = 0x123fee4 from rfl,wr]
    simp
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202db1 rfl unchanged) with [Form.load32,bp]
  all_goals try (slot_guard [bp])
  slot_avoid_step (mark _ _ ip202db4 rfl unchanged) with [Form.inc32]
  slot_avoid_step (mark _ _ ip202db6 rfl unchanged) with [FsRun.Fcntl.store16X,r14,r12]
  · exact Fcntl.slot_word p small
  · exact avoid_fd p (by rw [b0]; omega) (by rw [b0]; omega)
  slot_avoid_step (mark _ _ ip202dbf rfl unchanged) with [Form.store8X,r14,r12]
  · exact Fcntl.flag_inside p small
  · exact avoid_fd p (by rw [b2]; omega) (by rw [b2]; omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,_,_,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]
  · simp
    omega
  · simp

theorem outsA {y : View} {f0 f1 : Nat} (pc : y.pc = 0x202dc7) (bp : y.regs[5] = 0x123ff10)
    (r13 : y.regs[13] = BitVec.ofNat 64 f0) (r12 : y.regs[12] = BitVec.ofNat 64 f1)
    (hf0 : f0 < 32) (hf1 : f1 < 32) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 6 y (fun z => z.pc = 0x202dde ∧
      z.regs[2] = 0x123fed8 ∧ z.regs[1] = 8 ∧ z.regs[7] = y.regs[14] ∧ z.regs[6] = y.regs[3] ∧
      KeepsRegs [1,2,6,7] y.regs z.regs ∧
      ∃ (V0 V1 : BitVec 32), z.ram = memStore (memStore y.ram 0x123fed8 V0) 0x123fedc V1 ∧
        V0.toNat = f0 ∧ V1.toNat = f1) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202dc7 rfl unchanged) with [Form.store32X,bp,r13]
  · slot_guard [bp]
  · exact Avoids.sub (avoid_high (by decide) (by decide) (by decide))
      fun _ hp => FsRecovery.Close.ReleaseAll.of hp
  slot_avoid_step (mark _ _ ip202dcb rfl unchanged) with [Form.store32X,bp,r12]
  · slot_guard [bp]
  · exact Avoids.sub (avoid_high (by decide) (by decide) (by decide))
      fun _ hp => FsRecovery.Close.ReleaseAll.of hp
  slot_avoid_step (mark _ _ ip202dcf rfl unchanged) with [Form.lea,bp]
  slot_avoid_step (mark _ _ ip202dd3 rfl unchanged) with [Form.imm32]
  slot_avoid_step (mark _ _ ip202dd8 rfl unchanged) with [Form.move]
  slot_avoid_step (mark _ _ ip202ddb rfl unchanged) with [Form.move]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,_,_,rfl,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]
  · simp
    omega
  · simp
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
