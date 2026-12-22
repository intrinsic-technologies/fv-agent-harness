import Kernel.Proofs.WordCompareOpenTailSites
import Kernel.Proofs.WordCompareOpenExit
import Kernel.Proofs.FsRecoverySlotFork
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Direct.FsRecovery.Fork (slot_addr flag_addr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

local notation "lm" => KernelLinkMap.pinned
variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {x : View}

def number (j : Fin 128) : BitVec 16 := BitVec.ofNat 16 (j.val + 1)

def cloexec (flags : Addr) : BitVec 8 := ((flags.setWidth 32 >>> 19).setWidth 8) &&& 1

def update (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr) : Ram :=
  memStore (memStore m (fdAddr lm p d) (number j)) (fdAddr lm p d + 2) (cloexec flags)

theorem number_nat (j : Fin 128) : (number j).toNat = j.val+1 :=
  Nat.mod_eq_of_lt (by omega)

theorem inc_number (j : Fin 128) :
    (((bump j.val).setWidth 32 + 1#32).setWidth 16) = number j := by
  apply BitVec.eq_of_toNat_eq
  rw [number_nat]
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem flag_value (flags : Addr) :
    ((((flags.setWidth 32).setWidth 64) >>> 19).setWidth 8 &&& 1#8) = cloexec flags := by
  unfold cloexec
  apply congrArg (fun t : BitVec 8 => t &&& 1#8)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt (show flags.toNat % 2^32 < 2^64 by omega)]

structure Post (x : View) (p : Fin 16) (d : Fin 32) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = 0x203efe
  ax : y.regs[0] = bump d.val
  keep : KeepsRegs [0,1,3] x.regs y.regs
  ram : y.ram = update x.ram p d j x.regs[3]

theorem run (pc : x.pc = 0x203eac) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Transport.proc lm p) (idx : x.regs[0] = bump j.val)
    (fd : memLoad x.ram 0x123fed8 64 = BitVec.ofNat 64 d.val) :
    Cert 8 x (Post x p d j) := by
  have slot := FsRecovery.Fork.slot p d
  have word : memLoad x.ram 0x123fed8#64 64 = BitVec.ofNat 64 d.val := fd
  apply Cert.atPc pc
  slot_step ip203eac with [idx]
  slot_step ip203eae with [bp,word]
  · slot_guard [bp]
  slot_step ip203eb2 with [Fcntl.store16X,proc,word,slot_addr]
  · simpa using slot.sub 0 2 (by decide)
  slot_step ip203ebb with [Direct.FsRecovery.Inode.shr32,Direct.FsRecovery.Inode.shr_value]
  slot_step ip203ebe with [andBL,Direct.PrepParams.byteAlu,Direct.UserMap.and_value]
  slot_step ip203ec1 with [proc,flag_addr,Direct.PrepParams.low_byte,Direct.UserMap.and_value]
  · exact slot.sub 2 1 (by decide)
  slot_step ip203ec9 with []
  refine Cert.jump ip203ecc 0x203efe (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [bump]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [update,inc_number,flag_value] <;> rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
