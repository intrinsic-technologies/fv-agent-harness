import Kernel.Proofs.ProcessRunReleaseSites
import Kernel.Proofs.ProcessRunExitStack
import Kernel.Proofs.ProcessRunSelect
import Kernel.Proofs.ProcessRunCwd
import Kernel.Proofs.FsRecoveryPutStack

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip200f7d
slot_rule ProcessRun.ip200f80
slot_rule ProcessRun.ip200f85
slot_rule ProcessRun.ip200f8b
slot_rule ProcessRun.ip200f96
slot_rule ProcessRun.ip200f9b
slot_rule ProcessRun.ip200fab
slot_rule ProcessRun.ip200fb8

theorem ip200f7a : Site 0x200f7a (Direct.PrepCert.Form.move32X 0x41 0xf6) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200f88 : Site 0x200f88 (Direct.UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200f8f : Site 0x200f8f (Direct.UserCopy.imul32X 0x44 0xf9 0xb823ee09) :=
  ⟨UserCopy.imul32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200fa1 : Site 0x200fa1 (Form.legacyStoreImm32 (.base 3 (.d32 724)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200fb2 : Site 0x200fb2 (FsRecovery.Close.decMem32 (.base 0 (.d32 0x222b00))) :=
  ⟨FsRecovery.Close.decMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Close.decMem32_local _,by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {x y : View} {a ret : Addr} {status : BitVec 32} {r t : Regs}

structure ExitRegs (i : Fin 16) (status : BitVec 32) (r : Regs) : Prop where
  proc : r[3] = entryAddr i
  statusWord : r[14] = status.setWidth 64
  idx : r[15] = bump i.val

theorem ExitRegs.keep (h : ExitRegs i status r) (k : KeepsRegs [0,1,2,4,6,7] r t) :
    ExitRegs i status t :=
  ⟨(k 3 (by decide) (by decide)).trans h.proc,(k 14 (by decide) (by decide)).trans h.statusWord,
   (k 15 (by decide) (by decide)).trans h.idx⟩

structure CloseEntry (x : View) (i : Fin 16) (a : Addr) (y : View) : Prop where
  pc : y.pc = 0x2022c0
  sp : y.regs[4] = a-8
  arg : y.regs[7] = entryAddr i
  regs : ExitRegs i (x.regs[6].setWidth 32) y.regs
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  ram : y.ram = memStore x.ram (a-8) 0x200f9b#64
  ret : memLoad y.ram (a-8) 64 = 0x200f9b

theorem exit_close_call (pc : x.pc = 0x200f7a) (sp : x.regs[4] = a)
    (arg : x.regs[7] = entryAddr i) (room : Room a 80) :
    Cert 8 x (CloseEntry x i a) := by
  apply Cert.atPc pc
  slot_step ip200f7a with [Direct.PrepCert.Form.move32X]
  slot_step ip200f7d with [arg]
  slot_step ip200f80 with []
  slot_step ip200f85 with [arg]
  slot_step ip200f88 with [Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_step ip200f8b with []
  slot_step ip200f8f with [Direct.UserCopy.imul32X,Direct.UserMap.imul_value]
  refine Cert.call ip200f96 0x2022c0 0x200f9b (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact room.save (by decide)
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp [arg],⟨by simp,by simp,?_⟩,by simp,by simp,by simp,
    by simp [sp],by simp [sp,word64_at]⟩
  simpa [arg] using Direct.UserMap.proc_slot32 i

def dropCwd (m : Ram) (i : Fin 16) (a : Addr) :=
  let t := memStore m (fieldAddr i 724) 0#32
  let f := inodeRefs (cwd m i)
  memStore (memStore t f (memLoad t f 32 - 1)) (a-8) 0x200fbd#64

structure InodeEntry (x : View) (i : Fin 16) (a : Addr) (y : View) : Prop where
  pc : y.pc = 0x2032e0
  sp : y.regs[4] = a-8
  arg : y.regs[7] = (cwd x.ram i).setWidth 64
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  ram : y.ram = dropCwd x.ram i a
  ret : memLoad y.ram (a-8) 64 = 0x200fbd

theorem exit_inode_call (pc : x.pc = 0x200f9b) (sp : x.regs[4] = a)
    (arg : x.regs[3] = entryAddr i) (room : Room a 80) (small : (cwd x.ram i).toNat < 256) :
    Cert 5 x (InodeEntry x i a) := by
  apply Cert.atPc pc
  slot_step ip200f9b with [arg]
  · exact proc_input i (off := 724) (n := 4) (by decide)
  slot_step ip200fa1 with [Form.legacyStoreImm32,Direct.Form.legacyStoreImm32,arg]
  · exact proc_write i (off := 724) (n := 4) (by decide)
  slot_step ip200fab with []
  slot_step ip200fb2 with [FsRecovery.Close.decMem32,Direct.RandomRun.dec_value]
  · exact cwd_area _ small
  refine Cert.call ip200fb8 0x2032e0 0x200fbd (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact room.save (by decide)
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp [cwd,fieldAddr],?_,?_,by simp [sp,word64_at]⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rw [sp]
    rfl

end Kernel.Proofs.Direct.SlotModel.ProcessRun
