import Kernel.Proofs.FamilyPathsResolveDotBranch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {z : View} {v : BitVec 32} {po pd : Addr}

theorem path_end (pc : z.pc = 0x20421b) (r8 : z.regs[8] = v.setWidth 64) (hv : v.toNat < 256)
    (name : NameBuf z.regs[3]) (r14 : z.regs[14] = po) (r15 : z.regs[15] = pd)
    (dirOut : Inside Workspace pd 4) (inoOut : Inside Workspace po 4)
    (_dirLo : 0x1220000 ≤ pd.toNat) (_dirHi : pd.toNat + 4 ≤ 0x1240000)
    (_inoLo : 0x1220000 ≤ po.toNat) (_inoHi : po.toNat + 4 ≤ 0x1240000) :
    Cert 8 z (fun u => u.pc = 0x20423f ∧ u.regs[0] = 0 ∧ u.regs[4] = z.regs[4] ∧
      u.ram = memStore (memStore (memStore z.ram pd (inoParent z.ram v.toNat)) po v)
        z.regs[3] 0#8) := by
  have area := FsRecovery.Inode.inode hv
  apply Cert.atPc pc
  slot_step ip20421b with [Direct.Form.move32X,r8,zext32_low]
  slot_step ip20421e with [scaleV hv]
  slot_step ip204225 with [parentEa]
  · exact (area.sub 24 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip20422b with [Direct.Form.store32X,r15]
  · exact dirOut
  slot_step ip20422e with [Direct.Form.store32X,r14,r8,zext32_low]
  · exact inoOut
  slot_step ip204231 with [Form.legacyStoreImm8]
  · have g : Inside Workspace z.regs[3] 1 := ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
    simpa [View.ea,View.reg,Disp.value] using g
  slot_step ip204234 with []
  refine Cert.jump ip204236 0x20423f (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp,by simp,?_⟩
  simp [inoParent]

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
