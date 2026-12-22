import Kernel.Proofs.FamilyPathsResolveScanLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def setupRam (y : View) (s : Addr) (cur : BitVec 32) : Ram :=
  memStore (memStore (memStore y.ram (s+104) y.regs[0]) (s+128) cur) (s+135) (y.regs[11].setWidth 8)

variable {y : View} {s a : Addr} {cur : BitVec 32}

theorem nameField_one : nameField 1 = 0x224b70#64 := by decide

theorem scan_setup (pc : y.pc = 0x2040f5) (st : Stack s) (bp : y.regs[5] = s+176)
    (sp : y.regs[4] = s+80) (r8 : y.regs[8] = cur.setWidth 64) (nm : y.regs[3] = a)
    (r10 : y.regs[10] = 1) :
    Cert 6 y (LHead (setupRam y s cur) s (y.regs[11].setWidth 8) cur a y.regs[12] y.regs[13] 1) := by
  have p104 := frame104 s
  have p128 := frame128 s
  have p135 := frame135 s
  apply Cert.atPc pc
  slot_step ip2040f5 with []
  slot_step ip2040fc with []
  slot_step ip204102 with [bp,p104]
  · exact st.area.sub 104 8 (by decide)
  slot_step ip204106 with [Direct.Form.store32X,bp,p128,r8,zext32_low]
  · exact st.area.sub 128 4 (by decide)
  slot_step ip20410a with [Direct.Form.store8X,bp,p135]
  · exact st.area.sub 135 1 (by decide)
  slot_step ip20410e with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [nameField_one]
  · simp
    decide
  · simp [r8]
  · simp [nm]
  · simp [sp]
  · simp [bp]
  · simp [r10]
  · simp
  · simp [setupRam]
    exact Frame.refl _
  · simp
  · simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
