import Kernel.Proofs.IngressRunSlot
import Kernel.Proofs.IngressRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2097bd : Site 0x2097bd (Direct.Borrow.and32X 0x41 0xc7) :=
  ⟨Borrow.and32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Direct.Borrow.and32X_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2097c0 : Site 0x2097c0 (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2097c3 : Site 0x2097c3 (Form.jcc 4 0x4b) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209810 : Site 0x209810 (Form.signed32 0x48 0xc0 0xfffffff5) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

open Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.IngressFilter (maskAt)

variable {x y z : View}

structure Masked (x y : View) : Prop where
  pc : y.pc = if maskAt x = 0 then 0x209810 else 0x2097c5
  flag : y.regs[15] = (maskAt x).setWidth 64
  keep : KeepsRegs [15] x.regs y.regs
  ram : y.ram = x.ram

theorem Masked.copy (h : Masked x y) : y.pc = 0x2097c5 ↔ maskAt x ≠ 0 := by
  rw [h.pc]
  split <;> simp_all

theorem Masked.complete {cfg : FilterConfig} {f : ByteArray} {whole : Bool}
    (h : Masked x y) (ret : Direct.IngressFilter.Returned cfg f z x)
    (flag : z.regs[15] = if whole then 1 else 0) :
    y.pc = 0x2097c5 ↔ whole = true ∧ (Direct.IngressFilter.run cfg f).1 = true := by
  rw [h.copy,ret.mask flag,Direct.IngressFilter.decision_one]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
