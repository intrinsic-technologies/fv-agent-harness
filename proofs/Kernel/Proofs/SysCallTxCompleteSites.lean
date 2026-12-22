import Kernel.Proofs.SysCallTxCompleteForms
import Kernel.Proofs.SysCallDup2Sites
import Kernel.Proofs.NicAdminRetrySites
import Kernel.Proofs.NicBarLinkSites
import Kernel.Proofs.NicBarArithmetic
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.FlowCertSubmitCqSites
import Kernel.Proofs.FsRecoveryTest
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.FamilyWait4Sites
import Kernel.Proofs.FamilyVectorIOSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.FsRunPipeSites
import Kernel.Proofs.FamilyVectorIOSlotSites
import X86Proofs.Instructions.Cmp.Generated.R8.Step
import Kernel.Proofs.SysTransitionReturn

namespace Kernel.Proofs.Direct.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

irq_rule X86Proofs.cmp_r8_r8_step

def cmpBytes (m : UInt8) : Form :=
  Form.flagOp [0x38,m] 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8)
      ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 8)

theorem cmpBytes_raw (m : UInt8) (hm : modrmMod m = 3) (hr : (modrmReg m).toNat < 4)
    (hrm : (modrmRm m).toNat < 4) : PrepParams.RegStep (cmpBytes m) := by
  apply PrepParams.flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.cmp_r8_r8_step s h m hm hr hrm hc lo

end Kernel.Proofs.Direct.TxComplete

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
slot_rule NicAdmin.Probe.budgetSub_ok
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip2095e0 : Site 0x2095e0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095e1 : Site 0x2095e1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095e4 : Site 0x2095e4 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2095e6 : Site 0x2095e6 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2095e8 : Site 0x2095e8 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2095ea : Site 0x2095ea (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2095ec : Site 0x2095ec (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095ed : Site 0x2095ed (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095ee : Site 0x2095ee (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095f1 : Site 0x2095f1 (Form.imm32X 0x41 0xbf 0x1603000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2095f7 : Site 0x2095f7 (Form.read8X 0x44 4 (.rip 0x4213e5)) :=
  ⟨Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2095ff : Site 0x2095ff (Form.imm32X 0x41 0xbd 0xf423f) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209605 : Site 0x209605 (Form.call 0xffffd756) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20960a : Site 0x20960a (Form.move 0x49 0xc6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20960d : Site 0x20960d (Form.nop [] (.base 0 .none)) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209616 : Site 0x209616 (Form.setByte 4 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209619 : Site 0x209619 (FsRecovery.Form16.test8 [] (.rip 0x4213c5) 1) :=
  ⟨FsRecovery.Form16.test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Form16.test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209620 : Site 0x209620 (Form.setByte 4 0xc1) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209623 : Site 0x209623 (Kernel.Proofs.Direct.TxComplete.cmpBytes 0xc8) :=
  ⟨PrepParams.RegStep.direct (Kernel.Proofs.Direct.TxComplete.cmpBytes_raw 0xc8 rfl (by decide) (by decide)), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209625 : Site 0x209625 (Form.jcc 5 0x1d) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209627 : Site 0x209627 (Form.call 0xffffd734) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20962c : Site 0x20962c (UserMap.sub64 0x4c 0xf0) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20962f : Site 0x20962f (NicAdmin.Probe.budgetSub 0x41 0xed 1) :=
  ⟨SlotModel.NicAdmin.Probe.budgetSub_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209633 : Site 0x209633 (Form.setByte 2 0xc1) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209636 : Site 0x209636 (IngressFilter.cmpRax 0x48 0x98967f) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20963c : Site 0x20963c (Form.jcc 7 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20963e : Site 0x20963e (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209640 : Site 0x209640 (Form.jcc 4 0xce) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209642 : Site 0x209642 (Form.jmp8 0x19) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20964a : Site 0x20964a (Form.jcc 5 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209652 : Site 0x209652 (Form.jcc 5 0x09) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20965b : Site 0x20965b (Form.jcc 4 0x23) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20965d : Site 0x20965d (Form.imm32 0xbf 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209662 : Site 0x209662 (Form.call 0xfffffdb9) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209667 : Site 0x209667 (Form.signed32 0x48 0xc3 0xfffffffb) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20966e : Site 0x20966e (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209671 : Site 0x209671 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209675 : Site 0x209675 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209676 : Site 0x209676 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209678 : Site 0x209678 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20967a : Site 0x20967a (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20967c : Site 0x20967c (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20967e : Site 0x20967e (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20967f : Site 0x20967f (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip209680 : Site 0x209680 (incMem16 (.rip 0x42135d)) :=
  ⟨incMem16_ok _ (by unfold AddrMode.Valid; decide) rfl rfl, incMem16_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209687 : Site 0x209687 (Form.jmp8 0xe5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209610 (p : Addr) : HighCert.Site (fun _ => True) 0x209610
    (NetRun.test8X p 0x43 (.sib 15 (some 12) 3 (.d8 3)) 1) := NetRun.ip209610 p

theorem ip209644 (p : Addr) : HighCert.Site (fun _ => True) 0x209644
    (cmp16X p 0x43 (.sib 15 (some 12) 3 .none) 0) :=
  ⟨cmp16X_ok _ _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpProbe_local _ _ _ _ _ _,
    by change Encoded 0x209644 [0x66,0x43,0x83,0x3c,0xe7,0]; decide +kernel,
    by intro s t; rfl,cmpProbe_present _ _ _ _ _ _⟩

theorem ip20964c (p : Addr) : HighCert.Site (fun _ => True) 0x20964c
    (cmp8X p 0x43 (.sib 15 (some 12) 3 (.d8 2)) 0) :=
  ⟨cmp8X_ok _ _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpProbe_local _ _ _ _ _ _,
    by change Encoded 0x20964c [0x43,0x80,0x7c,0xe7,2,0]; decide +kernel,
    by intro s t; rfl,cmpProbe_present _ _ _ _ _ _⟩

theorem ip209654 (p : Addr) : HighCert.Site (fun _ => True) 0x209654
    (cmp16X p 0x43 (.sib 15 (some 12) 3 (.d8 4)) 0) :=
  ⟨cmp16X_ok _ _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpProbe_local _ _ _ _ _ _,
    by change Encoded 0x209654 [0x66,0x43,0x83,0x7c,0xe7,4,0]; decide +kernel,
    by intro s t; rfl,cmpProbe_present _ _ _ _ _ _⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
