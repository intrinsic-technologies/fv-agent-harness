import Kernel.Proofs.HighCertSlotReplay
import Kernel.Proofs.SlotModelReturn
import Kernel.Proofs.SysCallTxCompleteEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {x y z : View}

structure At (w : InitialWorld) (e : PlatformEnv) (z : View) (pc : Addr) (b : PlatformState) :
    Prop where
  ready : HighCert.Ready w e b
  state : KernelState b
  ip : b.cpu.RIP = pc
  sp : (view b).regs[4] = 0x123fee0
  bp : (view b).regs[5] = 0x123ff10
  bx : (view b).regs[3] = z.regs[7]
  r12 : (view b).regs[12] = (memLoad z.ram 0x62a9e4#64 8).setWidth 64
  r15 : (view b).regs[15] = 0x1603000
  frame : Frame (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) (saved z) b.cpu.external

def phaseAm : AddrMode := .sib 15 (some 12) 3 (.d8 3)

omit [Kernel.Proofs.NetworkConfig] in
theorem phase_ea (h : x.regs = y.regs) : x.ea phaseAm 6 = y.ea phaseAm 6 := by
  unfold View.ea View.reg phaseAm
  rw [h]

omit [Kernel.Proofs.NetworkConfig] in
theorem ea_value (hb : BitVec 8) :
    ((0x1603000 : Addr) + ((hb.setWidth 64) <<< 3) + 3).toNat = 0x1603000 + hb.toNat * 8 + 3 := by
  have h := hb.isLt
  have e1 : (0x1603000 : Addr).toNat = 0x1603000 := rfl
  have e3 : (3 : Addr).toNat = 3 := rfl
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,e1,e3]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem phase_dma {hb : BitVec 8} (r15 : x.regs[15] = 0x1603000)
    (r12 : x.regs[12] = hb.setWidth 64) : Inside FlowCert.Dma (x.ea phaseAm 6) 1 := by
  have e : x.ea phaseAm 6 = x.regs[15] + (x.regs[12] <<< 3) + 3 := rfl
  have v := ea_value hb
  have h := hb.isLt
  rw [e,r15,r12]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
