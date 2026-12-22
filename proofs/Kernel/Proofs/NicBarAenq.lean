import Kernel.Proofs.NicBarAenqRegs
import Kernel.Proofs.NicBarSetup

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {cfg : Ena.Config} {m n : Ram}

def programAenq (m : Ram) : Ram :=
  store (store (store m Reg.aenqBase 0x1607000) (Reg.aenqBase+4) 0) Reg.aenqCaps 0x400010

theorem aenq_regs (dma : cfg.dma = c6iMetalLayout.nicDma) (m : Ram) :
    AenqRegs cfg (programAenq m) := by
  constructor
  · rw [programAenq,store_other _ _ _ (by decide) (by decide) (by decide),
      pair_store _ _ _ (by decide),Ena.Config.dmaBase,dma]
    rfl
  · exact store_reg _ _ _ _

theorem AenqRegs.frame (pre : AenqRegs cfg m) (fr : Frame (Service.Shadow.Rest cfg) m n) :
    AenqRegs cfg n := by
  constructor <;> rw [reg_frame fr (by decide) (by decide)]
  · exact pre.base
  · exact pre.caps

theorem AdminRegs.programAenq (pre : AdminRegs cfg m) :
    AdminRegs cfg (programAenq m) := by
  constructor <;> simp (disch := decide) only [NicBar.programAenq,store_other]
  · exact pre.aq
  · exact pre.acq
  · exact pre.aqCaps
  · exact pre.acqCaps
  · exact pre.mask

end Kernel.Proofs.Direct.NicBar
