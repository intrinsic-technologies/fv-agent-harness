import Harness.Proofs.IrqCsPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open X86 X86.Machine X86.Helpers
open scoped X86.Machine.Hardware

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

irq_cs_refresh_actions Instructions.Operations.IRET, Instructions.LFS_GPRv_MEMp2,
  Instructions.LGS_GPRv_MEMp2, Instructions.LES_GPRz_MEMp, Instructions.LDS_GPRz_MEMp,
  Handle_Virtual_8086_Mode_Interrupt_Redirection_Bitmap,
  Decode_Legacy_1_Opcode_01, Decode_Legacy_1_Opcode_06

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
