import Kernel.Proofs.UserInstrX87EvenMemTools
import X86Proofs.Step.Decode.Legacy0OpcodeDA
import Kernel.Proofs.UserInstrX87EvenReg

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem ModByte.x87EvenDAMemory (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xda n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (md : b.extractLsb' 6 2 ≠ 3) : PathReplay i s := by
  have env := d.hardware.machine.env
  rcases x87EvenRegs3 (b.extractLsb' 3 3) with reg|reg|reg|reg|reg|reg|reg|reg
  · x87_mem Instructions.FIADD_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r0_memory preReadSTi 0xda x87_integer
  · x87_mem Instructions.FIMUL_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r1_memory preReadSTi 0xda x87_integer
  · x87_mem Instructions.FICOM_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r2_memory preST 0xda x87_integer
  · x87_mem Instructions.FICOMP_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r3_memory preST 0xda x87_integer
  · x87_mem Instructions.FISUB_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r4_memory preReadSTi 0xda x87_integer
  · x87_mem Instructions.FISUBR_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r5_memory preReadSTi 0xda x87_integer
  · x87_mem Instructions.FIDIV_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r6_memory preReadSTi 0xda x87_integer
  · x87_mem Instructions.FIDIVR_ST0_MEMmem32int decodeLegacy0_run_of_opcodeDA
      decodeLegacy0OpcodeDA_run_of_r7_memory preReadSTi 0xda x87_integer

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
