import Kernel.Proofs.UserInstrX87EvenMemTools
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

theorem ModByte.x87EvenD8Memory (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xd8 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (md : b.extractLsb' 6 2 ≠ 3) : PathReplay i s := by
  have env := d.hardware.machine.env
  rcases x87EvenRegs3 (b.extractLsb' 3 3) with reg|reg|reg|reg|reg|reg|reg|reg
  · x87_mem Instructions.FADD_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r0_memory preReadSTi 0xd8 (x87_float 32)
  · x87_mem Instructions.FMUL_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r1_memory preReadSTi 0xd8 (x87_float 32)
  · x87_mem Instructions.FCOM_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r2_memory preST 0xd8 (x87_float 32)
  · x87_mem Instructions.FCOMP_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r3_memory preST 0xd8 (x87_float 32)
  · x87_mem Instructions.FSUB_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r4_memory preReadSTi 0xd8 (x87_float 32)
  · x87_mem Instructions.FSUBR_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r5_memory preReadSTi 0xd8 (x87_float 32)
  · x87_mem Instructions.FDIV_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r6_memory preReadSTi 0xd8 (x87_float 32)
  · x87_mem Instructions.FDIVR_ST0_MEMmem32real decodeLegacy0_run_of_opcodeD8
      decodeLegacy0OpcodeD8_run_of_r7_memory preReadSTi 0xd8 (x87_float 32)

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
