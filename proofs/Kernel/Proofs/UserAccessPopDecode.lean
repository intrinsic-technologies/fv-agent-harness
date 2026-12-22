import Kernel.Proofs.UserAccessPopReserved
import Kernel.Proofs.UserAccessPopMemory
import X86Proofs.Step.Decode.Legacy0Opcode8F

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.popGroup (op : Opcode i s false c ip 0x8f n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : FullReplay i s := by
  refine op.stackStep d (act := Decode_Legacy_0_Opcode_8F ip c) ?_ ?_
  · obtain ⟨r,k,bad,read⟩ := d.bytes.fetch (n := j) (ip + 1#64)
    cases r with
    | error e => exact .inl ⟨e,k,.inl (bad e rfl),fun z v => popModFault c (read z v)⟩
    | ok x =>
      by_cases reg : x.extractLsb' 3 3 = 0
      · by_cases mod : x.extractLsb' 6 2 = 3
        · have form := popRmForm ((d.stackReady extra).after k) op.legacy.1.1.1
            (ip + 2#64) (x.extractLsb' 0 3)
          refine (StackStep.form (Canonical.next (op.low d) (k := 2) (by decide)) form).lift ?_
          intro z v
          exact decodeLegacy0Opcode8F_run_of_pop_register _ _ _ _ x mod reg (d.mode.after v k)
            (features d.hardware.machine.env _) (read z v)
        · refine (popMemory (n := k) d extra op.legacy (op.low d)
            (x.extractLsb' 6 2) (x.extractLsb' 0 3) mod).lift ?_
          intro z v
          exact decodeLegacy0Opcode8F_run_of_pop_memory _ _ _ _ x mod reg (d.mode.after v k)
            (features d.hardware.machine.env _) (read z v)
      · exact .inl ⟨_,k,.inr rfl,fun z v => popReserved c (d.mode.after v k) (read z v) reg⟩
  · intro z v
    exact decodeLegacy0_run_of_opcode8F _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)

end Kernel.Proofs.Direct.UserInstr
