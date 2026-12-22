import Kernel.Proofs.UserStepBusMovStore
import X86Proofs.Program.ReadWrite.Rmw

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open scoped X86.Machine.Hardware

def WriteAluAccess : Prop :=
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
    (s : BusCpu) (A : AddressSpace) (base : Segment) (len : Nat) (lin : Addr) {n : Nat}
    (op : BitVec n → BitVec n × StatusFlags) (oracleUsed : Nat),
    letI := userFetchModel (inst := inst) live i
    UserAccess.Width n → IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    base.is_code.isSome → base.is_64bit_mode_data_segment.isSome → base.is_stack.isSome →
    (∀ j < n/8, IsMapped live (lin.toNat + j)) →
    (∀ j < n/8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    let next := BitVec.add s.RIP (BitVec.ofNat 64 len)
    let t := afterFetches (beforeFetch s) (len + 1)
    (∀ (x : BitVec n) (u : BusCpu),
      (Logical_Mem_Read (nullDataSegment base) lin n .Memory_Read_Modify_Write
        .Normal_Alignment false).run t = (.ok x, dataAccess t "load") →
      (Logical_Mem_Write (size := n) (nullDataSegment base) lin (op x).1
        .Normal_Alignment false false .Memory_Type_Unknown false).run
          (writeFlagsOutputs (dataAccess t "load") (op x).2 oracleUsed next) = (.ok (), u) →
      u.Repeat_String_Operation = false → u.CS = s.CS → u.IA32_EFER.LMA = s.IA32_EFER.LMA →
      X86.Machine.step s = some (.next (finishStep u))) →
    let mem := Kernel.Spec.Machine.View.mk (a := A) s.external.ram
    let out := op (memLoad mem lin n)
    ∃ u, X86.Machine.step s = some (.next u) ∧ fixedPart u = fixedPart s ∧ IRQ.Quiet u ∧
      u.RIP = next ∧ u.GPR = s.GPR ∧ u.ZMM = s.ZMM ∧ u.MXCSR = s.MXCSR ∧
      u.RFLAGS = out.2.store s.RFLAGS ∧ u.external.ram = (memStore mem lin out.1).ram ∧
      u.external.writesRev = s.external.writesRev ∧ u.external.status = s.external.status ∧
      ∃ ops : List (Addr × UInt8), u.external.storesRev = ops ++ s.external.storesRev ∧
        ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

end Kernel.Proofs.Direct.UserStepBus
