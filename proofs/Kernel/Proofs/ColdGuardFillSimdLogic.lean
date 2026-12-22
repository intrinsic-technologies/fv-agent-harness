import Kernel.Proofs.ColdGuardFillSimdBinary
import X86Proofs.Instructions.Pand.Operation
import X86Proofs.Instructions.Pandn.Operation
import X86Proofs.Instructions.Por.Operation
import X86Proofs.Instructions.Pxor.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def pand : Binary :=
  ⟨PAND 64, PAND 128,
    fun a b => ⟨_,pand_mmx_operation a b⟩,
    fun a b => ⟨_,pand_operation a b⟩⟩

def pandn : Binary :=
  ⟨PANDN 64, PANDN 128,
    fun a b => ⟨_,pandn_mmx_operation a b⟩,
    fun a b => ⟨_,pandn_operation a b⟩⟩

def por : Binary :=
  ⟨POR 64, POR 128,
    fun a b => ⟨_,por_mmx_operation a b⟩,
    fun a b => ⟨_,por_operation a b⟩⟩

def pxor : Binary :=
  ⟨PXOR 64, PXOR 128,
    fun a b => ⟨_,pxor_mmx_operation a b⟩,
    fun a b => ⟨_,pxor_operation a b⟩⟩

variable [inst : Bindings]

theorem db : Dispatch 0xdb pand.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDB s t ip c hr hm fetch

theorem df : Dispatch 0xdf pandn.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDF s t ip c hr hm fetch

theorem eb : Dispatch 0xeb por.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeEB s t ip c hr hm fetch

theorem ef : Dispatch 0xef pxor.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeEF s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
