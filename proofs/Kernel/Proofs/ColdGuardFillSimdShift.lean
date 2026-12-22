import Kernel.Proofs.ColdGuardFillSimdBinary
import X86Proofs.Instructions.Psrl.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def psrl (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64) : Binary :=
  ⟨PSRL w 64 64, PSRL w 128 128,
    fun a b => ⟨_,psrl_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psrl_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem d1 : Dispatch 0xd1 (psrl 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD1 s t ip c hr hm fetch

theorem d2 : Dispatch 0xd2 (psrl 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD2 s t ip c hr hm fetch

theorem d3 : Dispatch 0xd3 (psrl 64 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD3 s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
