import Kernel.Proofs.ColdGuardFillSimdBinary
import X86Proofs.Instructions.Psll.Operation
import X86Proofs.Instructions.Psra.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def psll (w : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64) : Binary :=
  ⟨PSLL w 64 64, PSLL w 128 128,
    fun a b => ⟨_,psll_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psll_operation w hw a b⟩⟩

def psra (w : Nat) (hw : w = 16 ∨ w = 32) : Binary :=
  ⟨PSRA w 64 64, PSRA w 128 128,
    fun a b => ⟨_,psra_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psra_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem f1 : Dispatch 0xf1 (psll 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF1 s t ip c hr hm fetch

theorem f2 : Dispatch 0xf2 (psll 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF2 s t ip c hr hm fetch

theorem f3 : Dispatch 0xf3 (psll 64 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF3 s t ip c hr hm fetch

theorem e1 : Dispatch 0xe1 (psra 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE1 s t ip c hr hm fetch

theorem e2 : Dispatch 0xe2 (psra 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE2 s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
