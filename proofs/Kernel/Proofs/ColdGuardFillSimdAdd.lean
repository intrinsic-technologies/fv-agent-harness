import Kernel.Proofs.ColdGuardFillSimdMode
import X86Proofs.Instructions.Padd.Operation
import X86Proofs.Instructions.Psub.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def padd (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) : Binary :=
  ⟨PADD w 64, PADD w 128,
    fun a b => ⟨_,padd_mmx_operation w hw a b⟩,
    fun a b => ⟨_,padd_operation w hw a b⟩⟩

def psub (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) : Binary :=
  ⟨PSUB w 64, PSUB w 128,
    fun a b => ⟨_,psub_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psub_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem d4 : Dispatch 0xd4 ((padd 64 (by decide)).decodeMode true) :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD4 s t ip c hr hm fetch

theorem fc : Dispatch 0xfc (padd 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeFC s t ip c hr hm fetch

theorem fd : Dispatch 0xfd (padd 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeFD s t ip c hr hm fetch

theorem fe : Dispatch 0xfe (padd 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeFE s t ip c hr hm fetch

theorem f8 : Dispatch 0xf8 (psub 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF8 s t ip c hr hm fetch

theorem f9 : Dispatch 0xf9 (psub 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF9 s t ip c hr hm fetch

theorem fa : Dispatch 0xfa (psub 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeFA s t ip c hr hm fetch

theorem fb : Dispatch 0xfb ((psub 64 (by decide)).decodeMode true) :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeFB s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
