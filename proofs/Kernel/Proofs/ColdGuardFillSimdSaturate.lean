import Kernel.Proofs.ColdGuardFillSimdBinary
import X86Proofs.Instructions.Paddus.Operation
import X86Proofs.Instructions.Psubus.Operation
import X86Proofs.Instructions.Padds.Operation
import X86Proofs.Instructions.Psubs.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def paddus (w : Nat) (hw : w = 8 ∨ w = 16) : Binary :=
  ⟨PADDUS w 64, PADDUS w 128,
    fun a b => ⟨_,paddus_mmx_operation w hw a b⟩,
    fun a b => ⟨_,paddus_operation w hw a b⟩⟩

def psubus (w : Nat) (hw : w = 8 ∨ w = 16) : Binary :=
  ⟨PSUBUS w 64, PSUBUS w 128,
    fun a b => ⟨_,psubus_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psubus_operation w hw a b⟩⟩

def padds (w : Nat) (hw : w = 8 ∨ w = 16) : Binary :=
  ⟨PADDS w 64, PADDS w 128,
    fun a b => ⟨_,padds_mmx_operation w hw a b⟩,
    fun a b => ⟨_,padds_operation w hw a b⟩⟩

def psubs (w : Nat) (hw : w = 8 ∨ w = 16) : Binary :=
  ⟨PSUBS w 64, PSUBS w 128,
    fun a b => ⟨_,psubs_mmx_operation w hw a b⟩,
    fun a b => ⟨_,psubs_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem dc : Dispatch 0xdc (paddus 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDC s t ip c hr hm fetch

theorem dd : Dispatch 0xdd (paddus 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDD s t ip c hr hm fetch

theorem d8 : Dispatch 0xd8 (psubus 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD8 s t ip c hr hm fetch

theorem d9 : Dispatch 0xd9 (psubus 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD9 s t ip c hr hm fetch

theorem ec : Dispatch 0xec (padds 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeEC s t ip c hr hm fetch

theorem ed : Dispatch 0xed (padds 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeED s t ip c hr hm fetch

theorem e8 : Dispatch 0xe8 (psubs 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE8 s t ip c hr hm fetch

theorem e9 : Dispatch 0xe9 (psubs 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE9 s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
