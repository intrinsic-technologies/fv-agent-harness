import Kernel.Proofs.ColdGuardFillSimdMode
import X86Proofs.Instructions.Pmullw.Operation
import X86Proofs.Instructions.Pmulhuw.Operation
import X86Proofs.Instructions.Pmulhw.Operation
import X86Proofs.Instructions.Pmuludq.Operation
import X86Proofs.Instructions.Pmaddwd.Operation
import X86Proofs.Instructions.Psadbw.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def pmullw : Binary :=
  ⟨PMULL 16 64, PMULL 16 128,
    fun a b => ⟨_,pmullw_mmx_operation a b⟩,
    fun a b => ⟨_,pmullw_operation a b⟩⟩

def pmulhuw : Binary :=
  ⟨PMULHU 16 64, PMULHU 16 128,
    fun a b => ⟨_,pmulhuw_mmx_operation a b⟩,
    fun a b => ⟨_,pmulhuw_operation a b⟩⟩

def pmulhw : Binary :=
  ⟨PMULH 16 64, PMULH 16 128,
    fun a b => ⟨_,pmulhw_mmx_operation a b⟩,
    fun a b => ⟨_,pmulhw_operation a b⟩⟩

def pmuludq : Binary :=
  ⟨PMULUw 32 64, PMULUw 32 128,
    fun a b => ⟨_,pmuludq_mmx_operation a b⟩,
    fun a b => ⟨_,pmuludq_operation a b⟩⟩

def pmaddwd : Binary :=
  ⟨PMADD 16 64, PMADD 16 128,
    fun a b => ⟨_,pmaddwd_mmx_operation a b⟩,
    fun a b => ⟨_,pmaddwd_operation a b⟩⟩

def psadbw : Binary :=
  ⟨PSADBW 64, PSADBW 128,
    fun a b => ⟨_,psadbw_mmx_operation a b⟩,
    fun a b => ⟨_,psadbw_operation a b⟩⟩

variable [inst : Bindings]

theorem d5 : Dispatch 0xd5 pmullw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeD5 s t ip c hr hm fetch

theorem e4 : Dispatch 0xe4 pmulhuw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE4 s t ip c hr hm fetch

theorem e5 : Dispatch 0xe5 pmulhw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE5 s t ip c hr hm fetch

theorem f4 : Dispatch 0xf4 (pmuludq.decodeMode true) :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF4 s t ip c hr hm fetch

theorem f5 : Dispatch 0xf5 pmaddwd.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF5 s t ip c hr hm fetch

theorem f6 : Dispatch 0xf6 psadbw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeF6 s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
