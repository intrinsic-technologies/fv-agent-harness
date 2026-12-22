import Kernel.Proofs.ColdGuardFillSimdBinary
import X86Proofs.Instructions.Pminub.Operation
import X86Proofs.Instructions.Pmaxub.Operation
import X86Proofs.Instructions.Pminsw.Operation
import X86Proofs.Instructions.Pmaxsw.Operation
import X86Proofs.Instructions.Pavg.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def pminub : Binary :=
  ⟨PMINU 8 64, PMINU 8 128,
    fun a b => ⟨_,pminub_mmx_operation a b⟩,
    fun a b => ⟨_,pminub_operation a b⟩⟩

def pmaxub : Binary :=
  ⟨PMAXU 8 64, PMAXU 8 128,
    fun a b => ⟨_,pmaxub_mmx_operation a b⟩,
    fun a b => ⟨_,pmaxub_operation a b⟩⟩

def pminsw : Binary :=
  ⟨PMINS 16 64, PMINS 16 128,
    fun a b => ⟨_,pminsw_mmx_operation a b⟩,
    fun a b => ⟨_,pminsw_operation a b⟩⟩

def pmaxsw : Binary :=
  ⟨PMAXS 16 64, PMAXS 16 128,
    fun a b => ⟨_,pmaxsw_mmx_operation a b⟩,
    fun a b => ⟨_,pmaxsw_operation a b⟩⟩

def pavg (w : Nat) (hw : w = 8 ∨ w = 16) : Binary :=
  ⟨PAVG w 64, PAVG w 128,
    fun a b => ⟨_,pavg_mmx_operation w hw a b⟩,
    fun a b => ⟨_,pavg_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem da : Dispatch 0xda pminub.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDA s t ip c hr hm fetch

theorem de : Dispatch 0xde pmaxub.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeDE s t ip c hr hm fetch

theorem ea : Dispatch 0xea pminsw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeEA s t ip c hr hm fetch

theorem ee : Dispatch 0xee pmaxsw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeEE s t ip c hr hm fetch

theorem e0 : Dispatch 0xe0 (pavg 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE0 s t ip c hr hm fetch

theorem e3 : Dispatch 0xe3 (pavg 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcodeE3 s t ip c hr hm fetch

end Kernel.Proofs.Direct.UserInstr.Packed
