import Kernel.Proofs.ColdGuardFillSimdPacked
import X86Proofs.Instructions.Packss.Operation
import X86Proofs.Instructions.Packuswb.Operation
import X86Proofs.Instructions.Pcmpgt.Operation
import X86Proofs.Instructions.Pcmpeq.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def packsswb : Binary :=
  ⟨PACKSS 16 64 8 64, PACKSS_lanes 16 128 8 128,
    fun a b => ⟨_,packss_mmx_operation 8 (by decide) a b⟩,
    fun a b => ⟨_,packss_operation 8 (by decide) a b⟩⟩

def packssdw : Binary :=
  ⟨PACKSS 32 64 16 64, PACKSS_lanes 32 128 16 128,
    fun a b => ⟨_,packss_mmx_operation 16 (by decide) a b⟩,
    fun a b => ⟨_,packss_operation 16 (by decide) a b⟩⟩

def packuswb : Binary :=
  ⟨PACKUS 16 64 8 64, PACKUS_lanes 16 128 8 128,
    fun a b => ⟨_,packuswb_mmx_operation a b⟩,
    fun a b => ⟨_,packuswb_operation a b⟩⟩

def pcmpgt (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32) : Binary :=
  ⟨PCMPGT w 64, PCMPGT w 128,
    fun a b => ⟨_,pcmpgt_mmx_operation w hw a b⟩,
    fun a b => ⟨_,pcmpgt_operation w hw a b⟩⟩

def pcmpeq (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32) : Binary :=
  ⟨PCMPEQ w 64, PCMPEQ w 128,
    fun a b => ⟨_,pcmpeq_mmx_operation w hw a b⟩,
    fun a b => ⟨_,pcmpeq_operation w hw a b⟩⟩

variable [inst : Bindings]

theorem d63 : Dispatch 0x63 packsswb.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode63 s t ip c hr hm fetch

theorem d64 : Dispatch 0x64 (pcmpgt 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode64 s t ip c hr hm fetch

theorem d65 : Dispatch 0x65 (pcmpgt 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode65 s t ip c hr hm fetch

theorem d66 : Dispatch 0x66 (pcmpgt 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode66 s t ip c hr hm fetch

theorem d67 : Dispatch 0x67 packuswb.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode67 s t ip c hr hm fetch

theorem d6B : Dispatch 0x6b packssdw.decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode6B s t ip c hr hm fetch

theorem d74 : Dispatch 0x74 (pcmpeq 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode74 s t ip c hr hm fetch

theorem d75 : Dispatch 0x75 (pcmpeq 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode75 s t ip c hr hm fetch

theorem d76 : Dispatch 0x76 (pcmpeq 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode76 s t ip c hr hm fetch

theorem pairsBinary {x : BitVec 8}
    (h : x ∈ ([0x63,0x64,0x65,0x66,0x67,0x6b,0x74,0x75,0x76] : List (BitVec 8))) :
    ∃ f : Binary, Dispatch x (f.decodeMode false) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,d63⟩
  · exact ⟨_,d64⟩
  · exact ⟨_,d65⟩
  · exact ⟨_,d66⟩
  · exact ⟨_,d67⟩
  · exact ⟨_,d6B⟩
  · exact ⟨_,d74⟩
  · exact ⟨_,d75⟩
  · exact ⟨_,d76⟩

end Kernel.Proofs.Direct.UserInstr.Packed
