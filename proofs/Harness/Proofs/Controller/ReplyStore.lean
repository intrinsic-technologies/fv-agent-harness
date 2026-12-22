import Harness.Proofs.Controller.ReplyCode
import Harness.Proofs.Broker.PutBlock
import Harness.Proofs.Broker.Fill
import X86Proofs.Instructions.MovStore.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

theorem putBlockWithFlags {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (flags : ∀ t, (op s).Holds s t → CoreTransfer.status t = CoreTransfer.status s) :
    ∃ t, PutBlock s t j x v ∧ CoreTransfer.status t = CoreTransfer.status s := by
  have text := h.part _ base bytes
  obtain ⟨t,next,ready,e⟩ := run s h.ready text ok
  exact ⟨t,⟨next,ready,e.rip.trans dest,funext (keep t e),
    (check s h.ready text ok t next).trans mem,w⟩,flags t e⟩

theorem Compiled.putBlockWithFlags {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : Site code s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt code.base + BitVec.ofNat 64 (i-code.base) = pcAt i)
    (bytes : (code.bytes.drop (i-code.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (flags : ∀ t, (op s).Holds s t → CoreTransfer.status t = CoreTransfer.status s)
    (raw : Compiled.Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Compiled.Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers; kernel_rfl)
    (addrEq : Compiled.operandAt i s = some (x,n/8) := by kernel_rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, Compiled.PutBlock s t j x v ∧ CoreTransfer.status t = CoreTransfer.status s := by
  have text := h.part _ base bytes
  obtain ⟨t,next,ready,e⟩ := run s h.ready text ok
  exact ⟨t,⟨⟨next,ready,e.rip.trans dest,funext (keep t e),
    (check s h.ready text ok t next).trans mem,w⟩,
    Compiled.record h run check ok base bytes next raw (Compiled.Access.write w addrEq) (by rw [e.rip,dest]; exact flow)
      (fun eq => (nonreturn eq).elim)⟩,flags t e⟩

theorem at1b3 (h : Site inputMain s 0x1b3) (w : DataWritable s (gpr s 5 + (-64#64)) 8) :
    ∃ t, Compiled.PutBlock s t 0x1b7 (gpr s 5 + (-64#64)) (gpr s 7) ∧ CoreTransfer.status t = CoreTransfer.status s := by
  refine Compiled.putBlockWithFlags h 0x1b7 w (gpr s 7)
    (mov_m64_r64_effect_step_data 0x1000001b3 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000001b3 0x48 (by decide) 7 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM64R64Effect]) rfl) (fun _ e => e.agrees.agree .flags
      (by simp [movM64R64Effect]) rfl)

end JobChannel.Controller
