import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.ServiceElfUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte)

def sx (x : UInt8) := x.toBitVec.signExtend 32

def foldByte (a : BitVec 32) : BitVec 32 :=
  let ext := a.setWidth 64
  if !decide (((ext + (-65#64)).setWidth 32).toNat < 26) then a
  else (ext + 32).setWidth 32

theorem lowerExact : ∀ x : UInt8, foldByte (sx x) = sx (lower x) := by decide

theorem lowerNZ : ∀ x : UInt8, x ≠ 0 → lower x ≠ 0 := by decide

theorem sxEqual (x y : UInt8) : sx x = sx y ↔ x = y := by
  constructor
  · intro e
    have back : ∀ b : UInt8, (sx b).setWidth 8 = b.toBitVec := by decide
    apply UInt8.toBitVec_inj.mp
    rw [← back x,← back y,e]
  · intro e; rw [e]

theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {x : UInt8} {ys : Bytes}

variable [DataModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
