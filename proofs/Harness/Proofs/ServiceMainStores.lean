import Harness.Proofs.ServiceMainCalls
import Harness.Proofs.ServiceHttpSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
variable [DataModel σ] [Separate σ]
open Launch.Machine (textEnd)

theorem saveBudget (h : At s 0x4a20)
    (w : DataWritable s (gpr s 5 + (-52#64)) 4) (lo : textEnd ≤ (gpr s 5 + (-52#64)).toNat) :
    ∃ t, At t 0x4a24 ∧ PutBlock s t 0x4a24 (gpr s 5 + (-52#64)) (dword s 12) :=
  h.store _ _ _ w lo (op := op4a20 h.wide) (pinned4a20 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem saveFlag (h : At s 0x4a48)
    (w : DataWritable s (gpr s 5 + (-41#64)) 1) (lo : textEnd ≤ (gpr s 5 + (-41#64)).toNat) :
    ∃ t, At t 0x4a4c ∧ PutBlock s t 0x4a4c (gpr s 5 + (-41#64)) ((gpr s 13).setWidth 8) :=
  h.store _ _ _ w lo (op := op4a48 h.wide) (pinned4a48 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem saveTurns (h : At s 0x4a88)
    (w : DataWritable s (gpr s 5 + (-72#64)) 8) (lo : textEnd ≤ (gpr s 5 + (-72#64)).toNat) :
    ∃ t, At t 0x4a8c ∧ PutBlock s t 0x4a8c (gpr s 5 + (-72#64)) (gpr s 10) :=
  h.store _ _ _ w lo (op := op4a88 h.wide) (pinned4a88 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem saveBegan (h : At s 0x4a8c)
    (w : DataWritable s (gpr s 5 + (-64#64)) 8) (lo : textEnd ≤ (gpr s 5 + (-64#64)).toNat) :
    ∃ t, At t 0x4a90 ∧ PutBlock s t 0x4a90 (gpr s 5 + (-64#64)) (gpr s 9) :=
  h.store _ _ _ w lo (op := op4a8c h.wide) (pinned4a8c h.wide) ⟨h.ip,w⟩ rfl rfl

theorem storeReplyTag (h : At s 0x4b16)
    (w : DataWritable s (gpr s 5 + (-46#64)) 1) (lo : textEnd ≤ (gpr s 5 + (-46#64)).toNat) :
    ∃ t, At t 0x4b1a ∧ PutBlock s t 0x4b1a (gpr s 5 + (-46#64)) (0x11#8) :=
  h.store _ _ _ w lo (op := op4b16 h.wide) (pinned4b16 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem storeLengthByte (h : At s 0x4b25)
    (w : DataWritable s (gpr s 0 + 0#64) 1) (lo : textEnd ≤ (gpr s 0 + 0#64).toNat) :
    ∃ t, At t 0x4b27 ∧ PutBlock s t 0x4b27 (gpr s 0 + 0#64) ((gpr s 2).setWidth 8) :=
  h.store _ _ _ w lo (op := op4b25 h.wide) (pinned4b25 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem failureLast (h : At s 0x4c17)
    (w : DataWritable s (gpr s 5 + (-4#64)) 1) (lo : textEnd ≤ (gpr s 5 + (-4#64)).toNat) :
    ∃ t, At t 0x4c1b ∧ PutBlock s t 0x4c1b (gpr s 5 + (-4#64)) (0#8) :=
  h.store _ _ _ w lo (op := op4c17 h.wide) (pinned4c17 h.wide) ⟨h.ip,w⟩ rfl rfl

theorem failureTag (h : At s 0x4c1b)
    (w : DataWritable s (gpr s 5 + (-8#64)) 4) (lo : textEnd ≤ (gpr s 5 + (-8#64)).toNat) :
    ∃ t, At t 0x4c22 ∧ PutBlock s t 0x4c22 (gpr s 5 + (-8#64)) (0x12#32) :=
  h.store _ _ _ w lo (op := op4c1b h.wide) (pinned4c1b h.wide) ⟨h.ip,w⟩ rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Code
