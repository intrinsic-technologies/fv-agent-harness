import Kernel.Spec.Guarantees.NmiFrame

namespace Kernel.Spec.Guarantees
open X86.Machine Kernel.Spec.Layout Kernel.Spec.PacketFilter Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

/-- Bytes `[8..12)` of each 16-byte RXCQ entry are the RSS hash field. -/
def IngressHashByte (pa : BitVec 64) : Prop :=
  enaRxCqBase ≤ pa.toNat ∧ pa.toNat < enaRxCqBase + enaRingPageSize ∧
    8 ≤ (pa.toNat - enaRxCqBase) % 16 ∧ (pa.toNat - enaRxCqBase) % 16 < 12

def ingressNic (nic : NicState) : NicState :=
  { nic with dev := nic.dev.nonHash }

/-- The receive buffers may hold bytes of rejected arrivals. An NMI interrupting the RX filter
may record flags in its 40-byte frame that depended on rejected bytes. -/
def IngressPrivateByte (art : KernelArtifact) (prof : InterruptProfile) (pa : BitVec 64) : Prop :=
  let top := prof.nmiStack.base.toNat + prof.nmiStack.size
  (art.layout.nicDma.contains pa ∧ enaRxBufBase ≤ pa.toNat ∧ pa.toNat < enaRxBufBase + enaRxBufPoolSize) ∨
  (prof.nmiStack.contains pa ∧ top - 40 ≤ pa.toNat) ∨
  IngressHashByte pa

def RxBufferPosted (nic : NicState) (id : Nat) : Prop :=
  nic.dev.rxPoolHasId id = true

def postIoNic (env : PlatformEnv) (b : PlatformState) : Option NicState :=
  (retiredMemory env b).map fun m => (b.nic.afterInstruction m (env.nicInput b.stepNum)).nic

def RxBufferPostedMidStep (env : PlatformEnv) (b : PlatformState) (id : Nat) : Prop :=
  ∃ nic', postIoNic env b = some nic' ∧ RxBufferPosted nic' id

/-- Checking `t < j < k` (strictly after `t`) retires an earlier generation on same-step repost
and reuse at step `j`, while keeping a fresh accepted generation delivered on step `j` itself. -/
def LiveAcceptedRxByteOn (accept : ByteArray → Bool)
    (state : TraceStates) (obs : TraceEvents)
    (postIo : Nat → Option NicState) (k : Nat) (pa : BitVec 64) : Prop :=
  ∃ t < k,
    (∃ f ∈ (obs t).rxFrames, accept f = true) ∧
    ∃ pos id v,
      ⟨.payload pos id, pa, v⟩ ∈ (obs t).deviceJournal ∧
      (∀ u, t < u → u ≤ k → ¬ RxBufferPosted (state u).nic id) ∧
      (∀ j, t < j → j < k → ∀ nic', postIo j = some nic' → ¬ RxBufferPosted nic' id)

def LiveAcceptedRxByte (accept : ByteArray → Bool) (env : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) (pa : BitVec 64) : Prop :=
  LiveAcceptedRxByteOn accept (traceWith env sig b₀) (obsWith env sig b₀)
    (fun j => postIoNic env (steppedWith env sig b₀ j)) k pa

end Kernel.Spec.Guarantees
