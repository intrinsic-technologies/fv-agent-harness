import Harness.Proofs.ProcessTransportProtectedRestore
import Harness.Proofs.ProcessTransportPollProtectedClean
import Harness.Proofs.ProcessTransportProtectedStack
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.HighMainCertStablePath

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {top hi j : Nat}

structure PollWalk (top : Nat) (s t : X86.State σ) : Prop where
  path : ProtectedWalk s t
  stable : StableWalk top s t

theorem PollWalk.walk (w : PollWalk top s t) : CertWalk s t :=
  w.path.walk

theorem PollWalk.nil (s : X86.State σ) : PollWalk top s s :=
  ⟨.nil s,.nil s⟩

theorem PollWalk.join (p : PollWalk top s t) (q : PollWalk top t u) : PollWalk top s u :=
  ⟨p.path.join q.path,p.stable.join q.stable⟩

theorem PollWalk.mono (p : PollWalk top s t) (le : top ≤ hi) : PollWalk hi s t :=
  ⟨p.path,p.stable.mono le⟩

theorem PollWalk.read (step : CertStep s t) (mem : t.external = s.external)
    (ip : t.RIP = pcAt j) (ordinary : ProtectedOffset j := by decide) : PollWalk 0 s t :=
  ⟨SendTrace.readStep step mem ip ordinary,.still step.next mem⟩

theorem StablePath.pollAt (p : StablePath 0 s t j) (top : Nat) : PollWalk top s t :=
  ⟨p.safe,p.stable.mono (Nat.zero_le _)⟩

theorem StablePath.pollNet (p : StablePath 0 s t j) : PollWalk 0x100060130 s t :=
  p.pollAt _

variable [DataModel σ] [Separate σ] {n : Nat} {x : Word} {v : BitVec n}

theorem PacketStore.pollNetwork (h : PacketStore s t j x v)
    (lo : 0x10002f280 ≤ x.toNat) (endAt : x.toNat + n/8 ≤ 0x100060130)
    (target : ProtectedOffset j := by decide) : PollWalk 0x100060130 s t :=
  ⟨h.network lo endAt target,.change h.next h.change endAt⟩

theorem PacketStore.pollBefore (h : PacketStore s t j x v)
    (bounds : 0x10002e000 ≤ x.toNat ∧ x.toNat + n/8 ≤ 0x10002e030)
    (target : ProtectedOffset j := by decide) : PollWalk 0x100060130 s t :=
  ⟨h.beforeTables bounds target,.change h.next h.change (Nat.le_trans bounds.2 (by decide))⟩

theorem PacketStore.pollStack (h : PacketStore s t j x v)
    (top : Nat) (low : Launch.Machine.srcEnd ≤ x.toNat) (endAt : x.toNat + n/8 ≤ top)
    (target : ProtectedOffset j := by decide) : PollWalk top s t :=
  ⟨h.stack low target,.change h.next h.change endAt⟩

theorem PollWalk.push {value : Word} (protect : StablePush) (step : CertStep s t)
    (call : Pushed s t j value) (low : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat)
    (target : ProtectedOffset j := by decide) : PollWalk (stackPtr s).toNat s t := by
  obtain ⟨p,h⟩ := protect step call low target
  exact ⟨p,h⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
