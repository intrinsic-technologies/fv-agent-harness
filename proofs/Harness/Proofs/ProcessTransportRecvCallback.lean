import Harness.Proofs.ProcessTransportRecvExit
import Harness.Proofs.ProcessTransportRecvFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}

variable [StackModel σ] [Separate σ] {a b : X86.State σ} {value : Clock.Reading}

structure Sampling (root s t a : X86.State σ) (ra : Word) : Prop where
  savedArgs : Bio.SavedArgs root s 0x1692 42 ra
  call : CertClockCall s t a 0x1697
  entry : CertWalk root s
  saves : Binary.Change root s ((stackPtr root).toNat-24) (stackPtr root).toNat
  before : CertWalk root a
  delta : Binary.Change root a ((stackPtr root).toNat-72) (stackPtr root).toNat

theorem sampling (p : Launch.Machine.Frame root 0x1685 45 [ra]) :
    ∃ s t a, Sampling root s t a ra := by
  obtain ⟨s,t,a,h,c,e,d,w,b⟩ := request (n := 36) p
  exact ⟨s,t,a,h,c,e,d,w,b⟩

theorem Sampling.dispatch (q : Sampling root s t a ra) (m : GlobalAccess root)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, Mixed env root u [.syscall a b] ∧ CertWalk b u ∧
      Binary.Change root u ((stackPtr root).toNat-72) (stackPtr root).toNat ∧
      ((ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr root + 8 ∧
        Kept root u ∧ gpr u 0 = 0xffff9800) ∨
        ∃ v, ReceiveCall root v u 41 ra) := by
  obtain ⟨v,path,after,d,alt⟩ := resume q.savedArgs (m.keep q.saves) q.call edge reply
  have dist := q.savedArgs.dist
  have delta : Binary.Change root v ((stackPtr root).toNat-72) (stackPtr root).toNat :=
    (q.saves.expand (by omega) (Nat.le_refl _)).then (d.expand (by omega) (by omega))
  have run := Mixed.prepend q.entry.forget path
  rcases alt with ⟨late,ans⟩|go
  · obtain ⟨u,back,val⟩ := timeout late ans limit safe
    exact ⟨u,run.append back.path.forget,after.join back.path,delta.then (.still back.mem),
      .inl ⟨back.ready,back.rip,back.stack,back.kept,val⟩⟩
  obtain ⟨u,call⟩ := callReceive (n := 41) go
  have offset := go.dist
  exact ⟨u,run.append call.path.forget,after.join call.path,
    delta.then (call.delta.expand (by omega) (by omega)),.inr ⟨v,call⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
