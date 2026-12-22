import Harness.Proofs.ProcessTransportIssue
import Harness.Proofs.ProcessTransportProtectedRestore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s u t : X86.State σ} {j : Nat}

theorem protectedSyscallArgumentsDepth (p : At s 0xee7) :
    ∃ t, DepthPath 0 s t 0xef3 ∧ gpr t 0 = gpr s 7 ∧ gpr t 7 = gpr s 6 ∧
      gpr t 6 = gpr s 2 ∧ gpr t 5 = stackPtr s ∧ Keep s t [0,5,6,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opee7 p.wide) 0xeea 5 (gpr s 4)
    (pinnedee7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opeea p.wide) 0xeed 0 (gpr a 7)
    (pinnedeea p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opeed p.wide) 0xef0 7 (gpr b 6)
    (pinnedeed p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opef0 p.wide) 0xef3 6 (gpr c 2)
    (pinnedef0 p.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; rfl
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

theorem protectedSyscallArguments (p : At s 0xee7) :
    ∃ t, StablePath 0 s t 0xef3 ∧ gpr t 0 = gpr s 7 ∧ gpr t 7 = gpr s 6 ∧
      gpr t 6 = gpr s 2 ∧ gpr t 5 = stackPtr s ∧ Keep s t [0,5,6,7] := by
  obtain ⟨t,path,args⟩ := protectedSyscallArgumentsDepth p
  exact ⟨t,path.toStablePath,args⟩

theorem protectedSyscallReturn [zone : SiteScope] (first : CertStep s u) (second : CertStep u t)
    (pop : u.external = s.external) (leave : t.external = u.external)
    (pc : u.RIP = pcAt 0xef6) (ip : t.RIP = pcAt j)
    (ordinary : ProtectedOffset j := by decide) : ProtectedWalk s t :=
  (SendTrace.readStep first pop pc).join (SendTrace.readStep second leave ip ordinary)

theorem stableSyscallReturn [zone : SiteScope] (first : CertStep s u) (second : CertStep u t)
    (pop : u.external = s.external) (leave : t.external = u.external)
    (pc : u.RIP = pcAt 0xef6) (ip : t.RIP = pcAt j)
    (ordinary : ProtectedOffset j := by decide) : ProtectedWalk s t ∧ StableWalk 0 s t :=
  ⟨protectedSyscallReturn (zone := zone) first second pop leave pc ip ordinary,
    (StableWalk.still first.next pop).join (.still second.next leave)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
