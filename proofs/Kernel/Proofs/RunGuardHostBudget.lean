import Kernel.Proofs.RunGuardHostCommands
import Kernel.Proofs.NetRunBudget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z d a : PlatformState} {i j l u : Nat}

theorem HostReply.retained (hb : Booted pin w e b)
    (reply : HostReply w e sig b i x j z l d) :
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x l d ∧
    Frame (nicFixed w) x.cpu.external d.cpu.external := by
  obtain ⟨k,y,host,path,ret⟩ := reply.result
  exact ⟨host.path.trans path,(PortCodec.hostFrame host.call).trans
    (ret.frame.mono fun _ hp => hostKept hb.1 (.inl (.inl hp)))⟩

theorem AttrReply.retained (hb : Booted pin w e b)
    (attrs : AttrReply w e sig b x l d u a) :
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) l d u a ∧
    Frame (nicFixed w) d.cpu.external a.cpu.external := by
  obtain ⟨t,c,req,path,ret⟩ := attrs.result
  have first : Frame (nicFixed w) d.cpu.external c.cpu.external := by
    apply req.frame.mono
    intro p hp
    refine ⟨hp.1,?_⟩
    have off := hp.2.2.1
    unfold Window at off ⊢
    omega
  have steps := req.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  exact ⟨steps.trans path,first.trans
    (ret.frame.mono fun _ hp => attrKept hb.1 (.inl (.inl hp)))⟩

theorem HostReply.budget (hb : Booted pin w e b) (armed : HostArmed w e sig b i x j z)
    (reply : HostReply w e sig b i x j z l d) :
    Frame NetRun.BudgetBytes b.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,_,ret,out,post,_⟩ := armed.reset.post.1
  have kept := post.frame.trans (reply.retained hb).2
  exact (NetRun.afterResponse ret hb out).budget.trans
    (kept.mono fun _ hp => NetRun.BudgetBytes.nic hp hb.1)

theorem AttrReply.budget (hb : Booted pin w e b) (armed : HostArmed w e sig b i x j z)
    (reply : HostReply w e sig b i x j z l d) (attrs : AttrReply w e sig b x l d u a) :
    Frame NetRun.BudgetBytes b.cpu.external a.cpu.external :=
  (reply.budget hb armed).trans
    ((attrs.retained hb).2.mono fun _ hp => NetRun.BudgetBytes.nic hp hb.1)

end Kernel.Proofs.Direct.RunGuardCold
