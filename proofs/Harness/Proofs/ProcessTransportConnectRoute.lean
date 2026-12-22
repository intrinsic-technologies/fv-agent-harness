import Harness.Proofs.ProcessTransportConnectOpen
import Harness.Proofs.ProcessTransportConnectWait

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {cfg : FilterConfig}

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ}

theorem SeedResult.route (h : SeedResult s t) (r : SendRoute s cfg) : SendRoute t cfg := by
  obtain ⟨u,v,du,dv,dt⟩ := h.stores
  have a := r.keep du (by decide)
  have b : SendRoute v cfg :=
    ⟨dv.higher a.next (by decide) (by change (config+6).toNat + 6 ≤ _; decide),
     dv.higher a.nic (by decide) (by change config.toNat + 6 ≤ _; decide),
     (loadAbove dv _ _ (by decide) (by decide)).trans a.src,
     (loadAbove dv _ _ (by decide) (by decide)).trans a.dst,
     (loadAbove dv _ _ (by decide) (by decide)).trans a.port⟩
  exact b.keep dt (by decide)
end

variable {s t a b : Slot.CPU} {env : Environment Slot.Mem}
    {n : Nat} {vs : List Word} {sock : Socket}

theorem RandomBack.opening (r : RandomBack env s a b t n vs) (full : gpr b 0 = 6)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (atS : SocketAt s sock) (idle : sock.phase = .idle) (ok : Reach cfg sock) :
    ∃ u seed pad, CertWalk b u ∧ SeedResult t u ∧ ConnectWait u cfg (netConnect sock seed) ∧
      (netConnect sock seed).streams = sock.streams ++ [[]] ∧
      Fr u 0x352 n (pad :: gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) ∧
      stackPtr u = stackPtr t ∧ gpr u 3 = gpr s 7 ∧ gpr u 14 = 0 := by
  obtain ⟨u,seed,pad,h,reached,atU,streams,frame,rights,sp,timeout,resend⟩ :=
    r.initialize full access atS idle ok
  have low : floor ≤ (stackPtr t).toNat := by rw [← sp]; exact frame.bank.free.low
  have rt := h.route (route.keep r.delta (Nat.le_trans (by decide) low))
  have size : (memLoad u.external Global.rcv_len 64).toNat ≤ 65536 := by
    change (memLoad u.external 0x10002f2a8 64).toNat ≤ 65536
    rw [h.reset.rcvLen]
    decide
  exact ⟨u,seed,pad,r.after.join h.path,h,
    ⟨⟨rights,rt,atU,reached⟩,size,.inl rfl,fun _ => resend⟩,streams,frame,sp,timeout,resend⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
