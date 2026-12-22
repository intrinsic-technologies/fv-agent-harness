import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ProcessTransportConnectDestination
import Harness.Proofs.ProcessTransportConnectPhysical
import Harness.Proofs.ProcessTransportConnectWrites
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s a : Slot.CPU} {nic : MacAddr} {d : Nat} {vs : List Word}

theorem Linked.setupQuiet (h : Linked r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (p : Horizon r k t) (run : Simulates r k t)
    (entry : Fr s 0x27d 1 [pcAt 0x155e]) (high : globalEnd+8 ≤ (stackPtr s).toNat)
    (access : GlobalAccess s) (socket : SocketAt s z)
    (above : (stackPtr s).toNat ≤ (gpr s 7).toNat)
    (r0 : DataReadable s (gpr s 7) 8) (r8 : DataReadable s (gpr s 7+8) 8)
    (r16 : DataReadable s (gpr s 7+16) 8) (dest : Secure.Destination s)
    (hw : Resident s.external accessAddr (mac nic)) :
    let route := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t route z u ∧
      NoSend r (k+n) (k+m) ∧ SetupResult s u ∧ u.RIP = pcAt 0x155e ∧
      ConnectionData u route z ∧ ConnectWrites s u (stackPtr s).toNat ∧ Kept s u := by
  obtain ⟨u,back,walk,ip,atU,rt⟩ := setupRoute entry access above r0 r8 r16 dest hw
  cases walk with
  | nil =>
    have eq := entry.rip.symm.trans ip
    exact absurd eq (by decide)
  | cons edge rest =>
    rcases h.stepQuiet p run edge with done|⟨j,lt,here,q⟩
    · exact .inl done
    rcases here.walkQuiet p run rest with done|⟨m,le,last,more⟩
    · exact .inl done
    obtain ⟨x,dx,du⟩ := back.writes
    have cap := h.reach.tracked.valid.1
    have sx := socket.keep cap dx (.above (Nat.le_trans
      (by decide : Global.rcvbuf.toNat ≤ globalEnd) (by omega)))
    have su := sx.keep cap du (by decide)
    refine .inr ⟨m,u,by omega,last,q.join more,back,ip,
      ⟨atU,rt,su,h.reach⟩,back.protect high,?_⟩
    have free : ∀ j ∈ preserved, j ∉ ([0,1,4] : List Reg) := by decide
    exact fun j hj => back.keep j (free j hj)

theorem Linked.randomQuiet (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (req : RandomRequest s a d vs) :
    WireFromTls r t ∨ ∃ m b u, n < m ∧ Linked r k m t cfg z b ∧
      RandomBack (physicalEnv r k t) s a b u d vs ∧ NoSend r (k+n) (k+m) := by
  have ok : CallbackSite a.RIP := by rw [req.frame.rip]; decide
  rcases h.issueQuiet p dispatch req.code ok with done|⟨j,lo,lt,here,entry,q⟩
  · exact .inl done
  have nr := here.toBoundary.number (i := 33) req.number
  rcases here.nonSend p entry (by rw [nr]; decide) with done|⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeRandom here.agree req.frame.ready here.mapped live
    ret.restore req.number req.length req.span
  have ip : b.RIP = pcAt 0x2c5 := by
    rw [back.ip,entry.pc,req.frame.rip]
    rfl
  have after := ret.boundary view (by omega) hi back
  obtain ⟨u,resp⟩ := req.resume (entry.reply here.toBoundary ret hi after) back.ready ip
    back.sp back.saved back.delta
  exact .inr ⟨m,b,u,by omega,⟨after,cut,hi⟩,resp,q.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ ok))⟩

theorem Linked.selectSeed {prior next : Seed}
    (h : Linked r k n t cfg (netConnect z prior) s)
    (reach : Reach cfg (netConnect z next)) :
    Linked r k n t cfg (netConnect z next) s :=
  ⟨h.toBoundary,⟨⟨reach,h.exactOffers⟩,h.frames⟩,h.bound⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
