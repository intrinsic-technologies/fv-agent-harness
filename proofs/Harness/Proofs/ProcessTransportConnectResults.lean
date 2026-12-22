import Harness.Proofs.ProcessTransportConnectDrainLoop
import Harness.Proofs.ProcessTransportConnectRepeat
import Harness.Proofs.ProcessTransportConnectTick

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u : Slot.CPU} {seed : Seed}

structure CloseBack (s u : Slot.CPU) (cfg : FilterConfig) (z z' : Socket) : Prop where
  back : DirectBack s u 0x1878
  data : ConnectionData u cfg z'
  idle : z'.phase = .idle
  streams : z'.streams = z.streams
  pending : z'.q.pending = z.q.pending

theorem Closed.returned (out : Closed r k n m t cfg z' s u)
    (h : Linked r k n t cfg z s) (entry : Fr s 0xba6 39 [pcAt 0x1878])
    (online : z.phase = .online) (same : Poll.Preserved z z') :
    n < m ∧ Linked r k m t cfg (netClose z') u ∧ NoSend r (k+n) (k+m) ∧
      CloseBack s u cfg z (netClose z') := by
  obtain ⟨streams,pending⟩ := same.retire online
  refine ⟨Nat.lt_of_le_of_ne out.bound ?_,out.linked,out.quiet,out.back,out.data,rfl,streams,pending⟩
  intro eq
  subst m
  have clash : pcAt 0xba6 = pcAt 0x1878 := entry.rip.symm.trans
    (h.agree.regs.rip.trans (out.linked.agree.regs.rip.symm.trans out.back.rip))
  exact absurd clash (by decide)

theorem ConnectBack.phase (res : ConnectBack s u cfg z') (online : z'.phase ≠ .online) :
    gpr u 0 = 0xffffffff := by
  rcases res.status with fail|⟨_,active,_⟩
  · exact fail
  · exact (online active.phase).elim

theorem Poll.Preserved.openStreams (same : Poll.Preserved (netConnect z seed) z')
    (idle : z.phase = .idle) (alive : z'.phase ≠ .idle) :
    z'.streams = z.streams ++ [[]] ∧ z'.q.pending = [] := by
  refine ⟨?_,same.pending⟩
  have before : z'.prior = z.prior := same.prior
  have input : z'.input = [] := same.input
  simp [Socket.streams,alive,idle,before,input]

theorem Linked.closeStart (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (entry : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    WireFromTls r t ∨ (∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ CloseBack s u cfg z z') ∨
      ∃ m u pad, n < m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
        (ClosePoint s u pad cfg z 0xbea ∨ ClosePoint s u pad cfg z 0xbd7) := by
  by_cases dead : memLoad s.external Global.state 32 = 4
  · rcases h.closeDead p run entry room wait dead with done|⟨m,u,out⟩
    · exact .inl done
    exact .inr (.inl ⟨m,u,netClose z,out.returned h entry wait.phase (.refl z)⟩)
  rcases h.beginClose p run view dispatch entry room wait dead with
    done|⟨m,u,pad,lt,link,q,frame,ctx,active⟩
  · exact .inl done
  refine .inr (.inr ⟨m,u,pad,lt,link,q,?_⟩)
  cases drained : z.q.una.toBitVec == z.q.nxt.toBitVec with
  | true =>
    rw [drained] at frame
    exact .inl ⟨frame,ctx,active⟩
  | false =>
    rw [drained] at frame
    exact .inr ⟨frame,ctx,active⟩

theorem Linked.connectStart {prior : Seed}
    (h : Linked r k n t cfg (netConnect z prior) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (entry : Fr s 0x2a3 41 [pcAt 0x1568])
    (room : globalEnd+328 ≤ (stackPtr s).toNat) (idle : z.phase = .idle)
    (data : ConnectionData s cfg z) :
    WireFromTls r t ∨ ∃ m u seed, n < m ∧ Linked r k m t cfg (netConnect z seed) u ∧
      NoSend r (k+n) (k+m) ∧
      (ConnectBack s u cfg (netConnect z seed) ∨
       ∃ pad, ConnectPoint s u pad cfg (netConnect z seed) 0x36c) := by
  rcases h.beginConnect p run view dispatch entry room idle data with
    done|⟨l,v,seed,lt,here,pre,⟨back,fail⟩|⟨pad,frame,ctx,depth,wait,_,_⟩⟩
  · exact .inl done
  · exact .inr ⟨l,v,seed,lt,here,pre,.inl ⟨back,by simp [netConnect],.inl fail⟩⟩
  rcases here.startDeadline p run view dispatch frame ctx depth room wait with
    done|⟨m,u,hi,last,post,f,c,d,w⟩
  · exact .inl done
  exact .inr ⟨m,u,seed,by omega,last,pre.join post,.inr ⟨pad,f,c,d,room,w⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
