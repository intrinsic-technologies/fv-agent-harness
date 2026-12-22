import Harness.Proofs.ProcessTransportConnectDrainLoop
import Harness.Proofs.ProcessTransportPollSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

theorem ControlCall.restore {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {i j : Nat} {vs : List Word} {seq : BitVec 32} {flags : Word}
    (call : ControlCall s t 35 vs j seq flags)
    (f : Fr s i 36 vs) (room : globalEnd + 288 ≤ (stackPtr s).toNat)
    (frame : Fr u j 0 vs) (sp : stackPtr u = stackPtr t + 8)
    (saved : Kept t u) (d : SendWrites t u (stackPtr t).toNat 152) :
    Fr u j 36 vs ∧ stackPtr u = stackPtr s ∧ Kept s u ∧
      ConnectWrites s u (stackPtr s).toNat := by
  have dist := call.depth
  have bound := (stackPtr s).isLt
  have ret : stackPtr u = stackPtr s := by
    apply BitVec.eq_of_toNat_eq
    rw [sp,BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have push := ConnectWrites.stack call.delta (by omega) (Nat.le_refl _)
  have writes := ConnectWrites.callee (depth := 152) d.poll.change (by omega) d.poll.gap d.guard
  have all := push.join (writes.widen (by omega))
  have free : ∀ j ∈ preserved, j ∉ ([1,2,4,6,7] : List Reg) := by decide
  exact ⟨⟨frame.mapped,f.wide,frame.ready,frame.rip,f.bank.next ret all.change (Nat.le_refl _)⟩,
    ret,thenKept (fun j ok => call.kept j (free j ok)) saved,all⟩

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word}

theorem Linked.closeChoice (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbea) :
    WireFromTls r t ∨ (∃ m u, Closed r k n m t cfg z root u) ∨
      ∃ m u v peer, n ≤ m ∧ Linked r k m t cfg z v ∧ NoSend r (k+n) (k+m) ∧
        ClosePoint root u pad cfg z 0xbfd ∧
        ControlCall u v 35 (closeSaved root pad []) 0xc11 z.q.nxt.toBitVec 17 ∧
        CloseWait v cfg z ∧ SendArgs v (finStamp z peer) [] ∧ StampAt v (finStamp z peer) ∧
        Segment cfg z (.fin peer.rcvNxt peer.window)
          (JobChannel.Network.TCP.packet cfg (finStamp z peer) []) := by
  rcases atS.active.finish (n := 0) atS.frame with
    ⟨_,u,path,frame,active,regs⟩|⟨_,u,v,peer,path,regs,call,active,_,args,stamp,seg⟩
  · rcases h.walkQuiet p run path.walk with done|⟨l,le,link,q⟩
    · exact .inl done
    rcases link.closeFinish p run frame (atS.context.same path.mem regs) active.phase
        active.access active.route active.socket.tx with done|⟨m,v,last⟩
    · exact .inl done
    exact .inr (.inl ⟨m,v,last.before le q⟩)
  · have frame : Fr u 0xbfd 36 (closeSaved root pad []) :=
      ⟨path.mapped,atS.frame.wide,path.ready,path.ip,atS.frame.bank.same (congrFun regs 4) path.mem⟩
    rcases h.walkQuiet p run (path.walk.join call.path) with done|⟨m,le,link,q⟩
    · exact .inl done
    exact .inr (.inr ⟨m,u,v,peer,le,link,q,
      ⟨frame,atS.context.same path.mem regs,atS.active.same path.mem⟩,call,active,args,stamp,seg⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
