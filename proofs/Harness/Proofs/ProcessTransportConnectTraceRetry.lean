import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTracePackets
import Harness.Proofs.ProcessTransportConnectTraceTests
import Harness.Proofs.ProcessTransportConnectTrace
import Harness.Proofs.ProcessTransportConnectRetry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees _root_.Harness.Spec.Headline
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame

variable {s u : Slot.CPU} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket}

private theorem protectedCountSyn (p : At s 0x396) (a : GlobalAccess s) :
    ∃ t, At t 0x3a2 ∧ ProtectedWalk s t ∧ gpr t = gpr s ∧
      Binary.Change s t 0x10002f2f0 0x10002f2f8 ∧
      memLoad t.external 0x10002f2f0 64 = memLoad s.external 0x10002f2f0 64 +
        (if gpr s 14 == 0 then 0 else 1) := by
  obtain ⟨b,pb,gb⟩ := protectedSynCount p
  cases hz : gpr s 14 == 0 with
  | true =>
    rw [hz] at pb
    exact ⟨b,pb.toAt,pb.safe,gb,.still pb.mem,by rw [pb.mem]; simp⟩
  | false =>
    rw [hz] at pb
    have data := a.same pb.mem
    have w : DataWritable b 0x10002f2f0 8 := data.write (by decide)
    obtain ⟨t,pt,st⟩ := countRetransmit pb.toAt w (data.rmw (by decide))
    have cert := CertStep.ofStep pb.toAt (op39b p.wide)
      ⟨pb.ip,w,data.rmw (x := 0x10002f2f0) (n := 8) (by decide)⟩ (pinned39b p.wide)
      (by decide) (by rw [pt.ip]; decide) st.next
    have write := PacketStore.mk st cert
    exact ⟨t,pt,pb.safe.join (write.network (by decide) (by decide)),st.regs.trans gb,
      (Binary.Change.still pb.mem).then st.change,
      by rw [readBack st rfl (by decide),pb.mem]; rfl⟩

theorem protectedAfterSyn (p : Fr s 0x392 n vs) (a : GlobalAccess s)
    (ok : Reach cfg sock) (atS : SocketAt s sock) (success : (dword s 0).msb = false) :
    ∃ u, ProtectedWalk s u ∧ Rearmed s u n vs sock := by
  obtain ⟨b,pb,gb⟩ := protectedSynReturn ⟨p.mapped,p.ready,p.wide,p.rip⟩
  rw [success] at pb
  obtain ⟨c,pc,wc,gc,dc,count⟩ := protectedCountSyn pb.toAt (a.same pb.mem)
  obtain ⟨u,pu,gu⟩ := protectedSynRearm pc
  have ch := ((Binary.Change.still pb.mem).then dc).then (.still pu.mem)
  have sp : stackPtr u = stackPtr s := by change gpr u 4 = _; rw [gu,gc,gb]; rfl
  have path := pb.safe.join (wc.join pu.safe)
  refine ⟨u,path,CleanProtectedWalk.forgetWalk path.walk,⟨pu.mapped,p.wide,pu.ready,pu.ip,
    p.bank.next sp ch (Nat.le_trans (by decide : 0x10002f2f8 ≤ floor) p.bank.free.low)⟩,
    ch,a.keep ch,atS.keep ok.tracked.valid.1 ch (by decide),sp,?_,?_,?_⟩
  · rw [gu,gc,gb]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gu,gc,gb]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [pu.mem,count,pb.mem,gb]

variable {r : KernelRun} {k t start i j : Nat} {z : Socket}
  {act : _root_.Harness.Proofs.Headline.Transport.Action} {stamp : JobChannel.Network.TCP.Stamp}

theorem Here.send (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (tx : TraceSendSegment)
    (frame : Fr s 0x3f4 35 (pcAt j :: vs)) (data : ConnectionData s cfg z)
    (st : StampAt s stamp) (args : SendArgs s stamp [])
    (seg : Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp []))
    (high : Launch.Machine.srcEnd + 152 ≤ (stackPtr s).toNat)
    (limit : (pcAt j).toNat < 0x100004c6e := by decide)
    (safe : SafeReturn (pcAt j) := by decide) (dst : ProtectedOffset j := by decide) :
    LowCut r k t start ∨ ∃ m u, ∃ ok : Bool, i < m ∧
      Here r k t start m cfg (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      SendResult s u j vs cfg ok := by
  rcases helperUntilReturn (tx (d := 16) run h.lo h.bound h.toBoundary h.reach frame
      data.access data.route st args seg limit safe dst high) with
    done | ⟨m,im,mt,tail,lt,v,ok,after,reach,out,clean,_⟩
  · exact .inl (h.stopLow done)
  exact .inr ⟨m,v,ok,lt,h.next im mt tail after reach clean,out⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
