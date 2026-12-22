import Harness.Proofs.Guarantees.SegmentArgs
import Harness.Proofs.Guarantees.SegmentBase
import Harness.Proofs.Guarantees.SegmentWalk
import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessTransportBioTraceGate
import Harness.Proofs.ProcessTransportBioTraceLoop
import Harness.Proofs.ProcessTransportReadDeltaNetwork
import Harness.Proofs.ProcessTransportProtectedStack
import Harness.Proofs.ProcessTransportProtectedStableStack
import Harness.Proofs.ProcessTransportProtectedStableCopy
import Harness.Proofs.ProcessTransportTraceSender
import Harness.Proofs.ProcessTransportPollTraceCalls
import Harness.Proofs.ProcessTransportPollTraceTail
import Harness.Proofs.Transport.ReceiveRoutineProtected

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut certQuiet)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

private theorem senderInputs : Bio.TraceInputs := by
  have advance : ServiceTrace.AdvanceThrough := ServiceTrace.advanceThrough
  have tx : TraceSendSegment := traceSendSegment advance certQuiet
  have push : TracePushOnline := tracePushActive advance certQuiet
  have poll : TracePollOnlineAbove := tracePollOnlineAbove advance certQuiet tx Poll.traceTailCallAbove
  exact ⟨⟨advance,certQuiet⟩,stablePush,stableCopyCallApart,protectedPacketStores,push,poll⟩

section
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill

private theorem sendReturn {root s : Slot.CPU} {n : Nat} {ra : Word}
    (p : Launch.Machine.Frame s 0x1680 n (Bio.saved root ra)) (code : mbedCode ra) :
    ∃ t, CleanProtectedWalk s t ∧ t.RIP = ra ∧ t.external = s.external := by
  obtain ⟨limit,safe,_⟩ := libraryReturn code
  obtain ⟨a,pa,sa⟩ := Launch.Machine.popFrame p
    (c := ⟨0x1680,[0x5b]⟩) (pinned1680 p.wide)
    0x1681 3 1 (op1680 p.wide).step (op1680 p.wide).writes rfl rfl rfl
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame pa
    (c := ⟨0x1681,[0x41,0x5e]⟩) (pinned1681 p.wide)
    0x1683 14 2 (op1681 p.wide).step (op1681 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame pb
    (c := ⟨0x1683,[0x5d]⟩) (pinned1683 p.wide)
    0x1684 5 1 (op1683 p.wide).step (op1683 p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := Binary.ret (pc.site (c := ⟨0x1684,[0xc3]⟩) (pinned1684 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  have xa := CertStep.ofStep (Bio.atFrame p) (op1680 p.wide) ⟨p.rip,p.bank.used.1⟩
    (pinned1680 p.wide) (by decide) (by rw [pa.rip]; decide) sa.step
  have xb := CertStep.ofStep (Bio.atFrame pa) (op1681 p.wide) ⟨pa.rip,pa.bank.used.1⟩
    (pinned1681 p.wide) (by decide) (by rw [pb.rip]; decide) sb.step
  have xc := CertStep.ofStep (Bio.atFrame pb) (op1683 p.wide) ⟨pb.rip,pb.bank.used.1⟩
    (pinned1683 p.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have xr := CertStep.ofStep (Bio.atFrame pc) (op1684 p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact limit⟩
    (pinned1684 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; exact safe.edge 0x1684) last.step
  have wa := ProtectedWalk.one xa (.still sa.mem) (HighMain.BootTime.target pa.rip)
  have wb := ProtectedWalk.one xb (.still sb.mem) (HighMain.BootTime.target pb.rip)
  have wc := ProtectedWalk.one xc (.still sc.mem) (HighMain.BootTime.target pc.rip)
  have addr : t.RIP = ra := last.rip.trans pc.bank.top
  have wr := ProtectedWalk.one xr (.still last.mem)
    (RecvBlock.Routine.protectedReturn (u := t) (by rw [addr]; exact code))
  exact ⟨t,wa.join (wb.join (wc.join wr)),addr,last.mem.trans (sc.mem.trans (sb.mem.trans sa.mem))⟩

private theorem sendStatus {root s t : Slot.CPU} {env : Secure.Environment Slot.Mem}
    {reading : Clock.Reading} (d : Bio.Dispatch env root s 43 (stackTop root) reading)
    (out : Binary.Returned s t Secure.dataStart) (code : mbedCode (stackTop root)) :
    ∃ v, CleanProtectedWalk t v ∧ v.RIP = stackTop root ∧ v.external = t.external := by
  have p := d.point
  have h : Launch.Machine.Frame t 0x166c 0 (Bio.saved root (stackTop root)) :=
    ⟨p.next out.delta (by decide),p.wide,out.ready,
      out.rip.trans p.bank.top,p.bank.pop out.rsp out.delta (Nat.le_refl _)⟩
  obtain ⟨b,pb,kb,_⟩ := Bio.protectCheckResult (Bio.atFrame h)
  have sb : stackPtr b = stackPtr t := kb 4 (by decide)
  have q := Bio.afterFrame h (Bio.callbackPath pb) sb
  obtain ⟨v,leave,ip,mem⟩ := sendReturn q code
  exact ⟨v,pb.safe.join leave,ip,mem.trans pb.mem⟩

end

variable {r : KernelRun} {k t i j : Nat} {f : SecureForeign} {u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {p : Peer}

private theorem senderExit {a top : Nat} {s v : Slot.CPU}
    (run : ServiceTrace.Run r k t) (pos : Bio.TraceAt r k j a t top s)
    (walk : CleanProtectedWalk s v) (away : s.RIP ≠ pcAt ServiceSite.post) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) j t fun l => Boundary r l v := by
  rcases pos.split (helperThrough run (CleanProtectedWalk.forget walk) away
      (Nat.le_trans pos.beginAt pos.le) pos.bound pos.here) with
    cut | ⟨l,al,lt,path,last⟩
  · exact .inl cut
  · exact .inr ⟨l,Nat.le_trans pos.le al,lt,path,last⟩

theorem traceSend (run : ServiceTrace.Run r k t) (ki : k ≤ j) (jt : j ≤ t)
    (dest : Boundary r j u) (reach : Reach cfg z) (online : z.phase = .online)
    (net : Recv.NetworkAt u cfg z p)
    (args : bioArguments (slotCpu r (i+1)) (slotCpu r j))
    (site : Http.Cpu.At u 0x1630) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) j t fun m =>
      ∃ y q v, Boundary r m v ∧ Reach cfg y ∧ y.phase = .online ∧
        Recv.NetworkAt v cfg y q ∧ y.prior = z.prior ∧
        LibraryChanges f u v (stackPtr (slotCpu r (i+1))).toNat ∧ mbedCode v.RIP := by
  obtain ⟨abi,space⟩ := bioArgs dest args (.inl site.ip)
  have room : Launch.Machine.srcEnd + 376 ≤ (stackPtr u).toNat := space
  obtain ⟨_,_,code,_,_,_,_,source,_⟩ := abi (.inl site.ip)
  have caller : mbedCode (stackTop u) := code
  obtain ⟨bs,bytes,len⟩ := source site.ip
  have h := Bio.Offered.ofArgs abi site (backed dest run ki jt) bytes len
  obtain ⟨input,live,network⟩ := freshNetworkOffer reach online net
  have st := h.start network.access network.sock network.peer network.route live online rfl
  have inputs := senderInputs
  obtain ⟨a,b,x,req,walk⟩ := Bio.protectAsk (n := 38) h.frame inputs.save (by omega)
  refine (helperThrough run (CleanProtectedWalk.forget walk.path)
    (by rw [h.frame.rip]; decide) ki jt dest).bind ?_
  intro l jl lt _ here
  refine (ServiceTrace.helperClockSite (zone := SiteScope.noFill) run req.call
    (by have := req.args.dist; omega) (Nat.le_trans ki jl) lt here).bind ?_
  rintro m lm mt _ ⟨_,y,reading,next,edge,resp,_⟩
  have km := Nat.le_trans (Nat.le_trans ki jl) lm
  have away : y.RIP ≠ pcAt ServiceSite.post := by rw [resp.ip]; decide
  obtain ⟨c,test,check⟩ :=
    req.protectTest (env := physicalEnv r k t) h.frame network.access edge resp
  cases timely : Secure.inTime reading.ns (memLoad u.external Secure.deadlineAddr 64)
      (memLoad u.external Secure.finishByAddr 64) with
  | false =>
    have frame := test.args
    rw [timely] at frame
    obtain ⟨v,leave,ip,mem⟩ := sendReturn (root := u) frame.point caller
    rcases helperThrough run (CleanProtectedWalk.forget (check.path.join leave)) away km mt next with
      cut | ⟨e,je,et,path,last⟩
    · exact .inl cut
    have delta : Binary.Change u v ((stackPtr u).toNat - 72) (stackPtr u).toNat :=
      test.delta.then (.still mem)
    have state := h.preserve st delta
    have writes : SendWrites u v (stackPtr u).toNat 376 :=
      (h.scratchWrites delta).expand (by omega) (Nat.le_refl _)
    exact .inr ⟨e,je,et,path,offer (journalSocket z input) bs,p,v,last,state.pending.reach,
      state.pending.online,⟨state.socket,state.link,state.route,state.access⟩,rfl,
      .ofSend writes room abi site,by rw [ip]; exact caller⟩
  | true =>
    obtain ⟨s,d,push⟩ := test.protectDispatch (n := 43) inputs.save (by omega) timely
    refine (helperThrough run (CleanProtectedWalk.forget (check.join push).path)
      away km mt next).bind ?_
    intro n mn nt _ start
    have after : Bio.TraceAt r k n n t (stackPtr u).toNat s :=
      ⟨start,Nat.le_trans km mn,Nat.le_refl _,nt,ServiceTrace.During.empty,CleanLow.empty,.nil⟩
    have state := h.preserve st d.delta
    have depth := d.dist
    have size : (gpr s 6).toNat = bs.length := by rw [d.length,h.length]
    rcases state.traceThrough d.point (by omega) d.pointer size run inputs after (by omega) with
      cut | ⟨later,w,z',q,used,_,resumed,same,out⟩
    · exact .inl cut
    obtain ⟨v,leave,ip,mem⟩ := sendStatus d out.out caller
    rcases senderExit run resumed leave (by rw [out.out.rip,d.point.bank.top]; decide) with
      cut | ⟨e,je,et,path,last⟩
    · exact .inl cut
    have enter : SendWrites u s (stackPtr u).toNat 376 :=
      (h.scratchWrites d.delta).expand (by omega) (Nat.le_refl _)
    have writes := enter.join (out.writes.expand (by omega) (by omega))
    have final := out.state.same (t := v) mem
    exact .inr ⟨e,je,et,path,z',q,v,last,final.pending.reach,final.pending.online,
      ⟨final.socket,final.link,final.route,final.access⟩,same.prior,
      .ofSend (writes.join (.still mem)) room abi site,by rw [ip]; exact caller⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
