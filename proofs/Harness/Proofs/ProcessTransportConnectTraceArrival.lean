import Harness.Proofs.ProcessTransportConnectTraceSetup
import Harness.Proofs.ProcessTransportConnectTracePrepare
import Harness.Proofs.ProcessTransportConnectConfigure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (ServiceQuiet CertQuiet)
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k t start i : Nat} {z : Socket} {s c u : Slot.CPU} {nic : MacAddr}

theorem Here.setupReturn
    (h : Here r k t start i { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (entry : Retry.SetupEntry s (mac nic)) (socket : SocketAt s z)
    (before : Setup.State c 0x1559) (call : Pushed c s 0x27d (pcAt 0x155e)) :
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    LowCut r k t start ∨ ∃ m v, i ≤ m ∧ Here r k t start m cfg z v ∧
      Setup.Saved c v ∧ Setup.State v 0x155e ∧ ConnectionData v cfg z := by
  obtain ⟨v,back,path⟩ := protectedNetSetup entry.frame
    (Nat.lt_of_lt_of_le (by decide) entry.frame.wide)
    (entry.globalAccess.config entry.one entry.two entry.three) entry.height entry.high rfl
  have ip := back.rip.trans entry.frame.bank.top
  rcases h.walk run walk path ip with done | ⟨m,le,last⟩
  · exact .inl done
  obtain ⟨x,dx,dv⟩ := back.writes
  have atV := (entry.globalAccess.keep dx).keep dv
  have rt := back.copied.route atV entry.dest entry.source
  have cap := h.reach.tracked.valid.1
  have high := entry.high
  have sx := socket.keep cap dx (.above (Nat.le_trans
    (by decide : Global.rcvbuf.toNat ≤ globalEnd) (by omega)))
  have sv := sx.keep cap dv (by decide)
  have writes := back.protect high
  have kept : Kept s v := by
    have free : ∀ j ∈ preserved, j ∉ ([0,1,4] : List Reg) := by decide
    exact fun j hj => back.keep j (free j hj)
  obtain ⟨_,d,flags,dist⟩ := before.toPoint.push call
  have sp : stackPtr v = stackPtr c := by
    rw [back.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  have saved := Setup.Saved.stable (d.join (writes.delta.widen (by omega))) sp
    (flags.then writes.flags)
  have regs := thenKept (singleKept call.keep) kept
  have state : Setup.State v 0x155e := before.carry saved back.ready ip
    ((regs 3 (by decide)).trans before.bx) (regs 14 (by decide)) (regs 5 (by decide))
  exact .inr ⟨m,v,le,last,saved,state,atV,rt,sv,h.reach⟩

theorem Here.configureSetup
    (h : Here r k t start i { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (run : ServiceTrace.Run r k t) (go : ServiceQuiet) (walk : CertQuiet)
    (atS : Setup.State s 0x1519) (src : Resident s.external accessAddr (mac nic))
    (socket : SocketAt s z) :
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    LowCut r k t start ∨ ∃ m v, i < m ∧ Here r k t start m cfg z v ∧
      Setup.Saved s v ∧ Setup.State v 0x155e ∧ ConnectionData v cfg z := by
  obtain ⟨c,u,path,saved,atC,call,entry⟩ :=
    prepareSetup atS (.backed (h.backed run)) src rfl
  rcases path.advance h run go walk with done | ⟨l,le,link⟩
  · exact .inl done
  have step := ServiceStep.ofStep atC.here (op1559 atC.wide)
    ⟨atC.rip,atC.bank.room⟩ (pinned1559 atC.wide) call.step
    (pos := by change 0 < 5; decide) (flow := by rw [call.rip]; decide)
  have d := Binary.store call.mem (Nat.le_trans atC.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at d
  have high : globalEnd ≤ (stackPtr u).toNat := by have := entry.high; omega
  rcases link.service run go step (.stack d high) (by rw [atC.rip]; decide)
      (by rw [atC.rip]; decide) call.rip with done | ⟨j,lt,before⟩
  · exact .inl done
  obtain ⟨_,delta⟩ := path.stack
  have atCall := socket.keep h.reach.tracked.valid.1 delta (.above (by decide))
  have atU := atCall.keep h.reach.tracked.valid.1 d
    (.above (Nat.le_trans (by decide) high))
  rcases before.setupReturn run walk entry atU atC call with done | ⟨m,v,hi,last,back,rest⟩
  · exact .inl done
  exact .inr ⟨m,v,by omega,last,saved.join back,rest⟩

theorem Here.enterConnectLow
    (h : Here r k t start i (AppWalk.config r k) z s)
    (run : ServiceTrace.Run r k t) (go : ServiceQuiet) (walk : CertQuiet)
    (atS : Setup.State s 0x1519)
    (src : Resident s.external accessAddr (mac (AppWalk.config r k).nicMac))
    (socket : SocketAt s z) (idle : z.phase = .idle) (sp : stackPtr s = 0x103fef930) :
    LowCut r k t start ∨ ∃ m v c u, i < m ∧
      Here r k t start m (AppWalk.config r k) (netConnect z z.seed) u ∧
      Setup.Saved s v ∧ ConnectEntry v c u (AppWalk.config r k) z := by
  rcases Here.configureSetup (nic := (AppWalk.config r k).nicMac) h run go walk atS src socket
      with done | ⟨j,v,lt,before,saved,state,data⟩
  · exact .inl done
  obtain ⟨c,u,entry⟩ := connectEntry state (before.backed run)
    (by rw [saved.sp,sp]; decide) data
  obtain ⟨move,call⟩ := entry.edges state
  have same : c.external = v.external := by
    obtain ⟨a,step,_,_,mem⟩ :=
      Ops.advance (i := op155e state.wide) (pinned155e state.wide) state.mapped state.ready state.rip
    have put : ((op155e state.wide).effect v).writes = [⟨.reg 7,0x2710⟩] := rfl
    rw [put] at mem
    rw [CoreTransfer.deterministic entry.move step]
    exact mem
  rcases before.service run go move (.still same) (by rw [state.rip]; decide)
      (by rw [state.rip]; decide) entry.before.rip with done | ⟨l,hi,link⟩
  · exact .inl done
  have d := Binary.store entry.call.mem
    (Nat.le_trans entry.before.bank.room.low MemoryLayout.limit_le)
  rw [← entry.call.sp] at d
  rcases link.service run go call (.stack d entry.point.top) (by rw [entry.before.rip]; decide)
      (by rw [entry.before.rip]; decide) entry.call.rip with done | ⟨m,ord,last⟩
  · exact .inl done
  exact .inr ⟨m,v,c,u,by omega,last.model (Reach.next (.connect z.seed) last.reach idle),saved,entry⟩

theorem Here.enterCloseLow {vs : List Word} (h : Here r k t start i (AppWalk.config r k) z s)
    (run : ServiceTrace.Run r k t) (go : ServiceQuiet) (atS : Point s 0x1873 6 vs)
    (wait : CloseWait s (AppWalk.config r k) z) (sp : stackPtr s = 0x103fef960) :
    LowCut r k t start ∨ ∃ m u, i < m ∧ Here r k t start m (AppWalk.config r k) z u ∧
      CloseEntry s u (AppWalk.config r k) z := by
  obtain ⟨u,entry⟩ := closeEntry (n := 5) atS (h.backed run) (by rw [sp]; decide) wait
  have step := ServiceStep.ofStep atS.here (op1873 atS.wide)
    ⟨atS.rip,atS.bank.room⟩ (pinned1873 atS.wide) entry.call.step
    (pos := by change 0 < 5; decide) (flow := by rw [entry.call.rip]; decide)
  have d := Binary.store entry.call.mem (Nat.le_trans atS.bank.room.low MemoryLayout.limit_le)
  rw [← entry.call.sp] at d
  have high : globalEnd ≤ (stackPtr u).toNat := by have := entry.stack.high; omega
  rcases h.service run go step (.stack d high) (by rw [atS.rip]; decide)
      (by rw [atS.rip]; decide) entry.call.rip with done | ⟨m,lt,last⟩
  · exact .inl done
  exact .inr ⟨m,u,lt,last,entry⟩

theorem Here.enterClose {vs : List Word} (h : Here r k t start i (AppWalk.config r k) z s)
    (run : ServiceTrace.Run r k t) (go : ServiceQuiet) (atS : Point s 0x1873 6 vs)
    (wait : CloseWait s (AppWalk.config r k) z) (sp : stackPtr s = 0x103fef960) :
    Cut r k t start ∨ ∃ m u, i < m ∧ Here r k t start m (AppWalk.config r k) z u ∧
      CloseEntry s u (AppWalk.config r k) z := by
  rcases h.enterCloseLow run go atS wait sp with cut | done
  · exact .inl cut.1
  · exact .inr done

theorem Here.enterConnect
    (h : Here r k t start i (AppWalk.config r k) z s)
    (run : ServiceTrace.Run r k t) (go : ServiceQuiet) (walk : CertQuiet)
    (atS : Setup.State s 0x1519)
    (src : Resident s.external accessAddr (mac (AppWalk.config r k).nicMac))
    (socket : SocketAt s z) (idle : z.phase = .idle) (sp : stackPtr s = 0x103fef930) :
    Cut r k t start ∨ ∃ m v c u, i < m ∧
      Here r k t start m (AppWalk.config r k) (netConnect z z.seed) u ∧
      Setup.Saved s v ∧ ConnectEntry v c u (AppWalk.config r k) z := by
  rcases h.enterConnectLow run go walk atS src socket idle sp with cut | done
  · exact .inl cut.1
  · exact .inr done

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
