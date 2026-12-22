import Harness.Proofs.ProcessTransportServiceJournal
import Harness.Proofs.ProcessTransportConnectConfigure
import Harness.Proofs.ProcessTransportConnectObserved
import Harness.Proofs.ProcessTransportConnectJournalRandom

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PageTable
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s c u : Slot.CPU} {nic : MacAddr}

private theorem setupTarget {i : Nat} (early : i ≤ 0x1559) : JournalTarget (pcAt i) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro eq
    unfold pcAt at eq
    have same := congrArg (fun x : BitVec 64 => (x - JobChannel.Startup.entry).toNat) eq
    simp only [BitVec.add_comm JobChannel.Startup.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at same
    omega

theorem SetupTrace.journal (trace : SetupTrace s u) (h : JournalLinked start r k n t cfg z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u := by
  induction trace generalizing n with
  | one edge ip early _ _ =>
    rcases h.serviceStep p view forms edge (by rw [ip]; exact setupTarget early) with
      done|⟨m,lt,last⟩
    · exact .inl done
    exact .inr ⟨m,Nat.le_of_lt lt,last⟩
  | copy path ip =>
    rcases h.walkQuiet p (p.simulates view forms) path (by rw [ip]; decide) with
      done|⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,le,last⟩
  | join _ _ first second =>
    rcases first h with done|⟨i,lo,here⟩
    · exact .inl done
    rcases second here with done|⟨m,hi,last⟩
    · exact .inl done
    exact .inr ⟨m,Nat.le_trans lo hi,last⟩

theorem JournalLinked.setupReturn {a : Nat}
    (h : JournalLinked start r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (lo : a < k+n) (user : serviceUser r (k+n-1) = true)
    (entry : Retry.SetupEntry s (mac nic)) (socket : SocketAt s z)
    (before : Setup.State c 0x1559) (call : Pushed c s 0x27d (pcAt 0x155e))
    (room : globalEnd + 336 ≤ (stackPtr c).toNat) :
    let route := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    JournalCut r start t ∨ ∃ m v, n < m ∧ JournalLinked start r k m t route z v ∧
      Setup.Saved c v ∧ Setup.State v 0x155e ∧ Slot.Backed v.external.ram ∧
      globalEnd + 336 ≤ (stackPtr v).toNat ∧ ConnectionData v route z ∧
      tlsSetupBefore r (k+m+1) a [.network] := by
  obtain ⟨v,back,walk,ip,atV,rt⟩ := setupRoute entry.frame entry.globalAccess entry.height
    entry.one entry.two entry.three entry.dest entry.source
  rcases h.networkExit p (p.simulates view forms) walk (by rw [ip]; decide)
      (by rw [entry.frame.rip,ip]; decide) with done|⟨m,lt,last,_,ret⟩
  · exact .inl done
  have observed := h.toBoundary.observedNetwork last.toBoundary lo (by omega) user ret entry back
  obtain ⟨x,dx,dv⟩ := back.writes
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
  exact .inr ⟨m,v,lt,last,saved,state,last.backed view,by rw [sp]; exact room,
    ⟨atV,rt,sv,h.reach⟩,observed⟩

theorem JournalLinked.configureSetup
    (h : JournalLinked start r k n t { Harness.Spec.Deployment.destination.filter with nicMac := nic } z s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (atS : Setup.State s 0x1519) (room : globalEnd + 336 ≤ (stackPtr s).toNat)
    (src : Resident s.external accessAddr (mac nic)) (socket : SocketAt s z) :
    let route := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    JournalCut r start t ∨ ∃ m v, n < m ∧ JournalLinked start r k m t route z v ∧
      Setup.Saved s v ∧ Setup.State v 0x155e ∧ Slot.Backed v.external.ram ∧
      globalEnd + 336 ≤ (stackPtr v).toNat ∧ ConnectionData v route z ∧
      tlsSetupBefore r (k+m+1) (k+n) [.network] := by
  obtain ⟨c,u,path,preserved,atC,call,entry⟩ :=
    setupFromSteps atS (.backed (h.backed view)) src rfl
  rcases path.trace.journal h p view forms with done|⟨i,le,link⟩
  · exact .inl done
  have step := ServiceStep.ofStep atC.here (op1559 atC.wide)
    ⟨atC.rip,atC.bank.room⟩ (pinned1559 atC.wide) call.step
    (pos := by change 0 < 5; decide) (flow := by rw [call.rip]; decide)
  rcases link.serviceStepLast p view forms step (by rw [call.rip]; decide) with
    done|⟨j,lo,before,arrived,_⟩
  · exact .inl done
  have user := (arrival_iff.mp (arrived 0x27d call.rip)).1
  obtain ⟨hi,delta⟩ := path.stack
  have atCall := socket.keep h.reach.tracked.valid.1 delta (.above (by decide))
  have d := Binary.store call.mem (Nat.le_trans atC.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at d
  have atU := atCall.keep h.reach.tracked.valid.1 d
    (.above (Nat.le_trans (by decide) entry.frame.bank.free.low))
  rcases before.setupReturn (a := k+n) p view forms (by omega) user entry atU atC call
      (by rw [preserved.sp]; exact room) with done|⟨m,v,lt,last,saved,rest⟩
  · exact .inl done
  exact .inr ⟨m,v,by omega,last,preserved.join saved,rest⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
