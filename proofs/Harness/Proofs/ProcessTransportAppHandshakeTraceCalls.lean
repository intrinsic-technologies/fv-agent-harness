import Harness.Proofs.ProcessTransportAppHandshakeTracePaths
import Harness.Proofs.ProcessTransportAppHandshakeSample
import Harness.Proofs.ProcessTransportAppEntryActive
import Harness.Proofs.HighStrcmpProtectedSpec
import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.Guarantees.TlsJournalTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall certQuiet protectedCleanThrough)
open _root_.Harness.Spec.ServiceSecurity (SetupOp slotCpu)
open ServiceTrace (Through)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i t n src ret dst : Nat} {z : Socket}
    {root s a u : Slot.CPU} {op : SetupOp} {bs : Bytes}

private theorem pushWrite (p : Secure.Setup.State a src) (push : Pushed a u dst (pcAt ret))
    (sp : stackPtr a = 0x103fef930) : ProtectedWrite a u := by
  have ch := Binary.store push.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  exact .stack ch (by rw [pushAddr,sp]; decide)

theorem TraceLive.compare (h : TraceLive r k i t root n z s)
    (strcmp : ProtectedStrcmp) (run : ServiceTrace.Run r k t)
    (p : Secure.Setup.State s 0x15e1) (data : ToolsArgs.CStringAt s (gpr s 0) bs)
    (bound : (gpr s 0).toNat + (bs ++ [0]).length ≤ Secure.globalEnd) :
    RegularCut r k i t ∨ ∃ m v, n ≤ m ∧ TraceLive r k i t root m z v ∧
      Secure.Setup.State v 0x15f0 ∧ Secure.Setup.Saved s v ∧
      (dword v 0 = 0 ↔ bs = "http/1.1".toUTF8.data.toList) := by
  have cmp : NameBody s CleanProtectedWalk := by
    intro x xs ys sp top safe site layout args
    have above : Launch.Machine.srcEnd ≤ (pushAddr x).toNat := by
      unfold pushAddr at sp ⊢
      rw [sp,h.link.caller.sp]
      decide
    obtain ⟨v,code,returned,proof,eq⟩ := strcmp (xs := xs) (ys := ys) above
      (by rw [top]; decide) safe site layout args
    exact ⟨v,code,returned,CleanProtectedWalk.ofReturn proof returned,eq⟩
  obtain ⟨b,x,v,path,q,sp,push,edge,body,last,same,d,eq⟩ := compareNameWith cmp p data bound
  have moves : Through (Regular r k t) (fun j => ¬ AtCall r j) n t
      (fun m => Boundary r m v ∧ CleanLow r n m) := by
    apply Through.bind (AppSend.lowPath run h.link.lo h.link.hi h.link.here
      (by rw [p.rip]; decide) h.link.notFill path.unchanged)
    rintro l nl lt _ ⟨before,first⟩
    have kl := Nat.le_trans h.link.lo nl
    apply Through.bind (AppSend.lowStep run kl lt before edge (by rw [q.rip]; decide)
      (by rw [q.rip]; decide) (pushWrite q push (sp.trans h.link.caller.sp))
      (protectedAt push.rip) (fun _ dest => TlsEntrySp.Observation.offset dest push.rip))
    rintro j lj jt _ ⟨_,_,_,_,entry,second⟩
    rcases protectedCleanThrough ServiceTrace.advanceThrough certQuiet
        run.horizon run.view run.forms body (Nat.le_trans kl lj) jt entry
        (fun dest => TlsEntrySp.Observation.offset dest last.rip) with
      ⟨steps,cut⟩ | ⟨m,jm,mt,steps,atV⟩
    · exact .inl ⟨fun x lo hi => (steps x lo hi).1,cut⟩
    have third : CleanLow r j m := fun x lo hi => (steps x lo hi).2
    exact .inr ⟨m,jm,mt,fun x lo hi => (steps x lo hi).1,atV,first.join (second.join third)⟩
  rcases moves with cut | ⟨m,le,hi,steps,point,low⟩
  · exact .inl (h.link.stop cut)
  exact .inr ⟨m,v,le,h.keep run le hi steps low (by rw [last.rip]; decide)
    point same (h.link.caller.next p d.cont),last,d,eq⟩

theorem Call.low (c : Call s a u src ret op) : a.RIP.toNat < 0x100004c6e := by
  rw [c.point.rip]
  rcases c.site with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide

theorem Call.protected (c : Call s a u src ret op) : ProtectedTarget u := by
  rcases c.selected with rfl | rfl | rfl | rfl <;> exact protectedAt c.push.rip

private theorem Call.excludesFill (c : Call s a u src ret op) :
    a.RIP ≠ pcAt 0x90 ∧ pcAt ret ≠ pcAt 0x90 := by
  rw [c.point.rip]
  rcases c.site with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide

theorem TraceLive.invoke (h : TraceLive r k i t root n z s) (c : Call s a u src ret op)
    (invoke : TlsTraceOnline) (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) (history : ActiveSetup r k i) :
    RegularCut r k i t ∨ ∃ m y v, n < m ∧ TraceLive r k i t root m y v ∧ LibraryReturn op.fn u v := by
  rcases AppSend.lowPath run h.link.lo h.link.hi h.link.here c.sourceLow
      h.link.notFill c.move.unchanged with cut | ⟨l,nl,lt,first,before,path⟩
  · exact .inl (h.link.stop cut)
  have kl := Nat.le_trans h.link.lo nl

  have arena := history.arena run (Nat.le_trans h.link.first h.link.hi)
  have il := Nat.le_trans h.link.first nl
  have atSource := h.link.history.low nl path
  rcases AppSend.lowStepPrefix run kl lt before c.step c.low c.excludesFill.1
      (pushWrite c.point c.push (c.sp.trans h.link.caller.sp)) c.protected
      (fun lj clean pre post => c.observation h.link.caller pre post run.first
        (arena.mono (Nat.le_trans il lj)) (atSource.low lj clean)) with
    ⟨cut,away⟩ | ⟨m,_,mt,edge,j,lj,eq,pre,post,clean⟩
  · exact .inl (h.link.stop ⟨first.join cut,away⟩)
  subst m
  have kj := Nat.le_trans kl lj
  have nj := Nat.le_trans nl lj
  have ij := Nat.le_trans h.link.first nj
  have delays : CleanLow r l j :=
    fun x lx xj => clean x lx (Nat.lt_trans xj (Nat.lt_succ_self j))
  have atCall := atSource.low lj delays
  have prior : NoReset r k i j :=
    h.link.kept.join h.link.first (NoReset.low (path.join delays))
  have active := history.advance ij prior
  have arrival : serviceArrival r j op.fn.pc = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr pre.user,serviceUser_iff.mpr post.user,
      post.agree.regs.rip.symm.trans c.push.rip⟩
  obtain ⟨inside,outer⟩ := c.enter run.horizon key kj mt post arrival pre.agree.regs.rip.symm
  obtain ⟨peer,net⟩ := h.peer
  have online := net.preserve h.link.reach (c.stable.1.trans c.stable.2)
    (.backed (traceBacked run (Nat.le_succ_of_le kj) mt post))
  have mapped := (c.point.toPoint.push c.push).1.mapped
  rcases invoke run mt post h.link.reach inside outer h.phase online mapped active with
    ⟨cut,away⟩ | ⟨d,_,dt,steps,y,q,v,progress,back,reach,phase,network,_,answer,pending,retired,region⟩
  · exact .inl (h.link.stop ⟨first.join (edge.join cut),away⟩)
  have prefixSteps := h.link.before.join (first.join (edge.join steps))
  have jd := Nat.lt_trans (Nat.lt_succ_self j) progress
  have allowed : SetupSafe op.fn := by
    rcases c.selected with rfl | rfl | rfl | rfl <;> unfold SetupSafe <;> decide
  have permitted : PostAllowed op.fn := by
    rcases c.selected with rfl | rfl | rfl | rfl <;> unfold PostAllowed <;> decide
  have miss : (slotCpu r j).RIP ≠ pcAt 0x90 := by
    rw [pre.projection.rip]
    exact c.excludesFill.1
  have span : NoReset r k j d := NoReset.call inside outer allowed pending region miss
  have completed : PostHistory r k d :=
    atCall.call progress permitted inside outer pending retired
      (serviceUser_iff.mpr back.user) region miss
  have out : v.RIP ≠ pcAt 0x90 := by rw [(c.resume answer).1.rip]; exact c.excludesFill.2
  exact .inr ⟨d,y,v,Nat.lt_of_le_of_lt nj jd,
    ⟨⟨Nat.le_trans kj (Nat.le_of_lt jd),Nat.le_trans ij (Nat.le_of_lt jd),dt,prefixSteps,
      prior.join ij span,completed,out,back,reach,h.link.caller.returned c answer⟩,phase,q,network⟩,answer⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
