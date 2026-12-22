import Kernel.Proofs.RunGuardAdminFeatures

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Registry BootPair RunGuardCold NicAdmin.Submit NicExec.AttrReturn
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u : Nat}

theorem pollRead {Q : Resume.Post}
    (p : Resume.Plan e sig (PC.protect (PollEdge w e sig)) j z Q) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z
      (fun l d => Q l d ∧ Span e sig (PC.protect (PollEdge w e sig)) j z l d) := by
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) j z) p (.zero _ _)
    (fun edge step path => ⟨step.1.pre.read.modelReplay,path.snoc edge step⟩)
  exact logged.map fun _ _ _ _ _ s => ⟨s.1.1.pre.read,s.1.2⟩

theorem hostRead (hb : Booted pin w e b) (armed : HostArmed w e sig b i x j z) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z
      (HostReply w e sig b i x j z) := by
  obtain ⟨_,_,host,_,steps,first⟩ := armed.first
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have p := first.signal.poll hb.2.1 (.inl rfl) entry.rsi (by decide) entry.cx
    armed.toHostPoll.timer.2.2.2 first.armed.polling (by decide)
  exact (pollRead p).weaken fun res => armed.reply hb host steps (armed.cut hb res.2) res.1

theorem attrRead (hb : Booted pin w e b) (h : AttrCaller w e sig b x l d t c) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) t c
      (AttrReply w e sig b x l d) := by
  apply h.launch.history.plan.bind
  rintro k y ⟨steps,_,second,ring,enabled⟩
  have kept := second.signal.saved (.inl rfl) 0x123fe98
  have live := h.caller.read steps kept.ready kept.strings
    (kept.frame.mono fun _ hp => attrKept hb.1 (.inl hp))
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := live.caller
  have p := second.signal.poll hb.2.1 (.inl rfl) h.request.si (by decide) h.request.cx
    pre.session.nonzero second.armed.polling (by decide)
  exact (pollRead p).weaken fun res => h.returned hb steps second ring enabled res.2 res.1

theorem commands (hb : Booted pin w e b) (armed : HostArmed w e sig b i x j z) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z (fun t c =>
      ∃ l d, HostReply w e sig b i x j z l d ∧
        ((d.cpu.GPR[0].setWidth 32 = 0 ∧ HostDown w e sig b x l d t c) ∨
         (d.cpu.GPR[0].setWidth 32 ≠ 0 ∧ AttrReply w e sig b x l d t c))) := by
  apply (hostRead hb armed).bind
  intro l d reply
  by_cases bad : d.cpu.GPR[0].setWidth 32 = 0
  · have p := reply.host.rejected (sig := sig) (i := l) hb.2.1 bad
    apply (p.plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
      (fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)).weaken
    intro t c exit
    obtain ⟨_,_,watch⟩ := reply.cut.watch
    obtain ⟨mac,cur,silent⟩ := exit.silent reply.recovering reply.host.ready.dma watch.cursor
    obtain ⟨prior,fr⟩ := reply.cut.prior.guarded (exit.path.map fun _ _ _ _ _ s => s.1)
    have path := exit.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
      fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
    have fixed : Frame (AdminFixed w) d.cpu.external c.cpu.external :=
      exit.frame.mono fun _ hp => (hp.bounds hb.1).1.1
    exact ⟨l,d,reply,.inl ⟨bad,reply.cut.toAdminPrefix.read hb path,
      reply.caller.read path exit.ready exit.fields fixed,
      exit,exit.bp.trans reply.bp,mac,cur,silent,prior,reply.cut.clear.frame fr⟩⟩
  · have p := reply.host.success (sig := sig) (i := l) hb.2.1 bad reply.tail
    apply (p.plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
      (fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)).bind
    exact fun req => (attrRead hb (reply.next hb bad req)).weaken fun done =>
      ⟨l,d,reply,.inr ⟨bad,done⟩⟩

theorem rejectionPlan (hb : Booted pin w e b) (attrs : AttrReply w e sig b x l d u a)
    (bad : AttrRejected w e sig b x u a k c) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 10 k c (fun t y =>
      AdminCaller w e sig b t y ∧ AdminPrefix w e sig b t y ∧ RunMac.Cursor w e sig b t y ∧
      NicAdmin.Mac.Recovering y ∧ y.cpu.RIP = 0x208ed0 ∧ y.cpu.GPR[4] = 0x123fe90 ∧
      (X86Proofs.memLoad y.cpu.external 0x62a9e0 16).toNat ≤ 11 ∧
      Frame (nicFixed w) c.cpu.external y.cpu.external) := by
  have h := bad.caller
  have pre := attrs.toAdminPrefix.read hb (bad.path.map fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩)
  have exit := epilogue (sig := sig) (i := k) hb.2.1 h.ready bad.pc bad.sp bad.saved
  have result : c.cpu.GPR[14].setWidth 32 = 0 :=
    (congrArg (fun v : BitVec 64 => v.setWidth 32) bad.zero).trans rfl
  rw [result] at exit
  apply (exit.bind (m := 2) fun {_ _} out => out.down hb.2.1).weaken
  intro t y out
  obtain ⟨recov,cursor,_⟩ := out.silent bad.recovering h.ready.dma bad.watch.cursor
  have path := out.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  have fixed : Frame (AdminFixed w) c.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => (hp.bounds hb.1).1.1
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (out.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans bad.tail
  exact ⟨h.read path out.ready out.fields fixed,pre.read hb path,
    cursor,recov,out.pc,out.sp,by rw [now]; decide,fixed.mono fun _ => Or.inl⟩

theorem start (hb : Booted pin w e b) (reply : HostReply w e sig b i x j z l d)
    (attrs : AttrReply w e sig b x l d u a) (good : AttrAdopted w e sig b x u a k c) :
    ∃ p q m t, Ramfs.Returned w e sig b p q m ∧ 62 ≤ t ∧ t+10+Paging.cost ≤ q ∧
      AdminPrefix w e sig b k c ∧ UserRun.TableFrame b c ∧
      NicExec.Admin.Start w e sig b t m.cpu.GPR x.cpu.GPR k c := by
  have pre := attrs.toAdminPrefix.quiet hb good.path
  obtain ⟨tables,p,q,m,t,ret,lo,hi,report,saved⟩ :=
    attrs.caller.afterMac good.path good.ready good.fixed good.stack
  have caller : NicExec.Queue.AtCaller w e sig b t m.cpu.GPR 2 k c :=
    ⟨good.ready,report,attrs.caller.files.nic hb.1 good.fixed,attrs.caller.ramfs.nic hb.1 good.fixed,
      pre.before,good.strings.ready attrs.caller.strings,good.tx,good.mac,good.prior,good.clear,
      good.events attrs.ring,good.admin,good.aenq,good.tail,good.off,saved,good.counters⟩
  exact ⟨p,q,m,t,ret,lo,hi,pre,tables,caller,good.flag,good.marks,good.pc,good.sp,good.bp,
    good.saved,reply.bp,good.r12,reply.base,good.equal,report.session.nonzero,good.idle.early,
    by rw [good.dev]; exact attrs.produced,
    by rw [good.dev]; exact attrs.watch.active,
    by rw [good.dev]; exact attrs.watch.ready,
    by rw [good.dev]; exact attrs.enabled,
    good.head,good.clean⟩

end Kernel.Proofs.Direct.RoleLoader.Budget
