import Kernel.Proofs.RoleLoaderBudgetStart
import Kernel.Proofs.AssemblyQueueBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget.HostCq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open Registry BootPair RunGuardCold NicAdmin.Submit NicExec.AttrReturn
open EgressRun (BootCq)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {i j : Nat}

theorem commandsCq (hb : Booted pin w e b) (armed : HostArmed w e sig b i x j z)
    (carry : ∀ {s a ret : Addr} {h : Nat} {cmd : ByteArray} {i j : Nat} {x y : PlatformState},
      NicAdmin.Submit.Call w e s a ret h cmd x → NicAdmin.Submit.ReadyToSubmit h x →
      NicAdmin.Submit.Signalled w e sig s a ret h cmd i x j y →
      EgressRun.BootCq e sig b i x → EgressRun.BootCq e sig b j y) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z (fun t c =>
      ∃ l d, HostReply w e sig b i x j z l d ∧
        ((d.cpu.GPR[0].setWidth 32 = 0 ∧ HostDown w e sig b x l d t c) ∨
         (d.cpu.GPR[0].setWidth 32 ≠ 0 ∧ AttrReply w e sig b x l d t c ∧
          BootCq e sig b t c))) := by
  have pollCq : ∀ {k₁ l₁ : Nat} {x₁ y₁ : PlatformState}, BootCq e sig b k₁ x₁ →
      Span e sig (PC.protect (PollEdge w e sig)) k₁ x₁ l₁ y₁ → BootCq e sig b l₁ y₁ := by
    intro k₁ l₁ x₁ y₁ src path
    apply src.through hb path
    intro _ _ _ _ dma step
    refine ⟨?_,?_⟩
    · unfold EgressRun.QuietTx Tx.txDoorbellWrites
      rw [step.1.pre.live.quiet.2.2]
      rfl
    obtain ⟨m,ret,fr⟩ := step.1.cpu
    refine ⟨m,ret,fr.mono ?_⟩
    intro p hp
    left
    rw [dma]
    exact EgressRun.cq_dma hp
  obtain ⟨_,y₀,host,_,steps,first⟩ := armed.first
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have idle₀ : FlowCert.AdminIdle y₀.nic.dev := entry.ready.dev.symm ▸ FlowCert.AdminIdle.reset
  have cqZ : BootCq e sig b j z := carry (hostCall entry host.call.ready host.count)
    (.early host.call.ready.dma idle₀ host.call.admin host.call.events)
    first.signal (Assembly.Slice.hostBootCq hb host)
  have p := first.signal.poll hb.2.1 (.inl rfl) entry.rsi (by decide) entry.cx
    armed.toHostPoll.timer.2.2.2 first.armed.polling (by decide)
  have hostPlan : Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z
      (fun l d => HostReply w e sig b i x j z l d ∧ BootCq e sig b l d) :=
    (pollRead p).weaken fun res =>
      ⟨armed.reply hb host steps (armed.cut hb res.2) res.1,pollCq cqZ res.2⟩
  apply hostPlan.bind
  rintro l d ⟨reply,cqD⟩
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
    intro t c req
    have h := reply.next hb bad req
    obtain ⟨idle,_,_⟩ := reply.cut.accepted (reply.accepted bad)
    have ready₁ : ReadyToSubmit 1 c :=
      (ReadyToSubmit.through
        (.early reply.host.ready.dma idle reply.cut.prior.admin reply.cut.prior.aenq) req.path).1
    have cqC : BootCq e sig b t c := cqD.quiet hb (req.path.map fun _ _ _ _ _ s => s.1.1)
    apply h.launch.history.plan.bind
    rintro k y ⟨steps₂,_,second,ring,enabled⟩
    have cqY : BootCq e sig b k y := carry req.call ready₁ second.signal cqC
    have kept := second.signal.saved (.inl rfl) 0x123fe98
    have live := h.caller.read steps₂ kept.ready kept.strings
      (kept.frame.mono fun _ hp => attrKept hb.1 (.inl hp))
    obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := live.caller
    have p₂ := second.signal.poll hb.2.1 (.inl rfl) h.request.si (by decide) h.request.cx
      pre.session.nonzero second.armed.polling (by decide)
    exact (pollRead p₂).weaken fun res =>
      ⟨l,d,reply,.inr ⟨bad,h.returned hb steps₂ second ring enabled res.2 res.1,pollCq cqY res.2⟩⟩

end Kernel.Proofs.Direct.RoleLoader.Budget.HostCq
