import Kernel.Proofs.NicAdminAttrFields
import Kernel.Proofs.NicAdminAttrHistory
import Kernel.Proofs.RunGuardAdminAdoption

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin NicAdmin.Submit
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d a c y z f g : PlatformState} {i j k l u t v : Nat}

structure AttrAdopted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (u : Nat) (a : PlatformState) (j : Nat) (c : PlatformState) : Prop
    extends AttrFields w e x a c where
  path : Span e sig (PC.protect (NicExec.Quiet w e sig)) u a j c
  logged : Span e sig (Mac.Copy.Logged w e sig b) u a j c
  tx : EgressRun.BeforeTx e sig b j c
  mac : EgressRun.Adopted w e sig b j
  checks : ∀ k < j, MacLog.Checks w e sig b k
  flag : NicBar.FlagZero (traceWith e sig b) j
  prior : NicExec.BeforePost e sig b j c
  clear : RunService.ClearCq c.cpu.external
  marks : ClearFrom 2 c.cpu.external
  dev : c.nic.dev = a.nic.dev
  idle : FlowCert.AdminIdle c.nic.dev
  head : c.nic.dev.adminHead = 2
  clean : c.nic.dev.ctrl.failed = false
  admin : NicBar.AdminRegs c.nic.cfg c.cpu.external
  aenq : NicBar.AenqRegs c.nic.cfg c.cpu.external
  events : InitialRing a → NicBar.EventState 0 false c

theorem AttrReply.adopted (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b)
    (success : a.cpu.GPR[0].setWidth 32 ≠ 0) (validMac : w.deviceMac.isValidUnicast = true)
    (fields : AttrFields w e x a c) (mac : EgressRun.Adopted w e sig b j)
    (logged : Span e sig (Mac.Copy.Logged w e sig b) u a j c) :
    AttrAdopted w e sig b x u a j c := by
  obtain ⟨idle,head,clean,_⟩ := h.accepted success
  have path := logged.map (Q := PC.protect (NicExec.Quiet w e sig)) fun _ _ _ _ _ s => s.1
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ s => s.1
  have dev : c.nic.dev = a.nic.dev := by
    refine quiet.fold (fun _ y => y.nic.dev = a.nic.dev) rfl ?_
    intro _ y z _ eq edge step
    have atY : FlowCert.AdminIdle y.nic.dev := eq.symm ▸ idle
    exact (atY.step edge step.tracked.quiet.2.2).trans eq
  obtain ⟨flag,checks⟩ := attrHistory hb h.watch.cursor h.watch.hist idle head clean validMac logged
  obtain ⟨prior,cq⟩ := h.prior.preserved quiet fun dma step => .quiet step dma
  have control := ((idleEvents idle h.caller.ready.dma h.ring h.watch.events).throughQuiet quiet).1
  have acq : Frame DmaRun.AcqArea a.cpu.external c.cpu.external := by
    apply control.mem.mono
    intro p hp
    right
    change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
    unfold Window
    omega
  exact ⟨fields,path,logged,(h.watch.cursor.beforeTx hb).quiet hb quiet,mac,checks,flag,prior,
    h.clear.frame cq,h.armed.later.frame acq,dev,dev.symm ▸ idle,by rw [dev,head],
    by rw [dev,clean],control.admin h.watch.regs,control.aenq h.watch.events,fun _ => control.state⟩

theorem AttrReply.copyPlan (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b)
    (verdict : Attr.Validate.Verdict w e a y)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) u a i z)
    (prep : Attr.Config.Prepared w e y z)
    (success : a.cpu.GPR[0].setWidth 32 ≠ 0) (validMac : w.deviceMac.isValidUnicast = true) :
    Resume.Plan e sig (PC.protect (NicExec.Quiet w e sig)) i z
      (AttrAdopted w e sig b x u a) := by
  obtain ⟨idle,head,clean,_,src⟩ := h.accepted success
  have before := path.map (Q := PC.protect (FlowCert.PreAq w e sig))
    fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩
  obtain ⟨cur,hist,_,dev,_⟩ := beforeDoorbell before h.caller.ready idle h.watch.cursor
    h.watch.hist h.watch.before h.watch.regs h.watch.events
  have bx := (prep.keep 3 (by decide) (by decide)).trans
    ((verdict.keep 3 (by decide) (by decide)).trans h.fields.2.2.1)
  have loop := Mac.Copy.adoptLogged hb.2.1 prep.ready cur.fresh hist (dev.symm ▸ idle)
    (by rw [dev,head]) (by rw [dev,clean]) validMac (prep.source (verdict.source src))
    prep.pc bx prep.ax
  apply (loop.history.plan.map (Q := PC.protect (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => s.1)).bind
  rintro k f ⟨stores,_,copied⟩
  have last := Attr.Config.published (sig := sig) (i := k) hb.2.1 copied.ready copied.pc
  apply (last.history.plan.map (Q := PC.protect (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)).weaken
  rintro j c ⟨tail,_,pub⟩
  have mac := (copied.mac.through hb.1 copied.cov copied.state tail (fun s => .guarded s.1)).1
  have all := ((path.map (Q := Mac.Copy.Logged w e sig b)
    fun _ _ _ _ _ s => .guarded s).trans stores).trans (tail.map fun _ _ _ _ _ s => .guarded s)
  exact h.adopted hb success validMac (h.adoptedFields verdict prep copied pub) mac all

theorem AttrReply.adoption (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b) :
    Resume.Plan e sig (PC.protect (NicExec.Quiet w e sig)) u a (fun j c =>
      AttrRejected w e sig b x u a j c ∨ AttrAdopted w e sig b x u a j c) := by
  apply (h.validate hb).bind
  rintro k y ⟨verdict,path⟩
  rcases verdict.route with failed | ⟨ip,success,validMac⟩
  · exact .here (.inl (h.rejected hb path verdict failed))
  have sp := (verdict.keep 4 (by decide) (by decide)).trans h.fields.2.1
  have copy := Attr.Config.prepare (sig := sig) (i := k) hb.2.1 verdict.ready ip sp
  apply (copy.history.plan.map (Q := PC.protect (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩)).bind
  rintro i z ⟨first,_,prep⟩
  exact (h.copyPlan hb verdict (path.trans first) prep success validMac).weaken fun accepted => .inr accepted

end Kernel.Proofs.Direct.RunGuardCold
