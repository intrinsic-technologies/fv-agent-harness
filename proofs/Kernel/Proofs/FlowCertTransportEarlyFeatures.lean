import Kernel.Proofs.FlowCertTransportEarlyConfig
import Kernel.Proofs.FlowCertTransportEarlyValidate
import Kernel.Proofs.FlowCertTransportEarlyMacLoop
import Kernel.Proofs.RunGuardAdminFeatures

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open RunGuardCold BootPair NicAdmin NicAdmin.Submit
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem macCopyKept (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b)
    (verdict : Attr.Validate.Verdict w e a y)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) u a i z)
    (prep : Attr.Config.Prepared w e y z)
    (success : a.cpu.GPR[0].setWidth 32 ≠ 0) (validMac : w.deviceMac.isValidUnicast = true) :
    Resume.Plan e sig (Kept (NicExec.Quiet w e sig)) i z
      (AttrAdopted w e sig b x u a) := by
  obtain ⟨idle,head,clean,_,src⟩ := h.accepted success
  have before := path.map (Q := PC.protect (FlowCert.PreAq w e sig))
    fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩
  obtain ⟨cur,hist,_,dev,_⟩ := beforeDoorbell before h.caller.ready idle h.watch.cursor
    h.watch.hist h.watch.before h.watch.regs h.watch.events
  have bx := (prep.keep 3 (by decide) (by decide)).trans
    ((verdict.keep 3 (by decide) (by decide)).trans h.fields.2.2.1)
  have loop := macAdoptKept hb.2.1 prep.ready cur.fresh hist (dev.symm ▸ idle)
    (by rw [dev,head]) (by rw [dev,clean]) validMac (prep.source (verdict.source src))
    prep.pc bx prep.ax
  apply ((rawHistoryKept loop).plan.map (Q := Kept (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => s.relabel s.logged.1.1.1)).bind
  rintro k f ⟨stores,_,copied⟩
  have last := configPublishedKept (sig := sig) (i := k) hb.2.1 copied.ready copied.pc
  apply ((pcHistory last).plan.map (Q := Kept (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => s.relabel s.logged.1.1)).weaken
  rintro j c ⟨tail,_,pub⟩
  have mac := (copied.mac.through hb.1 copied.cov copied.state tail (fun s => .guarded s.1)).1
  have all := ((path.map (Q := Mac.Copy.Logged w e sig b)
    fun _ _ _ _ _ s => .guarded s).trans stores).trans (tail.map fun _ _ _ _ _ s => .guarded s)
  exact h.adopted hb success validMac (h.adoptedFields verdict prep copied pub) mac all

theorem adoptionKept (h : AttrReply w e sig b x l d u a) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (NicExec.Quiet w e sig)) u a (fun j c =>
      AttrRejected w e sig b x u a j c ∨ AttrAdopted w e sig b x u a j c) := by
  apply (validateKept h hb).bind
  rintro k y ⟨verdict,path⟩
  rcases verdict.route with failed | ⟨ip,success,validMac⟩
  · exact .here (.inl (h.rejected hb path verdict failed))
  have sp := (verdict.keep 4 (by decide) (by decide)).trans h.fields.2.1
  have copy := configPrepareKept (sig := sig) (i := k) hb.2.1 verdict.ready ip sp
  apply ((pcHistory copy).plan.map (Q := Kept (NicExec.Quiet w e sig))
    (fun _ _ _ _ _ s => s.relabel s.logged.1.1)).bind
  rintro i z ⟨first,_,prep⟩
  exact (macCopyKept h hb verdict (path.trans first) prep success validMac).weaken fun accepted => .inr accepted

theorem adminFromFeaturesKept (hb : Booted pin w e b)
    (next : ∀ {p l a t i x r}, Ramfs.Returned w e sig b p l a → 62 ≤ t →
      t+10+Paging.cost ≤ l → AdminPrefix w e sig b i x → UserRun.TableFrame b x →
      NicExec.Admin.Start w e sig b t a.cpu.GPR r i x →
      Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (Assembly.Slice.AtAdminReport w e sig b)) :
    ∀ {i x j z}, HostArmed w e sig b i x j z →
      Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j z (Assembly.Slice.AtAdminReport w e sig b) := by
  intro i x j z armed
  apply fromAttributesKept armed hb
  intro l d u a reply _ok attrs
  apply ((adoptionKept attrs hb).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicQuiet s.logged.1))).bind
  intro k c out
  rcases out with bad | good
  · have path := bad.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
      fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
    have pre := attrs.toAdminPrefix.read hb path
    exact rejectAttributesKept bad.caller hb pre bad.watch.cursor bad.recovering bad.pc bad.sp
      bad.zero bad.saved bad.tail
  have pre := attrs.toAdminPrefix.quiet hb good.path
  obtain ⟨tables,p,q,m,t,ret,lo,hi,report,saved⟩ :=
    attrs.caller.afterMac good.path good.ready good.fixed good.stack
  have caller : NicExec.Queue.AtCaller w e sig b t m.cpu.GPR 2 k c :=
    ⟨good.ready,report,attrs.caller.files.nic hb.1 good.fixed,attrs.caller.ramfs.nic hb.1 good.fixed,
      pre.before,good.strings.ready attrs.caller.strings,good.tx,good.mac,good.prior,good.clear,
      good.events attrs.ring,good.admin,good.aenq,good.tail,good.off,saved,good.counters⟩
  have start : NicExec.Admin.Start w e sig b t m.cpu.GPR x.cpu.GPR k c :=
    ⟨caller,good.flag,good.marks,good.pc,good.sp,good.bp,good.saved,reply.bp,good.r12,reply.base,
      good.equal,report.session.nonzero,good.idle.early,
      by rw [good.dev]; exact attrs.produced,
      by rw [good.dev]; exact attrs.watch.active,
      by rw [good.dev]; exact attrs.watch.ready,
      by rw [good.dev]; exact attrs.enabled,
      good.head,good.clean⟩
  exact next ret lo hi pre tables start

end Kernel.Proofs.Direct.NetRun.Early
