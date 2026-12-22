import Kernel.Proofs.NicAdminMacCommandDef

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {i j k l n : Nat}

open RunGuardCold BootPair Registry
open scoped X86.Machine.Hardware
variable {t p u : Nat} {r : Regs}

def LoggedReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∃ j y, Assembly.Slice.AtAdminReport w e sig b j y ∧ Before w e sig b j

omit [Kernel.Proofs.NetworkConfig] in
theorem Before.append (past : Before w e sig b i)
    (next : ∀ k, i ≤ k → k < j → MacLog.Checks w e sig b k) : Before w e sig b j :=
  fun k hi => (Nat.lt_or_ge k i).elim (past k) (fun lo => next k lo hi)

theorem Before.link (past : Before w e sig b i) (hb : Booted pin w e b)
    (ret : Ramfs.Returned w e sig b p l a) (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (q : NicExec.Admin.Cursor w e sig b t a.cpu.GPR u 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (stop : Resume.Ceases sig n) : LoggedReport w e sig b := by
  have pre := q.caller
  have idle := pre.events.idle
  have req : NicBar.LinkDisable.Request x.nic.dev :=
    ⟨idle.read,idle.tail,idle.pending,⟨FlowCert.txSq,q.pre.layout.tx,rfl⟩,q.pre.head,
      q.pre.layout.ready,q.pre.clean,q.pre.layout.enabled,
      q.pre.layout.openAQ⟩
  have route := NicBar.LinkRoute.afterRss hb pre post path bp pre.report.session.nonzero
    q.trail.flag q.trail.events q.marks (q.credit (by decide))
    (by rw [q.pre.layout.groups (by decide)]; decide) req
  obtain ⟨j,y,_,_,out⟩ := route.run stop
  have next := pre.mac.through hb.1 pre.tx.cover pre.tx.state out.path (fun s => s.1.mac)
  exact ⟨j,y,out.assembly hb ret lo hi pre q.trail.tables q.trail.pre.cpu q.trail.pre.stage,
    past.append next.2⟩

theorem Before.failed (past : Before w e sig b i) (hb : Booted pin w e b)
    (ret : Ramfs.Returned w e sig b p l a) (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (f : NicExec.Admin.Failed w e sig b t a.cpu.GPR i x)
    (stop : Resume.Ceases sig n) : LoggedReport w e sig b := by
  have plan := NicExec.reportOfflineTrace hb.2.1 hb f.tx f.ready f.pc f.sp f.off
    f.report.session.nonzero f.saved f.bound
  obtain ⟨j,y,path,_,str,out,dev,_⟩ := plan.run stop
  have final := f.pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ step => step.1
  obtain ⟨adopted,checks⟩ := f.mac.through hb.1 f.tx.cover f.tx.state raw
    (fun s => NicBar.LinkRoute.Step.mac (w := w) (sig := sig) (.inl s))
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) f.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := f.report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨j,y,⟨false,⟨⟨p,l,a,t,ret,lo,hi,after,x,_,out⟩,f.files.nic hb.1 out.frame,back,
    str.ready f.strings,final.before,f.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    .adopted adopted,adopted.history,DmaRun.BootDevice.reset hb final.ticks out dev⟩,
    final.cpu,final.stage⟩,past.append checks⟩

theorem CommandJournal.report (journals : CommandJournal) (hb : Booted pin w e b)
    (ret : Ramfs.Returned w e sig b p l a) (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (s : NicExec.Admin.Start w e sig b t a.cpu.GPR r i x)
    (pre : AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x)
    (past : Before w e sig b i) (stop : Resume.Ceases sig n) : LoggedReport w e sig b := by
  obtain ⟨j,y,path,endAt⟩ := journals hb stop s pre tables past
  have next := past.append (s.caller.mac.through hb.1 s.caller.tx.cover s.caller.tx.state
    path (fun h => h)).2
  rcases endAt with failure | ⟨_,_,_,cursor,post,tail,bp⟩
  · exact next.failed hb ret lo hi failure stop
  · exact next.link hb ret lo hi cursor post tail bp stop

end Kernel.Proofs.Direct.NicAdmin.Mac
