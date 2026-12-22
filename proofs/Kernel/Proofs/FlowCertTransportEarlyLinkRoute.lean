import Kernel.Proofs.FlowCertTransportEarlyLinkCommand
import Kernel.Proofs.NicBarLinkRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkRoute
open NicExec.Queue (AtCaller PostedRss)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {start p : Nat}

theorem linkRouteKept (hb : Booted pin w e b) (pre : AtCaller w e sig b t regs 10 i x)
    (post : PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (zero : FlagZero (traceWith e sig b) i)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i)
    (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (credits : x.nic.dev.ctrl.credits = 16) (groups : x.nic.dev.ctrl.groups ≠ 0)
    (req : LinkDisable.Request x.nic.dev) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) k z (LinkRoute.End w e sig b regs i x) := by
  obtain ⟨first,off,saved,tail⟩ := LinkRoute.posted hb pre post path zero
  have poll := linkAfterRssKept hb.2.1 hb post bp nz groups credits pre.tx history
  apply (linkTicksKept b poll).bind
  rintro j y ⟨out,scan⟩
  have seg := first.trans (Segment.pass out.toExit.toPass scan)
  obtain ⟨hist,flag⟩ := out.history hb post.history.tx post.history.mac off scan
  have count : memLoad y.cpu.external 0x62a9e0 16 = 10 := out.tail.trans tail
  have freq : NanoTime.mhz y.cpu.external ≠ 0 := by rw [out.frequency,post.frequency]; exact nz
  rcases out.result with failed | ⟨ip,q,level,bound,bx,paid⟩
  · apply (linkOfflineKept hb out.ready out.posted hist.tx flag failed out.sp freq
      (out.caller saved) (by rw [count]; decide)).weaken
    exact fun done => LinkRoute.End.prepend seg done
  have entry : LinkDisable.Start w e sig b start q level j y :=
    ⟨out.ready,ip,out.sp,out.bp,out.bar,out.base,bx,bound,count,freq,out.posted,
      hist.tx,hist.mac,flag,paid⟩
  have mem := post.control.mem.trans out.mem
  apply (linkCommandKept hb entry (req.keep (out.same.trans post.control.same))
    (out.admin (post.control.admin pre.admin)) (out.aenq (post.control.aenq pre.aenq))
    (clear.frame (LinkDisable.acq mem)) (out.caller saved)).weaken
  exact fun done => LinkRoute.End.prepend seg done

theorem linkToReportKept (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
    (lo : 62 ≤ t) (hi : t+10+Paging.cost ≤ l)
    (pre : AtCaller w e sig b t a.cpu.GPR 10 i x)
    (prior : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x)
    (post : PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (zero : FlagZero (traceWith e sig b) i)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i)
    (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (credits : x.nic.dev.ctrl.credits = 16) (groups : x.nic.dev.ctrl.groups ≠ 0)
    (head : x.nic.dev.adminHead = 10) (clean : x.nic.dev.ctrl.failed = false)
    (reset : x.nic.dev.resetFinished = true) (enabled : x.nic.dev.ctrl.disabled = false)
    (tx : ∃ q, x.nic.dev.tx = some q ∧ q.sqBase.isSome)
    (openAQ : x.nic.dev.ctrl.wedged = false) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) k z (Assembly.Slice.AtAdminReport w e sig b) := by
  have idle := pre.events.idle
  have req : LinkDisable.Request x.nic.dev :=
    ⟨idle.read,idle.tail,idle.pending,tx,head,reset,clean,enabled,openAQ⟩
  have route := linkRouteKept hb pre post path bp nz zero history clear credits groups req
  exact route.weaken
    fun out => out.assembly hb ret lo hi pre tables prior.cpu prior.stage

end Kernel.Proofs.Direct.NetRun.Early
