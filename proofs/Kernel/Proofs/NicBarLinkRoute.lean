import Kernel.Proofs.NicBarLinkCommand
import Kernel.Proofs.NicBarLinkAssembly
import Kernel.Proofs.RunGuardHostWatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open NicExec.Queue (AtCaller PostedRss)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z : PlatformState} {start i k t p l : Nat} {r regs : Regs}

theorem posted (hb : Booted pin w e b) (pre : AtCaller w e sig b t regs 10 i x)
    (post : PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (zero : FlagZero (traceWith e sig b) i) :
    Segment w e sig i x k z ∧ FlagZero (traceWith e sig b) k ∧
    NicExec.Saved regs z.cpu.external ∧ memLoad z.cpu.external 0x62a9e0 16 = 10 := by
  obtain ⟨_,_,returning,done,link⟩ := post.cut
  obtain ⟨_,_,prep,bell⟩ := link.posted
  have quiet : Span e sig EgressRun.QuietTx i x k z :=
    (returning.map (fun _ _ _ _ _ q => q.1.1.noTx)).trans
      ((prep.branch.map (fun _ _ _ _ _ q => q.1.1.noTx)).trans
        (bell.quietTx.map fun _ _ _ _ _ q => q.2))
  have checks : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x k z := by
    apply path.map
    rintro _ _ _ _ _ ⟨hit,skip⟩
    exact ⟨hit.elim (fun dma => .inr (.inl dma))
      (fun rest => rest.elim (fun bar => .inr (.inr (.inr bar))) Or.inl),skip⟩
  have off := (LinkPoll.checkedHistory hb pre.tx pre.mac zero checks quiet).2
  have fr : Frame (Rx.Outside w) x.cpu.external z.cpu.external :=
    (done.frame.mono fun _ hp => hp.1).trans link.frame
  have words : Frame (fun p => Window 0x123ffa8 56 p ∨ Window 0x62a9e0 2 p)
      x.cpu.external z.cpu.external := by
    apply fr.mono
    intro p hp
    have mem := NicExec.protectedOfWorkspace (p := p) (w := w) hb.1 (by
      unfold Window at hp
      unfold Workspace
      omega)
    refine ⟨mem.1,mem.2,?_⟩
    unfold Window at hp ⊢
    omega
  refine ⟨⟨path.map (fun _ _ _ _ _ q => ⟨.admin q.1,q.2⟩),post.fields,fr.mono ?_⟩,off,
    pre.saved.frame (words.mono fun _ => Or.inl),?_⟩
  · intro p hp
    refine ⟨hp.1,hp.2.1,?_⟩
    have outside := hp.2.2.2
    unfold Window at outside ⊢
    omega
  · have eq : memLoad z.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 :=
      words.load ⟨by decide,by decide,fun _ lo hi => .inr ⟨lo,hi⟩⟩
    exact eq.trans pre.tail

theorem afterRss (hb : Booted pin w e b) (pre : AtCaller w e sig b t regs 10 i x)
    (post : PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (zero : FlagZero (traceWith e sig b) i)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i)
    (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (credits : x.nic.dev.ctrl.credits = 16) (groups : x.nic.dev.ctrl.groups ≠ 0)
    (req : LinkDisable.Request x.nic.dev) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k z (End w e sig b regs i x) := by
  obtain ⟨first,off,saved,tail⟩ := posted hb pre post path zero
  have poll := LinkPoll.afterRss hb.2.1 hb post bp nz groups credits pre.tx history
  apply (LinkPoll.ticks b poll).bind
  rintro j y ⟨out,scan⟩
  have seg := first.trans (Segment.pass out.toExit.toPass scan)
  obtain ⟨hist,flag⟩ := out.history hb post.history.tx post.history.mac off scan
  have count : memLoad y.cpu.external 0x62a9e0 16 = 10 := out.tail.trans tail
  have freq : NanoTime.mhz y.cpu.external ≠ 0 := by rw [out.frequency,post.frequency]; exact nz
  rcases out.result with failed | ⟨ip,q,level,bound,bx,paid⟩
  · apply (offline hb out.ready out.posted hist.tx flag failed out.sp freq
      (out.caller saved) (by rw [count]; decide)).weaken
    exact fun done => End.prepend seg done
  have entry : LinkDisable.Start w e sig b start q level j y :=
    ⟨out.ready,ip,out.sp,out.bp,out.bar,out.base,bx,bound,count,freq,out.posted,
      hist.tx,hist.mac,flag,paid⟩
  have mem := post.control.mem.trans out.mem
  apply (command hb entry (req.keep (out.same.trans post.control.same))
    (out.admin (post.control.admin pre.admin)) (out.aenq (post.control.aenq pre.aenq))
    (clear.frame (LinkDisable.acq mem)) (out.caller saved)).weaken
  exact fun done => End.prepend seg done

theorem plan (hb : Booted pin w e b) (ret : Ramfs.Returned w e sig b p l a)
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
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (Assembly.Slice.AtAdminReport w e sig b) := by
  have idle := pre.events.idle
  have req : LinkDisable.Request x.nic.dev :=
    ⟨idle.read,idle.tail,idle.pending,tx,head,reset,clean,enabled,openAQ⟩
  have route := afterRss hb pre post path bp nz zero history clear credits groups req
  exact (route.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ q => q.1)).weaken
    fun out => out.assembly hb ret lo hi pre tables prior.cpu prior.stage

end Kernel.Proofs.Direct.NicBar.LinkRoute
