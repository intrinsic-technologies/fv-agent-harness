import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.HighCopySilentAdminPath
import Kernel.Proofs.NicExecIngressReported
import Kernel.Proofs.RunGuardOffline
import Kernel.Proofs.KeyWipeBridgeReset
import Kernel.Proofs.AssemblySliceOffline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open EntryRestore.Handoff BootPair RunGuardCold
open KeyHandoff (WipeCpu StagePrefix stageFrame)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a : PlatformState} {k i : Nat}

theorem Silent.offlineReport (h : ResetAt w e sig b i x) (hb : Booted pin w e b)
    (pc : x.cpu.RIP = 0x20a130) :
    Resume.Plan e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x
      (OfflineReturn w e sig b i x) := by
  obtain ⟨⟨p,l,a,n,c,ret,_,post,_⟩,_,files,back,cur,prior,_,dev⟩ := h.post
  obtain ⟨k,lo,hi,pre⟩ := post.report
  rcases post.exit with ⟨_,admin⟩ | ⟨_,d,_,_,_,out⟩
  · rw [admin] at pc
    contradiction
  have mem : LaunchMemory w x := ⟨pre.roles.domain,out.live.dma,back⟩
  have load := pre.loaderMemory files.fs files.dir files.back
  have report := Console.Report.runFramed hb.2.1 pre.serial.pos out.pc out.sp out.ret
    out.status out.count cur.fresh.hist pre.serial.empty
  have logged := planPairedWith (w := w)
    (H := Span e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x)
    report (.zero _ _) (fun edge step path => ⟨step.1.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b))
    (fun _ _ _ _ _ step => step.1)).weaken
  rintro j y ⟨⟨done,str⟩,path⟩
  have after := reportThrough mem done.path
  exact ⟨h,dev pc,path,str,prior.through h.state h.covered path,
    h.tables.trans (Registry.Gdt.reportSpan done.path),p,l,a,k,ret,lo,hi,done,
    ⟨done.pos.ready,done.pos.map.root,done.pos.map.boot,after.backed⟩,
    LoaderMemory.caller hb.1 out.saved done.frame,
    load.afterReport hb.1 done.pos.ready.cpu.present done.frame after.domain⟩

theorem Context.adminReportHistory (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (history : ∀ t, t ≤ k → MacLog.At w e sig b t)
    (out : Assembly.Slice.AtAdminReport w e sig b i a)
    (lo : i ≤ k) (past : MacLog.PreUser (traceWith e sig b) k) :
    AtTick w e rx sig b k x y := by
  have hb := ctx.left.initial
  obtain ⟨up,h,cpu,stage⟩ := out
  obtain ⟨_,_,d,t,ret,_,_,pre',_,_,entry⟩ := h.caller
  have pos := pre'.serial.pos
  have report := Console.Report.runFramed hb.2.1 pos entry.pc entry.sp entry.ret
    entry.status entry.count h.hist pre'.serial.empty
  obtain ⟨j,_,hi,last,_,path,ticks⟩ := report.toPrefix.traceBound pos.atIndex pos.covered
    (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst j
    have hit := (ticks k lo (Nat.lt_succ_self _)).2.1
    rw [ctx.left.actual] at hit
    exact ctx.reportTick pre hit
  obtain ⟨done,str⟩ := last.resolve_left (Nat.ne_of_lt lt)
  have mem : LaunchMemory w a := ⟨pre'.roles.domain,entry.live.dma,h.back⟩
  have load := pre'.loaderMemory h.files.fs h.files.dir h.files.back
  have after := reportThrough mem done.path
  have exit : Reported w e sig b d.cpu.GPR up t i a j (traceWith e sig b j) :=
    ⟨done,⟨done.pos.ready,done.pos.map.root,done.pos.map.boot,after.backed⟩,
      LoaderMemory.caller hb.1 entry.saved done.frame,
      load.afterReport hb.1 done.pos.ready.cpu.present done.frame after.domain⟩
  have prior := h.before.through pos.atIndex pos.covered path
  have full := KeyHandoff.extendStage hb stage path prior
    (fun t low high => (ticks t low high).2.1.ring)
    (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,KeyHandoff.Clean.report step.1⟩)
  have log := (full.traced (b₀ := b) rfl covered_zero).2.2
  have cur := done.path.fold (fun _ z => WipeCpu b.cpu z.cpu) cpu
    (fun _ _ _ _ old _ step => old.trans (LoaderBoundary.reportCpu step))
  obtain ⟨seg,sys,dbg⟩ := cur.boot hb
  exact ctx.reportedHistory pre history exit (ret.start hb).bp (str.ready h.strings) prior
    (h.tables.trans (Registry.Gdt.reportSpan done.path)) (stageFrame hb full) seg
    (fun t lt => (log t (Nat.zero_le _) lt).1.2.1) sys dbg (h.device.report hb done)
    (Nat.le_of_lt_succ lt) past

theorem Context.planTick {P : Check} {R : Resume.Post} {j : Nat} {c : PlatformState}
    (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y) (pre : PrivateBacked x.cpu.external)
    (plan : Silent.Plan w e sig P j c R) (atJ : traceWith e sig b j = c)
    (cov : CoveredPrefix e sig b j) (lo : j ≤ k) :
    AtTick w e rx sig b k x y ∨
      ∃ l, j ≤ l ∧ l ≤ k ∧ R l (traceWith e sig b l) ∧ CoveredPrefix e sig b l := by
  obtain ⟨l,low,_,last,cov',_,ticks⟩ := plan.toPrefix.traceBound atJ cov (Nat.le_succ_of_le lo)
  by_cases lt : k < l
  · obtain ⟨_,good⟩ := (ticks k lo lt).2
    rw [ctx.left.actual] at good
    exact .inl (good ctx pre)
  rcases last with eq | post
  · omega
  exact .inr ⟨l,low,Nat.le_of_not_lt lt,post,cov'⟩

theorem Context.afterReset (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (history : ∀ t, t ≤ k → MacLog.At w e sig b t)
    (past : MacLog.PreUser (traceWith e sig b) k)
    (reset : ResetAt w e sig b i a) (lo : i ≤ k) : AtTick w e rx sig b k x y := by
  have hb := ctx.left.initial
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · have armed := Silent.Checked.RunGuardCold.ResetAt.armedTick reset hb start
    rcases ctx.planTick pre armed.plan reset.state reset.covered lo with tick | ⟨j,_,hj,host,covJ⟩
    · exact tick
    have path := Silent.Checked.RunGuardCold.adminPath hb sig host
    rcases ctx.planTick pre path rfl covJ hj with tick | ⟨m,_,hm,rep,_⟩
    · exact tick
    exact ctx.adminReportHistory pre history rep hm past
  have plan := Silent.offlineReport reset hb report.pc
  obtain ⟨l,_,_,last,_,_,ticks⟩ :=
    plan.toPrefix.traceBound reset.state reset.covered (Nat.le_succ_of_le lo)
  by_cases lt : k < l
  · have chk := (ticks k lo lt).2
    rw [ctx.left.actual] at chk
    exact ctx.reportTick pre chk.1
  rcases last with eq | out
  · omega
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  have stagePath := KeyHandoff.offlineStage hb out
  have steps := (stagePath.traced (b₀ := b) rfl covered_zero).2.2
  have logs : KeyHandoff.Journals e sig b l := fun t lt => (steps t (Nat.zero_le _) lt).1.2.1
  obtain ⟨seg,sys,dbg⟩ := Assembly.Slice.offlineCpu hb out
  exact ctx.reportedHistory pre history exit (ret.start hb).bp
    (out.strings.ready out.reset.post.strings) out.before out.tables (stageFrame hb stagePath)
    seg logs sys dbg dev (Nat.le_of_not_lt lt) past

end Kernel.Proofs.Direct.RunIngress
