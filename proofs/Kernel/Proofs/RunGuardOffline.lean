import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.RunGuardReset
import Kernel.Proofs.ConsoleRunReportTick
import Kernel.Proofs.BootContinuationReportPlan
import Kernel.Proofs.LoaderBoundaryFramed
import Kernel.Proofs.RegistryGdtTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Handoff BootPair

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

structure OfflineReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  reset : ResetAt w e sig b i x
  device : x.nic.dev = NicAdmin.ResetPhase.resetting.device
  path : Span e sig (Registry.PC.protect (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b)) i x j y
  strings : StringStep x y
  before : Registry.PC.Before (traceWith e sig b) j
  tables : UserRun.TableFrame b y
  caller : ∃ p l a k, Ramfs.Returned w e sig b p l a ∧ 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧
    Reported w e sig b a.cpu.GPR false k i x j y

theorem ResetAt.offline (h : ResetAt w e sig b i x) (hb : Booted pin w e b)
    (pc : x.cpu.RIP = 0x20a130) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (OfflineReturn w e sig b i x) := by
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
  apply (logged.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ step => step.1.1.tick)).weaken
  rintro j y ⟨⟨done,str⟩,path⟩
  have after := reportThrough mem done.path
  exact ⟨h,dev pc,path,str,prior.through h.state h.covered path,
    h.tables.trans (Registry.Gdt.reportSpan done.path),p,l,a,k,ret,lo,hi,done,
    ⟨done.pos.ready,done.pos.map.root,done.pos.map.boot,after.backed⟩,
    LoaderMemory.caller hb.1 out.saved done.frame,
    load.afterReport hb.1 done.pos.ready.cpu.present done.frame after.domain⟩

end Kernel.Proofs.Direct.RunGuardCold
