import Kernel.Proofs.PortCodecPaging
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.RegistryGdt
import Kernel.Proofs.UserRunTables
import Kernel.Proofs.BootContinuationPlan
import Kernel.Proofs.EntryRestoreStringDevices

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {j l i k : Nat}

def KernelEarly (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => b.cpu.CPL = 0 ∧ Early w e sig k b c o

theorem resetEarly {o : StepObs} (edge : Edge e sig k b c o)
    (h : Paired w e sig (ResetOrReportStep w e sig) k b c o) :
    KernelEarly w e sig k b c o :=
  ⟨(h.1.beforeConsole edge).1,⟨h.1.run,h.1.control,(h.1.beforeConsole edge).2.1⟩,h.2⟩

theorem AtReset.tables (h : AtReset w e sig model k c) (hb : Booted pin w e model) :
    UserRun.TableFrame model c := by
  obtain ⟨_,_,_,_,_,ret,out,post⟩ := h.1
  exact (UserRun.TableFrame.cold hb ret.afterAt.base.path).trans
    ((out.boot.read.frame.trans post.frame).mono fun _ => Registry.Gdt.fixed hb.1)

def AtResetPC (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (c : PlatformState) : Prop :=
  (∃ j l a i b, Ramfs.Returned w e sig model j l a ∧ RunGuardCold.Response w e sig model l a i b ∧
    ResetOrReport w e sig model l a i b k c ∧ StringStep a c) ∧
    Ramfs.Ready w c.cpu.external ∧ BootFiles w c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external ∧
    RunMac.Cursor w e sig model k c ∧ Registry.PC.Before (traceWith e sig model) k ∧
    StringReady c ∧ (c.cpu.RIP = 0x20a130 → c.nic.dev = NicAdmin.ResetPhase.resetting.device)

theorem AtResetPC.mac (h : AtResetPC w e sig model k c) : AtResetMac w e sig model k c := by
  obtain ⟨⟨j,l,x,i,y,ret,out,post,_⟩,ready,files,dma,cur,_⟩ := h
  exact ⟨⟨⟨j,l,x,i,y,ret,out,post⟩,ready,files,dma⟩,cur⟩

theorem AtResetPC.strings (h : AtResetPC w e sig model k c) : StringReady c :=
  h.2.2.2.2.2.2.1

theorem resetHistory (hb : Booted pin w e model) (ret : Ramfs.Returned w e sig model j l a)
    (out : RunGuardCold.Response w e sig model l a i b)
    (ready : Ramfs.Ready w b.cpu.external) (str : StringStep a b) (strings : StringReady b)
    (prior : Registry.PC.Before (traceWith e sig model) i)
    (reset : Resume.Plan e sig (Registry.PC.protect (Paired w e sig (ResetOrReportStep w e sig)))
      i b (fun n d => StringStep b d ∧ ResetOrReport w e sig model l a i b n d ∧
        RunMac.Cursor w e sig model n d ∧
        (d.cpu.RIP = 0x20a130 → d.nic.dev = NicAdmin.ResetPhase.resetting.device))) :
    Resume.Plan e sig (KernelEarly w e sig) i b (AtResetPC w e sig model) := by
  have history := planPairedWith (w := w)
    (H := Span e sig (Registry.PC.protect (Paired w e sig (ResetOrReportStep w e sig))) i b)
    reset (.zero _ _) (fun edge chk prev => ⟨chk.1.2,prev.snoc edge chk⟩)
  apply (history.map (Q := KernelEarly w e sig)
    (fun _ _ _ _ edge h => resetEarly edge h.1.1)).weaken
  rintro n d ⟨⟨last,post,cur,dev⟩,path⟩
  have files := out.boot.files hb ret.afterAt.base (ret.ready.fs hb.1) ret.ready.workDirectory
  exact ⟨⟨j,l,a,i,b,ret,out,post,str.trans last⟩,ready.nic hb.1 post.frame,
    files.nic hb.1 post.frame,post.dmaBacked,cur,prior.through out.mac.state out.mac.covers path,
    last.ready strings,dev⟩

end Kernel.Proofs.Direct.PortCodec
