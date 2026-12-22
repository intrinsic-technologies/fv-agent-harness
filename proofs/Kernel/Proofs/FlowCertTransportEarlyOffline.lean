import Kernel.Proofs.FlowCertTransportEarlyShutdown
import Kernel.Proofs.FlowCertTransportEarlyAdmin
import Kernel.Proofs.ColdGuardPagingNicOfflinePC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open Kernel.Spec.Guarantees.Definitions
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k l : Nat} {r : Regs}

open BootPair

theorem resetFailureBootKept (state : ResetState w e sig model k r i b)
    (hb : Booted pin w e model) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (active : ∃ q : NicAdmin.Probe, q.Active b) :
    Resume.Plan e sig (Kept (Paired w e sig (NicExec.ShutdownStep w e sig))) i b (fun j c =>
      StringStep b c ∧ Span e sig (NicExec.ShutdownStep w e sig) i b j c ∧
      NicExec.AtReport w e sig model b r false (NicExec.failureCode (view b)) j c ∧
      BeforeReport w e sig model k j c ∧ RunMac.Cursor w e sig model j c ∧
      c.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
      Span e sig (RunIngress.BootCheck e sig) i b j c) := by
  have plan := offlineBootTraceKept hb.2.1 hb (state.mac.beforeTx hb) state.ready pc sp
    state.words.off state.report.session.nonzero state.words.saved state.words.bound
  have paired := planPairedWith (w := w) (H := Span e sig (NicExec.ShutdownStep w e sig) i b)
    plan (.zero _ _) (fun edge chk prev => ⟨by
      rcases chk.logged.1 with stop | read
      · exact stop.modelReplay
      · exact read.modelReplay,prev.snoc edge chk.logged.1⟩)
  apply (paired.map (Q := Kept (Paired w e sig (NicExec.ShutdownStep w e sig)))
    (fun _ _ _ _ _ chk => chk.1.relabel ⟨chk.1.logged.1,chk.2⟩)).weaken
  rintro j c ⟨⟨fields,out,dev,reset⟩,path⟩
  have report := state.report.through (path.map fun _ _ _ _ edge step => step.beforeConsole edge)
    out.live out.frame
  exact ⟨fields,path,out,report,NicExec.shutdownCursor state.mac out.live path (reset.silent active),dev,
    reset.bootSpan active⟩

theorem branchReportKept (post : ResetBranch w e sig model l a i b j c)
    (hb : Booted pin w e model) (fields : StringStep b c)
    (active : c.cpu.RIP = 0x208ed0 → ∃ q : NicAdmin.Probe, q.Active c) :
    Resume.Plan e sig (Kept (Paired w e sig (ResetOrReportStep w e sig))) j c
      (fun n d => StringStep b d ∧ ResetOrReport w e sig model l a i b n d ∧
        RunMac.Cursor w e sig model n d ∧
        (d.cpu.RIP = 0x20a130 → d.nic.dev = NicAdmin.ResetPhase.resetting.device)) := by
  obtain ⟨k,lo,hi,state⟩ := post.state
  rcases post.exit with ⟨_,_,_,_,_,_,_,_,admin⟩ | ⟨_,res,pc⟩
  · have different : c.cpu.RIP ≠ 0x20a130 := by rw [admin.pc]; decide
    exact .here ⟨fields,⟨post.frame,⟨k,lo,hi,state.report⟩,.inl ⟨post,admin.pc⟩,
      fun bad => False.elim (different bad)⟩,state.mac,fun bad => False.elim (different bad)⟩
  · have plan := resetFailureBootKept state hb pc res.sp (active pc)
    apply (plan.map (Q := Kept (Paired w e sig (ResetOrReportStep w e sig)))
      (fun _ _ _ _ _ chk => chk.relabel ⟨.inr chk.logged.1.1,chk.logged.1.2⟩)).weaken
    rintro _ _ ⟨last,path,out,report,mac,dev,boot⟩
    exact ⟨fields.trans last,⟨post.frame.trans out.frame,⟨k,lo,hi,report⟩,
      .inr ⟨j,c,post,pc,path,out⟩,fun _ => res.boot.trans boot⟩,mac,fun _ => dev⟩

theorem resetOrReportKept (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (Kept (Paired w e sig (ResetOrReportStep w e sig))) i b
      (fun n d => StringStep b d ∧ ResetOrReport w e sig model l a i b n d ∧
        RunMac.Cursor w e sig model n d ∧
        (d.cpu.RIP = 0x20a130 → d.nic.dev = NicAdmin.ResetPhase.resetting.device)) := by
  apply ((resetAdminKept out hb start).map (Q := Kept (Paired w e sig (ResetOrReportStep w e sig)))
    (fun _ _ _ _ _ chk => chk.relabel ⟨.inl chk.logged.1.1,chk.logged.1.2⟩)).bind
  rintro _ _ ⟨fields,post,active⟩
  exact branchReportKept post hb fields active

theorem bootResetKept (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.Plan e sig (Kept (PortCodec.KernelEarly w e sig)) 0 model
      (PortCodec.AtResetPC w e sig model) := by
  apply (bootResponse hb sig).plan.bind
  rintro i b ⟨j,l,a,ret,out,ready,prior,strings,str⟩
  have reset := resetOrReportKept out hb (ret.start hb)
  have history := planPairedWith (w := w)
    (H := Span e sig (Kept (Paired w e sig (ResetOrReportStep w e sig))) i b)
    reset (.zero _ _) (fun edge chk prev => ⟨chk.logged.1.2,prev.snoc edge chk⟩)
  apply (history.map (Q := Kept (PortCodec.KernelEarly w e sig))
    (fun _ _ _ _ edge h => h.1.relabel (PortCodec.resetEarly edge h.1.logged.1))).weaken
  rintro n d ⟨⟨last,post,cur,dev⟩,path⟩
  have files := out.boot.files hb ret.afterAt.base (ret.ready.fs hb.1) ret.ready.workDirectory
  exact ⟨⟨j,l,a,i,b,ret,out,post,str.trans last⟩,ready.nic hb.1 post.frame,
    files.nic hb.1 post.frame,post.dmaBacked,cur,Kept.before path prior out.mac.state out.mac.covers,
    last.ready strings,dev⟩

end Kernel.Proofs.Direct.NetRun.Early
