import Kernel.Proofs.ColdGuardPagingNicJoinPC
import Kernel.Proofs.NicExecShutdownMac
import Kernel.Proofs.ColdGuardPagingNicShutdownPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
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

namespace BootPair

theorem ResetBranch.reportPC (post : ResetBranch w e sig model l a i b j c)
    (hb : Booted pin w e model) (fields : StringStep b c)
    (active : c.cpu.RIP = 0x208ed0 → ∃ q : NicAdmin.Probe, q.Active c) :
    Resume.Plan e sig (PC.protect (Paired w e sig (ResetOrReportStep w e sig))) j c
      (fun n d => StringStep b d ∧ ResetOrReport w e sig model l a i b n d ∧
        RunMac.Cursor w e sig model n d ∧
        (d.cpu.RIP = 0x20a130 → d.nic.dev = NicAdmin.ResetPhase.resetting.device)) := by
  obtain ⟨k,lo,hi,state⟩ := post.state
  rcases post.exit with ⟨_,_,_,_,_,_,_,_,admin⟩ | ⟨_,res,pc⟩
  · have different : c.cpu.RIP ≠ 0x20a130 := by rw [admin.pc]; decide
    exact .here ⟨fields,⟨post.frame,⟨k,lo,hi,state.report⟩,.inl ⟨post,admin.pc⟩,
      fun bad => False.elim (different bad)⟩,state.mac,fun bad => False.elim (different bad)⟩
  · have plan := state.failureBootPC hb pc res.sp (active pc)
    apply (plan.map (Q := PC.protect (Paired w e sig (ResetOrReportStep w e sig)))
      (fun _ _ _ _ _ chk => ⟨⟨.inr chk.1.1,chk.1.2⟩,chk.2⟩)).weaken
    rintro _ _ ⟨last,path,out,report,mac,dev,boot⟩
    exact ⟨fields.trans last,⟨post.frame.trans out.frame,⟨k,lo,hi,report⟩,
      .inr ⟨j,c,post,pc,path,out⟩,fun _ => res.boot.trans boot⟩,mac,fun _ => dev⟩

end BootPair

open BootPair

theorem RunGuardCold.Response.resetOrReportPC (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (PC.protect (Paired w e sig (ResetOrReportStep w e sig))) i b
      (fun n d => StringStep b d ∧ ResetOrReport w e sig model l a i b n d ∧
        RunMac.Cursor w e sig model n d ∧
        (d.cpu.RIP = 0x20a130 → d.nic.dev = NicAdmin.ResetPhase.resetting.device)) := by
  apply ((out.resetAdminPC hb start).map (Q := PC.protect (Paired w e sig (ResetOrReportStep w e sig)))
    (fun _ _ _ _ _ chk => ⟨⟨.inl chk.1.1,chk.1.2⟩,chk.2⟩)).bind
  rintro _ _ ⟨fields,post,active⟩
  exact post.reportPC hb fields active

end Kernel.Proofs.Direct
