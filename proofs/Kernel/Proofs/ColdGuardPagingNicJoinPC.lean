import Kernel.Proofs.ColdGuardPagingNicResetPC
import Kernel.Proofs.EntryRestoreStringCursor
import Kernel.Proofs.ColdGuardPagingNicBacking
import Kernel.Proofs.EntryRestoreStringAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Response
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry BootPair
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b : PlatformState} {i l : Nat}

theorem resetPlanPC (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (PC.protect (Paired w e sig (NicAdmin.ReadCheck w e sig))) i b (fun j c =>
      StringStep b c ∧ NicAdmin.ResetReturn w e sig i b j c ∧
      (∃ q : NicAdmin.Probe, q.Active c) ∧ Span e sig (NicAdmin.ReadCheck w e sig) i b j c ∧
      ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ ResetState w e sig model k a.cpu.GPR j c) := by
  obtain ⟨k,lo,hi,pre⟩ := out.resetStart hb start
  have read := out.boot.read
  have plan := NicAdmin.resetRunPC (i := i) (sig := sig) hb.2.1 read.ready read.idle read.pc
    read.setup.base read.setup.sp read.response pre.report.session.nonzero
  have paired := planPairedWith (w := w) (H := Span e sig (NicAdmin.ReadCheck w e sig) i b)
    plan (.zero _ _) (fun edge chk prev => ⟨chk.1.modelReplay,prev.snoc edge chk.1⟩)
  apply (paired.map (Q := PC.protect (Paired w e sig (NicAdmin.ReadCheck w e sig)))
    (fun _ _ _ _ _ chk => ⟨⟨chk.1.1,chk.2⟩,chk.1.2⟩)).weaken
  rintro j c ⟨⟨fields,res,active⟩,path⟩
  have fr := res.registryFrame
  have post : AfterRead w e sig model k i b j c :=
    ⟨path,fr,pre.report.roles.frame hb.1 fr,NicAdmin.ReadCheck.advance pre.mac hb.1 path res.silent,
      pre.report.session.preserved hb.1 fr⟩
  exact ⟨fields,res,active,path,k,lo,hi,pre.read post res.ready (pre.words.reset hb.1 res.frame)⟩

theorem resetAdminPC (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (PC.protect (Paired w e sig (ResetStep w e sig))) i b (fun j c =>
      StringStep b c ∧ ResetBranch w e sig model l a i b j c ∧
      (c.cpu.RIP = 0x208ed0 → ∃ q : NicAdmin.Probe, q.Active c)) := by
  apply ((out.resetPlanPC hb start).map (Q := PC.protect (Paired w e sig (ResetStep w e sig)))
    (fun _ _ _ _ _ chk => ⟨⟨.inl chk.1.1,chk.1.2⟩,chk.2⟩)).bind
  rintro u d ⟨fields,res,active,read,k,lo,hi,pre⟩
  rcases res.exit with ⟨pc,dma⟩ | timeout
  · have setup := out.boot.read.setup
    have bp := (res.regs 5 (by decide) (by decide)).trans setup.bp
    have plan := pre.adminPC hb.2.1 dma pc res.sp bp (res.base setup.base) res.address
    apply (plan.history.plan.map (Q := PC.protect (Paired w e sig (ResetStep w e sig)))
      (fun _ _ _ _ _ chk => ⟨⟨.inr chk.1.1,chk.1.2⟩,chk.2⟩)).weaken
    rintro j c ⟨path,cost,admin,post⟩
    refine ⟨fields.trans (StringStep.admin admin),
      ⟨res.registryFrame.trans admin.registryFrame,⟨k,lo,hi,post⟩,
        .inl ⟨u,d,read,res,pc,dma,path.map (fun _ _ _ _ _ chk => chk.1.1),cost,admin⟩⟩,?_⟩
    rw [admin.pc]
    intro bad
    exact False.elim ((by decide : (0x2098a0 : Addr) ≠ 0x208ed0) bad)
  · exact .here ⟨fields,⟨res.registryFrame,⟨k,lo,hi,pre⟩,.inr ⟨read,res,timeout⟩⟩,fun _ => active⟩

end Kernel.Proofs.Direct.RunGuardCold.Response
