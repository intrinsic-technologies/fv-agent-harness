import Harness.Proofs.Guarantees.ToolsStatStage
import Kernel.Proofs.ProcessPipeCallCommit

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open VisitStatPath (VStatTick VStep statCopyTarget)
open _root_.Harness.Proofs.ProcessWorkspace.StartView (toolsCopyOutput)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a x : PlatformState} {k l : Nat} {i : Fin 16}

def StatBytes (x : PlatformState) (i : Fin 16) (c : PlatformState) : Prop :=
  Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
    ¬ ProcessView.Buffer x i x.cpu.GPR[6].toNat 32 p) x.cpu.external c.cpu.external

theorem finishSlots (start : StatAt w e sig b i l h k a)
    (bad : (view a).regs[0] ≠ 0 → (view a).regs[0].msb = true)
    (entry : AllowedEntry i (view h)) (handler : KernelHandler w e sig)
    (tree : UserState.Tree x.cpu.external i)
    (input : ProcessFiles.ScalarInput x h)
    (tables : Frame (c6iMetalLayout.slotTables i).contains x.cpu.external a.cpu.external)
    (slots : Frame (c6iMetalLayout.slotRange i).contains x.cpu.external a.cpu.external) :
    ∃ m, ProcessFiles.Ordinary.Cost e sig (VStatTick w e sig i b) m k a (fun t c =>
      StatEnd w e sig b l h t c ∧ StatBytes x i c) := by
  obtain ⟨n,path⟩ := stageSlots start bad handler
  suffices ∃ m, ProcessFiles.Ordinary.Cost e sig (VStatTick w e sig i b) (n+m) k a
      (fun t c => StatEnd w e sig b l h t c ∧ StatBytes x i c) by
    obtain ⟨m,plan⟩ := this
    exact ⟨n+m,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t c ⟨pre,done | buf⟩
  · exact ⟨0,Resume.PlanCost.here ⟨done,(slots.trans pre).mono fun _ hp => hp.1⟩⟩
  have pages : Frame (c6iMetalLayout.slotTables i).contains x.cpu.external c.cpu.external := by
    apply tables.trans
    intro p hp
    have area := (UserState.PageReads.slot hp).1
    refine buf.buffer.2 p ⟨Inputs.tables area,?_⟩
    unfold BootPT.area at area
    unfold Window
    omega
  obtain ⟨len,cert⟩ := statCopyTarget buf.buffer.1 entry.proc buf.ctx (by decide)
  have copy := toolsCopyOutput (B := VStep w e sig i) (base := b) (k := t) handler buf.ctx.ready
    buf.run.kernel buf.mem entry.slot (fun hit => .inr (.inr hit)) cert
  refine ⟨len+1+5,Resume.PlanCost.bind copy ?_⟩
  rintro u d ⟨seg,⟨z,res,mt⟩,frame⟩
  refine Resume.PlanCost.weaken (afterCopySlots buf start handler seg res mt) ?_
  rintro v f ⟨stop,last⟩
  refine ⟨stop,?_⟩
  rintro p ⟨hp,miss⟩
  have outside : ¬ ProcessView.Buffer c i (view h).regs[2].toNat 32 p := by
    rw [input.buf]
    rintro ⟨q,hq,hit⟩
    exact miss ⟨q,hq,(ProcessPipeCall.addressKeep tree pages).mpr hit⟩
  exact (last p hp).trans ((frame p ⟨hp,outside⟩).trans ((pre p hp).trans (slots p hp)))

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
