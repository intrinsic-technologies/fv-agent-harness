import Harness.Proofs.Guarantees.ToolsStatCopy
import Harness.Proofs.Guarantees.ToolsFileFramesCopy
import Harness.Proofs.Guarantees.ToolsFileFramesPaths

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open VisitStatPath (VStatTick VStep statCopyTarget)
open Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
  (vFollowLeaf vResolveS)
open _root_.Harness.Proofs.ProcessWorkspace.StartView (toolsCopyOutput)
open _root_.Harness.Proofs.ProcessWorkspace.StartView.ToolsPaths (kernelSlots pathSlot)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c : PlatformState} {k l t : Nat} {i : Fin 16}

theorem stageSlots (start : StatAt w e sig b i l h k a)
    (bad : (view a).regs[0] ≠ 0 → (view a).regs[0].msb = true)
    (handler : KernelHandler w e sig) :
    ∃ n, ProcessFiles.Ordinary.Cost e sig (VStatTick w e sig i b) n k a (fun t c =>
      Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external ∧
        (StatEnd w e sig b l h t c ∨ StatBuffer w e sig b i k a h t c)) := by
  rcases Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData.lookup start.inv bad with ⟨n,r,nb,_,done⟩ | ⟨chosen,fill⟩
  · refine ⟨n,Resume.PlanCost.weaken (vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
      start.run.ready start.run.kernel (fun hit => .inl hit) done) ?_⟩
    rintro t c ⟨steps,last,y,out,mt⟩
    exact ⟨kernelSlots last.ready.world steps i,
      .inl (out.endAt mt (start.run.trans last) start.inv.frame nb)⟩
  have first := vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
    start.run.ready start.run.kernel (fun hit => .inl hit) fill
  suffices ∃ m, ProcessFiles.Ordinary.Cost e sig (VStatTick w e sig i b) (17+m) k a (fun t c =>
      Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external ∧
        (StatEnd w e sig b l h t c ∨ StatBuffer w e sig b i k a h t c)) by
    obtain ⟨m,path⟩ := this
    exact ⟨17+m,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨before,seg1,y,kind,matchY⟩
  obtain ⟨m,call⟩ := Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData.Filled.copy (kind.transfer matchY) chosen.2
  refine ⟨m,Resume.PlanCost.weaken (vFollowLeaf (B := VStep w e sig i) (base := b) (k := t) handler
    seg1.ready seg1.kernel (fun hit => .inl hit) call) ?_⟩
  rintro u d ⟨after,seg2,z,⟨inv,_⟩,matchZ⟩
  have buf := inv.transfer matchZ
  have run := seg1.trans seg2
  have ctx := start.ctx.after run (statFrame buf.2)
  have mem := (before.trans after).fold (fun _ v => restricted w v.cpu.external) start.mem
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨kernelSlots run.ready.world (before.trans after) i,.inr ⟨run,ctx,mem,buf⟩⟩

theorem afterCopySlots {u : Nat} {d : PlatformState} {z : View}
    (buf : StatBuffer w e sig b i k a h t c)
    (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig)
    (copy : SegEnd w e sig b t c u d)
    (result : Copy32Result i (view h).regs[2] 0x204302 (view c) z)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view d)) :
    ProcessFiles.Ordinary.Cost e sig (VStatTick w e sig i b) 5 u d (fun t f =>
      StatEnd w e sig b l h t f ∧ Frame (c6iMetalLayout.slotRange i).contains d.cpu.external f.cpu.external) := by
  have staged := buf
  have back := staged.buffer.1.copied staged.buffer.2 result mt.direct.mem mt.pc mt.regs
  have ep := Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Copied32.finishStat start.inv back
  refine Resume.PlanCost.weaken (vFollowLeaf (B := VStep w e sig i) (base := b) (k := u) handler
    copy.ready copy.kernel (fun hit => .inl hit) ep) ?_
  rintro v f ⟨steps,last,y,out,rel⟩
  have run := ((start.run.trans staged.run).trans copy).trans last
  have fr := start.inv.frame.trans (copiedFrame back.frame)
  exact ⟨out.endAt rel run fr back.nonblocking,kernelSlots last.ready.world steps i⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
