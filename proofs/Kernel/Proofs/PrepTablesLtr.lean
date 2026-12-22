import Kernel.Proofs.PrepTablesSites
import Kernel.Proofs.PrepTablesTrOps
import Kernel.Proofs.PrepNmiRead

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable [inst : Bindings] {s : Cpu}

theorem read_task (hc : PrepRam.Core inst s) (h : PrepNmi.Tables true s)
    (tags : SystemTags s.TR) (task : Available s.external) :
    (Load_Segment_Descriptor 0x30 s.TR false).run s = (.ok freeTask,PrepNmi.afterLinear s) := by
  rw [← task_cache tags]
  exact h.load hc 0x30 s.TR rfl rfl (by decide) task.low

theorem read_task_high (hc : PrepRam.Core inst s) (h : PrepNmi.Tables true s)
    (task : Available s.external) :
    (Load_Segment_Descriptor_High 0x30).run s = (.ok 0,PrepNmi.afterLinear s) := by
  unfold Load_Segment_Descriptor_High
  spec_bind_with (high_address hc h)
  exact PrepNmi.linear hc task.high (by decide)

theorem save_task (hc : PrepRam.Core inst s) (h : PrepNmi.Tables true s)
    (task : Available s.external) :
    (Store_Segment_Descriptor DescriptorRead.ktr false).run s = (.ok (),stored s) := by
  unfold Store_Segment_Descriptor
  spec_bind_with (h.gdt_address hc 0x30 rfl (by decide))
  spec_bind_rfl
  exact linear_write hc task

theorem exec_ltr (a : IRQ.Armed s) (ctx : PrepNmi.Context true s)
    (width : inst.processor.config.Max_Linear_Address = 48)
    (ax : s.GPR[0].setWidth 16 = 0x30) (tags : SystemTags s.TR)
    (task : Available s.external) :
    (Op.ltr.execute s.DS).run (fetched s 4) =
      (.ok (),{stored (trReads (fetched s 4)) with Next_IP := 0x200254, TR := DescriptorRead.ktr}) := by
  let t := {fetched s 4 with Next_IP := 0x200254}
  let u := PrepNmi.afterLinear t
  let v := PrepNmi.afterLinear u
  let w := PrepNmi.afterLinear v
  have hc : PrepRam.Core inst s := a.model
  have pe := MemoryModel.fetchReady_cr0 (s := beforeFetch s)
    (MemoryModel.modelReady_fetchReady a.model)
  have md : In64BitMode (fetched s 4) := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have mode := currentMode_run (fetched s 4) pe a.cpu.efer.lma
  have ht : PrepRam.Core inst t := hc.transfer_eq rfl rfl
  have hu := PrepNmi.core_afterLinear ht
  have hv := PrepNmi.core_afterLinear hu
  have hw := PrepNmi.core_afterLinear hv
  have tab : PrepNmi.Tables true t := ctx.tables.transfer_eq rfl rfl
  rw [tr_ax s.DS md mode hc.priv ctx.vmx ax]
  exact tr_body (s := t) (u := u) (v := v) (w := w) width
    (read_task ht tab tags task)
    (md.of_cs_lma_eq rfl rfl)
    (read_task_high hu tab.afterLinear task)
    (currentMode_run v pe a.cpu.efer.lma)
    (read_task hv tab.afterLinear.afterLinear tags task)
    (save_task hw tab.afterLinear.afterLinear.afterLinear task)

variable [Kernel.Proofs.NetworkConfig]

theorem ltr (a : IRQ.Armed s) (code : Immutable s.external)
    (ctx : PrepNmi.Context true s) (pc : s.RIP = 0x200251)
    (width : inst.processor.config.Max_Linear_Address = 48)
    (ax : s.GPR[0].setWidth 16 = 0x30) (tags : SystemTags s.TR)
    (task : Available s.external) : X86.Machine.step s = some (.next (afterLtr s)) := by
  let t := {stored (trReads (fetched s 4)) with Next_IP := 0x200254, TR := DescriptorRead.ktr}
  have md : In64BitMode t := in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma
  have step := Op.ltr.step a pc (Op.ltr.at_site code pc) (by rw [pc]; decide)
    (exec_ltr a ctx width ax tags task) md
  rw [finish (t := t) rfl a.ready.repeatClear a.ready.msr] at step
  exact step

end Kernel.Proofs.Direct.PrepTables
