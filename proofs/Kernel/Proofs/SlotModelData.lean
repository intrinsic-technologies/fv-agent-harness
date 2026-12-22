import Kernel.Proofs.ScheduleRunModel
import Kernel.Proofs.SlotModelLeaves

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem rooted {m n : Ram} {cr : Addr} (r : Schedule.Rooted m cr)
    (hf : Frame Protected m n) : Schedule.Rooted n cr := by
  refine ⟨r.boot.keep (hf.mono fun _ => Protected.boot),?_⟩
  rcases r.path with h | ⟨i,h,branch⟩
  · exact .inl h
  · exact .inr ⟨i,h,Protected.supervisor branch hf⟩

theorem transfer [inst : Bindings] {s t : BusCpu} (h : Schedule.SlotCore inst s)
    (eq : fixedPart t = fixedPart s) (hf : Frame Protected s.external.ram t.external.ram) :
    Schedule.SlotCore inst t := by
  have prev := h.transfer_eq (t := {t with external := s.external}) eq rfl
  exact ⟨h.machine.transfer eq,prev.cs,prev.code,prev.mode,prev.rpl,prev.priv,
    prev.debug,prev.seg,rooted prev.mapping hf,prev.stack⟩

namespace LeafMem

scoped instance (priority := 12000) dataModel [inst : Bindings] : DataModel Uart.Bus :=
  { Schedule.SlotMem.dataModel with
    StoreSafe := Apart Protected
    modelReady_memStore := fun lin _ v h _ safe eq he =>
      transfer h eq (by rw [he]; exact bus_store_frame _ lin v safe) }

scoped instance (priority := 12000) stackModel [inst : Bindings] : StackModel Uart.Bus where
  modelReady_stack := Schedule.SlotMem.stackModel.modelReady_stack
  dataReady_cet := Schedule.SlotMem.stackModel.dataReady_cet
  translateStack := Schedule.SlotMem.stackModel.translateStack

end LeafMem
end Kernel.Proofs.Direct.SlotModel
