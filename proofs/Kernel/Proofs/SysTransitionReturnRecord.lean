import Kernel.Proofs.SysTransitionAssembly
import Kernel.Proofs.ScheduleRunRecorded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (Recorded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l : Nat} {b a c d : PlatformState} {i : Fin 16} {x y : View} {ret f : Addr}
  {o : StepObs}

def ExitRecord (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check :=
  Registry.PC.protect (Recorded e sig (ExitStep w e sig i f))

theorem ExitRecord.tick (s : ExitRecord w e sig i f k b c o) (model : PlatformState) :
    Assembly.Tick w e sig model k b c o :=
  ⟨s.1.1.priv,s.1.2.control,s.1.1.run,s.1.1.modelReplay,.inl s.1.1.live.uart⟩

theorem ExitRecord.path (path : Span e sig (ExitRecord w e sig i f) k b j c) :
    Span e sig (ExitStep w e sig i f) k b j c :=
  path.map fun _ _ _ _ _ s => s.1.1

theorem ExitRecord.returning (hw : valid w)
    (s : Registry.PC.protect (ReturnChecked w e sig i f) k a c o) :
    ExitRecord w e sig i f k a c o := by
  have r := s.1.1
  exact ⟨⟨.inr r,.stable hw s.1.2.1 (returnJournal r) r.stable
    (by rw [r.mxcsr]; exact id)⟩,s.2⟩

theorem ExitRecord.loading (s : Registry.PC.protect (Recorded e sig (KernelChecked w e sig))
    k b c o) : ExitRecord w e sig i f k b c o :=
  ⟨⟨.inl s.1.1,s.1.2⟩,s.2⟩

theorem Reloaded.selected (p : Reloaded i ret x y)
    (src : SlotModel.Selected w e i b) (mt : Matches x (view b))
    (path : Span e sig (KernelChecked w e sig) k b j a)
    (ready : Ready w e a) (kernel : KernelState a) (kept : Kept b a)
    (data : DataKept b a) (dst : Matches y (view a)) :
    SlotModel.Selected w e i a := by
  have pt : Frame BootPT.area b.cpu.external a.cpu.external := by
    intro addr hp
    have h := Direct.Inputs.tables hp
    exact (dst.mem addr h).trans ((p.tables addr hp).trans (mt.mem addr h).symm)
  exact ⟨ready,kernel,src.system.transfer kept.regs,ready.image src.image pt,
    kept.root.trans src.root,KernelChecked.memory path src.ready ready kept src.memory,
    by rw [data.debugctl]; exact src.off⟩

theorem Reloaded.finishRecorded (p : Reloaded i ret x y)
    (src : SlotModel.Selected w e i b) (mt : Matches x (view b))
    (path : Span e sig (Registry.PC.protect (Recorded e sig (KernelChecked w e sig))) k b j a)
    (ready : Ready w e a) (kernel : KernelState a) (kept : Kept b a)
    (data : DataKept b a) (dst : Matches y (view a))
    (he : EnvValid c6iMetalLayout e) (ordinary : UserAccess.OrdinaryData b.cpu)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (prior : UserRun.Prior sig k b)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (ExitRecord w e sig i (procWord i x.ram 19)) 1 j a
      (fun l c => FastResult w b i ret x c ∧ UserRun.AtUser w sig l i c) := by
  have steps := path.map (Q := Recorded e sig (KernelChecked w e sig)) fun _ _ _ _ _ s => s.1
  have history := steps.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1
  have sel := p.selected src mt history ready kernel kept data dst
  have last := returnUser sel he p.ready dst (data.ordinary ordinary)
    (Recorded.mxcsr steps mx) (prior.block history) ((UserRun.TableFrame.block history).gdt gdt)
  apply (last.map (Q := ExitRecord w e sig i (procWord i x.ram 19))
    (fun _ _ _ _ _ s => ExitRecord.returning ready.world s)).weaken
  rintro _ _ ⟨out,user⟩
  exact ⟨⟨data.trans out.data,a,y,p,dst,out⟩,user⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
