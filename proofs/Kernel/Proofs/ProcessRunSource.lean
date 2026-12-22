import Kernel.Proofs.FxStateFrames
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.ProcessRunTail
import Kernel.Proofs.ScheduleRunFxCall
import Kernel.Proofs.UserImageRunCount

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (OutsideSave SavedReturn stackTF)
open Direct.UserMap (LayoutWords layoutArea)
open Direct.FsRecovery (Bounded)
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {m n : Ram} {rs : Regs} {x y : View}

def sourceArea (p : Fin 16) (q : Addr) := OutsideSave p q ∧ ¬ Window 0x123fee8 48 q

theorem source_roles (f : Frame (sourceArea p) m n) : Frame RoleBytes m n := by
  refine f.mono ?_
  rintro q ⟨i,h⟩
  have inp : Inputs q := by
    have := role_workspace (p := q) ⟨i,h⟩
    grind [Inputs]
  unfold Window at h
  unfold sourceArea OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  by_cases eq : p.val = i.val <;> exact ⟨⟨inp,by omega⟩,by omega⟩

theorem source_record (f : Frame (sourceArea p) m n) :
    Frame (Window (0x20d210+912*p.val+688) 224) m n := by
  refine f.mono ?_
  intro q h
  unfold Window at h
  unfold sourceArea OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  exact ⟨⟨Workspace.input (.inl (by omega)),by omega⟩,by omega⟩

theorem source_globals (f : Frame (sourceArea p) m n) :
    Frame (Window 0x20d020 0x1f0) m n := by
  refine f.mono ?_
  intro q h
  unfold Window at h
  have data : inData q := by unfold inData; omega
  unfold sourceArea OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  exact ⟨⟨by grind [Inputs],by omega⟩,by omega⟩

theorem source_pages (f : Frame (sourceArea p) m n) :
    Frame (SlotInit.pages p) m n := by
  refine f.mono ?_
  intro q h
  have area := UserState.pages_area p q h
  have inp : Inputs q := by grind [Inputs]
  unfold BootPT.area at area
  unfold sourceArea OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  exact ⟨⟨inp,by omega⟩,by omega⟩

theorem source_fds (f : Frame (sourceArea p) m n) : Frame (fdBytes p) m n :=
  (source_record f).mono fun _ h => by unfold fdBytes Window at *; omega

theorem source_counter (f : Frame (sourceArea p) m n) : Frame (Window 0x20d1f4 4) m n :=
  (source_globals f).mono fun _ h => by unfold Window at *; omega

theorem source_mapped (f : Frame (sourceArea p) m n) :
    Direct.UserImage.mapped n p = Direct.UserImage.mapped m p := by
  apply (source_record f).load
  unfold Inside Window
  rw [Direct.UserImage.counter_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem source_cwd (f : Frame (sourceArea p) m n) : cwd n p = cwd m p := by
  apply (source_record f).load
  unfold Inside Window
  rw [field_nat _ (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem source_stack (p : Fin 16) (rs : Regs) (m : Ram) :
    Frame (sourceArea p) m (forkStack rs m) := by
  refine (fork_stack_frame rs m).mono ?_
  intro q h
  have := h.2
  unfold Window at this ⊢
  omega

structure ForkResources (p : Fin 16) (m : Ram) : Prop where
  pid : PidBound m
  space : ¬pidFull m
  fds : Bounded m p
  small : (cwd m p).toNat < 256
  layout : LayoutWords m
  run : memLoad m (fieldAddr p 688) 32 = 1
  ret : memLoad m 0x123ff48 64 = 0x2070b2

theorem ForkResources.frame (h : ForkResources p m) (f : Frame (sourceArea p) m n) :
    ForkResources p n := by
  have word : memLoad n 0x20d1f4 32 = memLoad m 0x20d1f4 32 :=
    (source_counter f).load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨h.pid.frame (source_counter f),?_,descriptors_stable (source_fds f) h.fds,
    by rw [source_cwd f]; exact h.small,h.layout.frame ((source_globals f).mono ?_),
    ((source_roles f).load (role_inside p (by decide) (by decide))).trans h.run,?_⟩
  · unfold pidFull
    rw [word]
    exact h.space
  · intro q hq
    unfold layoutArea Window at *
    omega
  · refine (f.load ?_).trans h.ret
    have st := Direct.Schedule.savedStack p (a := 0x123ff48) (by decide) (by decide)
    refine ⟨st.1,st.2.1,fun q lo hi => ⟨st.2.2 q lo hi,?_⟩⟩
    change 0x123ff48 ≤ q.toNat at lo
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
