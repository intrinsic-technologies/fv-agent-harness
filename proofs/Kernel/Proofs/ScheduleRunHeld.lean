import Kernel.Proofs.ScheduleRunParked
import Kernel.Proofs.NanoTimeSlotFrame

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def HeldBytes (i : Fin 16) (p : Addr) : Prop :=
  BootPT.area p ∨ Window (procTF i).toNat 208 p

variable {i j : Fin 16} {m n t : Ram} {x y : View} {p ret arg result : Addr}
  {pid : BitVec 32}

theorem HeldBytes.input (h : HeldBytes i p) : Inputs p := by
  rcases h with h | h
  · grind [Direct.Inputs]
  have := procTF_nat i
  unfold Window at h
  exact Workspace.input (.inl ⟨by omega,by omega⟩)

theorem HeldBytes.ofParked (h : ParkedBytes i p) : HeldBytes i p := by
  right
  have := h.bounds
  unfold Window
  rw [procTF_nat]
  omega

theorem HeldBytes.offStack (h : HeldBytes i p) :
    p.toNat < 0x1220000 ∨ 0x1240000 ≤ p.toNat := by
  unfold HeldBytes BootPT.area Window at h
  rw [procTF_nat] at h
  omega

theorem HeldBytes.offSave (h : HeldBytes i p) (j : Fin 16) : ¬ FxState.Save.region j p := by
  unfold HeldBytes BootPT.area Window at h
  rw [procTF_nat] at h
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

theorem held_pick (f : Pick x y) (i : Fin 16) : Frame (HeldBytes i) x.ram y.ram := by
  rw [f.ram]
  refine (pickStack_frame x).mono ?_
  intro p hp
  have := hp.offStack
  unfold Window
  omega

theorem held_call {target : Addr} (f : AtCall j m target ret arg y) (i : Fin 16) :
    Frame (HeldBytes i) m y.ram := by
  refine f.frame.mono ?_
  intro p hp
  have := hp.offStack
  unfold Window
  omega

theorem held_words (h : Frame (HeldBytes i) m n) :
    Frame (Window (procTF i).toNat 176) m n :=
  h.mono fun _ hp => .inr ⟨hp.1,by have := hp.2; omega⟩

theorem held_answer (h : Frame (HeldBytes i) m n)
    (a : SysTransition.AnswerWords i x result m) : SysTransition.AnswerWords i x result n := by
  intro k hk
  apply (a k hk).frame (held_words h)
  have region : Inside (Window (procTF i).toNat 176) (procTF i) 176 :=
    ⟨(Direct.Schedule.procTF_inside i).1,(Direct.Schedule.procTF_inside i).2.1,
      fun _ lo hi => ⟨lo,hi⟩⟩
  exact (region.sub (8*k) 8 (by omega)).byte

theorem Parked.held (h : Parked i pid result m) (f : Frame (HeldBytes i) m n) :
    Parked i pid result n :=
  h.frame (f.mono fun _ hp => HeldBytes.ofParked hp)

structure Preserved (i : Fin 16) (m n : Ram) : Prop where
  held : Frame (HeldBytes i) m n
  slot : Frame (c6iMetalLayout.slotRange i).contains m n

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {b c : PlatformState} {rootSlot : Option (Fin 16)}

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserved.save (hw : valid w)
    (f : Frame (fun p => Resume.StableByte w p ∧ ¬ FxState.Save.region j p) m n)
    (i : Fin 16) : Preserved i m n := by
  refine ⟨f.mono fun _ hp => ⟨Inputs.stable hw hp.input,hp.offSave j⟩,f.mono ?_⟩
  intro p hp
  refine ⟨(NanoTime.slot_outside hw i p hp).1,?_⟩
  intro hit
  exact (NanoTime.slot_outside hw i p hp).2 (.inl (by
    have := FxState.Save.region_bounds j hit
    omega))

theorem Preserved.kernel (path : Span e sig (KernelChecked w e sig) k b l c)
    (hb : Ready w e b) (hc : Ready w e c)
    (f : Frame (HeldBytes i) b.cpu.external c.cpu.external) :
    Preserved i b.cpu.external c.cpu.external :=
  ⟨f,NanoTime.slot_frame (path.map fun _ _ _ _ _ h => h.checked) hb hc i⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
