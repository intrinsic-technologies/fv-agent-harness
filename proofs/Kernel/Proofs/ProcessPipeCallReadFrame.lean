import Kernel.Proofs.ProcessPipeCallRead
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.SysTransitionReadParkReturn
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.UserImageRunActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (Buffer BytesAt)
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {u a c z : PlatformState} {j t n : Nat} {sp ret va : Addr}
  {x : View} {D : Addr → Prop} {K : Check} {xs : List UInt8}

theorem readOutside (hw : valid w)
    (path : Span e sig
      (SysTransition.CodeCheck D (target a.cpu.external i va n) w e sig K) j a t c) :
    Frame (fun q => (c6iMetalLayout.slotRange i).contains q ∧ ¬ Buffer a i va.toNat n q)
      a.cpu.external c.cpu.external := by
  let outside := fun q => (c6iMetalLayout.slotRange i).contains q ∧ ¬ Buffer a i va.toNat n q
  refine path.fold (fun _ y => Frame outside a.cpu.external y.cpu.external) (.refl _) ?_
  intro _ _ _ _ prev _ hit
  have step := (SysTransition.CodeCheck.control hit).1
  obtain ⟨r,retired,fr⟩ := RunService.cpu_frame (D := outside) step.replays (by
    rintro q v store ⟨slot,miss⟩
    have off := NanoTime.slot_outside hw i q slot
    exact miss (step.journal store off.2 off.1.1))
  refine prev.trans (fr.trans (device_frame_on step.edge retired step.dma
    (SysTransition.trap_bar step) ?_))
  rintro q ⟨slot,_⟩ nic
  exact RunSecurity.nic_outside_slot hw nic i slot

omit [Kernel.Proofs.NetworkConfig] in
theorem readTables (hw : valid w) (st : SysRead.Stack sp)
    (out : SysRead.Post i sp ret (view a) x)
    (stable : Frame (Resume.StableByte w) x.ram c.cpu.external) :
    Frame (c6iMetalLayout.slotTables i).contains a.cpu.external c.cpu.external := by
  refine Frame.trans (out.untouched.mono ?_) ((UserImage.reads_frame hw stable i).mono
    fun _ hp => .inr (.inl (UserState.PageReads.slot hp)))
  intro q hq
  have hi := st.hi
  have bounds := UserState.slot_tables (s := i) hq
  unfold SysRead.untouched SysRead.stable Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem readsTables (fr : Frame (UserState.Reads i) a.cpu.external c.cpu.external) :
    Frame (c6iMetalLayout.slotTables i).contains a.cpu.external c.cpu.external :=
  fr.mono fun _ hp => .inr (.inl (UserState.PageReads.slot hp))

theorem readMemory (hw : valid w) (tree : UserState.Tree u.cpu.external i)
    (pre : Frame (UserState.Reads i) u.cpu.external a.cpu.external)
    (st : SysRead.Stack sp)
    (path : Span e sig
      (SysTransition.CodeCheck D (target a.cpu.external i va n) w e sig K) j a t c)
    (out : SysRead.Post i sp ret (view a) x)
    (stable : Frame (Resume.StableByte w) x.ram c.cpu.external)
    (post : Frame (UserState.Reads i) c.cpu.external z.cpu.external) :
    ProcessView.Frame i u z (Buffer u i va.toNat n) := by
  have tables := ((readsTables pre).trans (readTables hw st out stable)).trans (readsTables post)
  refine ⟨tables,fun _ _ _ => addressKeep tree tables,?_⟩
  intro q slot miss
  have away : ¬ Buffer a i va.toNat n q := by
    rintro ⟨d,hd,hit⟩
    exact miss ⟨d,hd,(addressKeep tree (readsTables pre)).mpr hit⟩
  exact (post q (.inl slot)).trans
    ((readOutside hw path q ⟨slot,away⟩).trans (pre q (.inl slot)))

end Kernel.Proofs.Direct.ProcessPipeCall
