import Kernel.Proofs.ProcessPipeCallSegmentFrame
import Kernel.Proofs.ProcessPipeCallTaken
import Kernel.Proofs.ProcessRingsTicks
import Kernel.Proofs.ProcessPipeCallReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (ReadCursor ReadSaved SavedCheck savedSpan)
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.ProcessRings (Advance Open Lower Quiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x z : View} {j k d u t n : Nat} {s : TraceStates}
  {b a c start : PlatformState} {sp : Addr} {p : Rings.Pipe} {i : Fin 16}

theorem consumeAtCut (st : SysRead.Stack sp) (fr : Frame (SysRead.outside sp i) x.ram z.ram)
    (cur : ReadCursor w e sig b start u z a)
    (path : Span e sig (SavedCheck C K J w e sig b (row p)) u a t c)
    (bytes : ReadBytes i (row p) x n z.ram) :
    ReadBytes i (row p) x n c.cpu.external ∧
    Frame (c6iMetalLayout.slotTables i).contains x.ram c.cpu.external ∧
    Frame (Window (Pipe.dataAddr (row p)).toNat 4096) x.ram c.cpu.external := by
  have hw := cur.atStore.ready.world
  have saved := savedSpan path
  have user := (UserImage.reads_frame hw cur.atStore.frame i).trans
    (saved.mono (Q := UserState.Reads i) fun _ hp => .inl ⟨i,hp⟩)
  refine ⟨readFrame bytes (user.mono fun _ hp => .inl hp),?_,?_⟩
  · refine (fr.mono ?_).trans (user.mono fun _ hp => .inr (.inl (UserState.PageReads.slot hp)))
    intro q hq
    have := UserState.slot_tables (s := i) hq
    have := st.hi
    unfold SysRead.outside SysRead.stable Window
    refine ⟨by omega,fun hit => ?_⟩
    have := UserState.slot_high (s := i) hit
    omega
  have prev : Frame FsRun.Records x.ram z.ram :=
    fr.mono fun _ hp => st.low i (by have := hp.2; omega)
  have pre : Frame FsRun.Records z.ram a.cpu.external :=
    cur.atStore.frame.mono fun _ hp => Direct.Inputs.stable hw (FsRun.Records.input hp)
  have data := Pipe.data_nat (row p)
  have hd := Pipe.head_nat (row p)
  refine Frame.trans ((prev.trans pre).mono ?_) (saved.mono ?_)
  · intro q hq
    unfold Window at hq
    unfold FsRun.Records
    omega
  intro q hq
  right
  unfold Window at hq
  unfold FsRun.Records Window
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
