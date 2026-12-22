import Kernel.Proofs.ProcessRunForkErrors

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (OutsideSave)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j : Nat}
  {s : TraceStates} {b d : PlatformState} {p c : Fin 16} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem source_tables (fr : Frame (sourceArea p) m n) : Frame BootPT.area m n := by
  refine fr.mono ?_
  intro q hp
  have inp := Inputs.tables hp
  unfold sourceArea OutsideSave FxState.Save.region Window
  rw [FxState.slot_nat]
  unfold BootPT.area at hp
  exact ⟨⟨inp,by omega⟩,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem away_source (p : Fin 16) (fr : Frame awayCall m n) : Frame (sourceArea p) m n := by
  refine fr.mono ?_
  intro q hp
  have h := hp.2
  unfold awayCall Window at *
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ForkEntry.live (h : ForkEntry p (view b)) : Transport.live lm b p :=
  .inl (UInt32.toBitVec_inj.mp ((field_load b p (off := 688) (by decide)).symm.trans h.run))

structure Chosen (w : InitialWorld) (e : PlatformEnv) (p c : Fin 16)
    (b d : PlatformState) : Prop where
  selected : Selected w e p d
  keep : Kept b d
  data : DataKept b d
  diff : p ≠ c
  child : 3 ≤ c.val
  free : memLoad b.cpu.external (fieldAddr c 688) 32 = 0
  pending : PendingCopy (view b).regs p c (view d)
  frame : Frame (sourceArea p) b.cpu.external d.cpu.external
  reads : ∀ t, Frame (UserState.Reads t) b.cpu.external d.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun
