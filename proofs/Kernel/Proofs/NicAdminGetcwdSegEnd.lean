import Kernel.Proofs.RunGuardFreshRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {l l1 l2 : Nat}

structure SegEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) (l2 : Nat) (c : PlatformState) : Prop where
  body : Span e sig (Tick w e sig b) l h l2 c
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept h c
  data : SlotModel.DataKept h c
  backing : Direct.HighCert.Backing h.cpu.external c.cpu.external
  tables : UserRun.TableFrame h c
  memory : UserRun.UserMemory h.cpu.external → UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l h → UserRun.Prior sig l2 c
  mx : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR

theorem SegEnd.trans (s : SegEnd w e sig b l h l1 c) (t : SegEnd w e sig b l1 c l2 d) :
    SegEnd w e sig b l h l2 d :=
  ⟨s.body.trans t.body,t.ready,t.kernel,s.kept.trans t.kept,s.data.trans t.data,
    fun p hp => t.backing p (s.backing p hp),s.tables.trans t.tables,
    fun old => t.memory (s.memory old),fun old => t.prior (s.prior old),
    fun v => t.mx (s.mx v)⟩

theorem SegEnd.ofHistory (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l h l2 c)
    (start : SlotModel.Ready w e h) (finish : SlotModel.Ready w e c)
    (kc : SlotModel.KernelState c) (kp : SlotModel.Kept h c) (dk : SlotModel.DataKept h c) :
    SegEnd w e sig b l h l2 c := by
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l h l2 c :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have mxC : c.cpu.MXCSR = h.cpu.MXCSR :=
    hist.fold (fun _ z => z.cpu.MXCSR = h.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.mxcsr.trans prev
  have back : Direct.HighCert.Backing h.cpu.external c.cpu.external :=
    hist.fold (fun _ z => Direct.HighCert.Backing h.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge s p hp =>
        SlotModel.HighCert.replayPresent edge s.1.kernel.replays p (prev p hp)
  exact ⟨hist.map fun _ _ _ _ _ s => .inr (.inl s),finish,kc,kp,dk,back,
    UserRun.TableFrame.block steps,
    fun old => SlotModel.KernelChecked.memory steps start finish kp old,
    fun old => old.block steps,fun v => by rw [mxC]; exact v⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
