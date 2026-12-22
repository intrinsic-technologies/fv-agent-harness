import Kernel.Proofs.NetRunTxDma
import Kernel.Proofs.RunServiceSlot
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.NicBarSlotKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b u v : PlatformState} {o : StepObs} {k j h p : Nat}
  {live : List Ena.RxCompletion} {x y z : View} {f : ByteArray}

abbrev StoreStep (p : Nat) := HighCert.KernelSecure DmaRun.InputByte (Log p)

omit [Kernel.Proofs.NetworkConfig] in
theorem log_rx (p : Nat) : ∀ a v, Log p a v → ¬ RunService.RxRegion a :=
  fun _ _ hp => RunService.input_away (DescriptorByte.input hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem log_ctrl (p : Nat) :
    ∀ a v, Log p a v → ¬ RunService.AqRegion a ∧ ¬ Direct.NicBar.ConfigBytes a := by
  intro a _ hp
  refine ⟨?_,RunService.input_config (DescriptorByte.input hp)⟩
  change (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat ≤ a.toNat ∧
    a.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat + 16 at hp
  rw [addr_nat (by omega)] at hp
  unfold RunService.AqRegion
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem log_payload (p : Nat) : ∀ a v, Log p a v → ¬ EgressRun.Payload a := by
  intro a _ hp data
  change (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat ≤ a.toNat ∧
    a.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat + 16 at hp
  rw [addr_nat (by omega)] at hp
  unfold EgressRun.Payload at data
  omega

theorem store_holds (step : StoreStep p w e sig k u v o) (bound : f.size ≤ 1514)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) u) t →
      let a := raiseSignal (sig k) u
      DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    EgressRun.Holds f k u v o :=
  EgressRun.holds_step step.kernel.trace (log_payload p) bound targets

omit [Kernel.Proofs.NetworkConfig] in
theorem Prepared.frame (a : Prepared p x y) (mt : Matches y z)
    (inputs : Frame DmaRun.InputByte y.ram z.ram) : Prepared p x z :=
  ⟨mt.pc.trans a.pc,by rw [mt.regs,a.rcx],by rw [mt.regs,a.eax],a.call.matched mt,
    a.tail.frame mt.mem,a.fields.frame inputs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Prepared.matched (a : Prepared p x y)
    (mt : Direct.HighCert.Matches DmaRun.InputByte y z) : Prepared p x z :=
  a.frame mt.direct (mt.mem.mono fun _ hp =>
    .inl ⟨.inr (.inr (.inl (inputDma hp))),fun _ => hp⟩)

structure PreBell (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h p : Nat) (live : List Ena.RxCompletion) (x : View)
    (k : Nat) (u : PlatformState) (j : Nat) (v : PlatformState) : Prop where
  ready : HighCert.Ready w e v
  kernel : KernelState v
  kept : Kept u v
  data : DataKept u v
  active : RunService.Active e sig b h live j v
  held : ∀ d ∈ live, Frame (RunService.Held d) u.cpu.external v.cpu.external
  issue : Prepared p x (view v)
  frame : Frame Untouched u.cpu.external v.cpu.external
  path : Span e sig (StoreStep p w e sig) k u j v
  length : k + 16 ≤ j
  start : RunService.Active e sig b h live k u

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
