import Kernel.Proofs.FlowCertTransportEarlyHighScan

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Guarantees

open Kernel.Proofs.Direct.ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 650000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Source.prepare
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Source.finishCopy
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Validate.prepare
early_guard_full Kernel.Proofs.Direct.ProcRecovery.Cold.directPresent

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret src off info : Addr} {n : Nat} {x : View} {r : RoleLoader.Role}

section
open Kernel.Proofs.Direct.ProcRecovery.Source

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.High.Source.copyPublic (hw : valid w) (h : Caller s src off n x) (d : Module w r src x.ram)
    (fit : off.toNat + n ≤ (r.bytes w).size) (p : Present x.ram) :
    High.Guard w D J (ProcRecovery.Source.cost n) x (Copied s (r.source+off) n x) := by
  have bytes : FileBytes x.ram (r.source + off) (r.bytes w) off.toNat n := by
    have b := (FileBytes.source d.image.contents).sub off.toNat n fit
    simpa only [Nat.zero_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using b
  unfold ProcRecovery.Source.cost
  refine (High.Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Source.prepare h d fit)).bind fun y c => ?_
  have input := Input.boot h d.image fit
  have rd : HighCopy.Stable D (r.source+off) n :=
    fun i hi dma => (input.stable i hi dma).elim
  have pos : (s-16).toNat = s.toNat-16 := h.below 16 (by decide)
  have lo := h.low
  have small := h.limit
  refine (High.Guard.workspaceCopy (D := D) (J := J) hw (c.caller h input bytes p)
    (by have := input.area.1; omega) rd h.copyArea.2.2 (by omega)
    (.inl (by change (0x6295c0 : Addr).toNat+n ≤ _; simp only [BitVec.reduceToNat]; omega))).bind fun _ post => ?_
  exact High.Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Source.finishCopy h c input post)

end

section
open Kernel.Proofs.Direct.ProcRecovery.Validate

theorem Local.Kernel.Proofs.Direct.ProcRecovery.Cold.High.Validate.copyHeaderPublic (hw : valid w) (h : Caller s ret src info x)
    (d : Source.Module w r src x.ram) (p : Present x.ram) :
    High.Guard w D J headerCost x (fun z => Read s src info x z ∧ HeaderBytes z.ram (r.bytes w)) := by
  unfold headerCost
  refine (High.Guard.ofGuard (Local.Kernel.Proofs.Direct.ProcRecovery.Cold.directPresent (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold.Validate.prepare h d) p)).bind ?_
  rintro y ⟨c,pp⟩
  have after := h.moduleAfter (c.preserved h) d
  have hi := r.bounds.2.2.2
  have dst : Inside Workspace elfEhdrAddr 64 := by
    change Inside Workspace 0x629580 64
    direct_bounds
  have lo := h.low
  have pos : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by have := h.high; omega)
  have copy := High.Guard.workspaceCopy (D := D) (J := J) hw (c.caller h after pp)
    (by omega) (HighCopy.module_stable (by omega)) dst (by omega) (.inl (by decide))
  exact copy.weaken fun _ u => postCopy h c after u

end

end Kernel.Proofs.Direct.NetRun.Early
