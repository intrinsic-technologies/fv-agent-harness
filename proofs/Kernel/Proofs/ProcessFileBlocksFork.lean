import Kernel.Proofs.ProcessFileBlocksClear
import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFilesForkComplete
import Kernel.Proofs.ProcessRunDrop

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct.FsRun (Metadata TableBytes)
open Direct.ProcessRun (fieldAddr field_nat)
open Direct.FsRecovery (Bounded fixed_low fixed_high)
open Direct.FsRecovery.Fork (output_frame)
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open SlotModel.ProcessRun (cwd cwdRam contextRam context_frame context_cwd outsideContext
  openRefs_addr filesRam files_bound tailRam published_frame root_frame call_frame fork_stack_frame)
open SlotModel.ProcessRun.Family (tables_stage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Regular
variable {m : Ram} {p c : Fin 16} {P : Ram → Prop}
variable (frame : ∀ {r s}, Frame Metadata r s → P r → P s)
  (increment : ∀ {r : Ram} {v : BitVec 32}, v.toNat < 256 → P r →
    P (memStore r (inodeRefs v) (memLoad r (inodeRefs v) 32 + 1)))

include frame increment in
private theorem copyDirectory (old : P m) (c : Fin 16)
    (small : (cwd m p).toNat < 256) : P (cwdRam m p c) := by
  have := field_nat c (off := 724) (by decide)
  let t := memStore m (fieldAddr c 724) (cwd m p)
  have first : P t := by
    refine frame (Frame.afterWrite m (fieldAddr c 724) (cwd m p) (.refl _) (by omega) ?_) old
    intro q h lo hi
    unfold Metadata Window at h
    omega
  have inc := increment small first
  refine frame (Frame.afterWrite _ 0x123fee8 0x2015b7#64 (.refl _) (by decide) ?_) inc
  intro q h lo hi
  unfold Metadata Window at h
  change 0x123fee8 ≤ q.toNat at lo
  omega

include frame increment in
theorem forkTail (old : P m) (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) : P (tailRam m bp p c) := by
  have context : P (contextRam m p c) := by
    refine frame ((context_frame m p c).mono ?_) old
    intro q h
    unfold Metadata Window at h
    unfold outsideContext Window
    constructor <;> omega
  have files : P (filesRam m p c) :=
    copyDirectory frame increment (p := p) context c (by rw [context_cwd]; exact small)
  unfold tailRam
  refine frame (((output_frame diff (files_bound c small bound) bp).mono ?_).trans
    ((published_frame _ c).mono ?_)) files
  · intro q h
    rcases h with pool | area
    · unfold Window at pool
      exact ⟨fixed_low c (by omega),.inl (by omega)⟩
    exact ⟨fixed_high c (by omega),.inl (by omega)⟩
  · intro q h win
    unfold Metadata Window at h
    unfold Window at win
    omega

end Regular

end Kernel.Proofs.Direct.ProcessFiles
