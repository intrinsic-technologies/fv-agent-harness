import Kernel.Proofs.LoaderBoundaryColdTrace
import Kernel.Proofs.LoaderBoundaryColdRoles
import Kernel.Proofs.NicExecDirectionBase

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {a b : PlatformState} {x : View} {r : Regs}

theorem Direction.launch (start : Registry.LoaderStart w a x.ram)
    (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (saved : NicExec.Saved r x.ram) (bp : r[5] = 0x123fff0) :
    Direction.Guard 11 x (Launch w a x) := by
  refine (Direction.Checked.NicExec.guardResumeRoles pc sp saved).bind (m := 2) ?_
  rintro y ⟨z,done,call⟩
  apply (Direction.Checked.RoleLoader.Cold.enter_roles call.pc call.sp).weaken
  intro u pre
  have base : y.regs[5] = 0x123fff0 :=
    (call.keep 5 (by decide) (by decide)).trans (done.bp.trans bp)
  have keep : Frame (fun p => ¬ Window 0x123ffd0 16 p) x.ram u.ram := by
    apply Frame.trans (m' := y.ram)
    · rw [call.ram,done.ram]
      apply Frame.afterWrite _ _ _ (.refl _) (by decide)
      intro p away lo hi
      change 0x123ffd8 ≤ p.toNat at lo
      change p.toNat < 0x123ffe0 at hi
      unfold Window at away
      omega
    · apply pre.frame.mono
      intro p away
      unfold Window at away ⊢
      omega
  refine ⟨pre.pc,pre.sp,pre.bp,?_,?_,start.frame (keep.mono ?_),keep⟩
  · rw [pre.mem]
    exact (read_past _ _ _ _ _ (by decide)).trans call.read
  · rw [pre.mem,base,word64_at]
  · intro p hp
    unfold Window
    rcases hp with area | load | layout
    · unfold RoleLoader.Area at area
      omega
    · have := Registry.loading_bounds load
      omega
    · have := Registry.layout_control_bounds layout
      omega

variable [Kernel.Proofs.NetworkConfig]

theorem launchCold (hb : Booted pin w e a) (start : Registry.LoaderStart w a b.cpu.external)
    (h : HighCert.Ready w e b) (pc : b.cpu.RIP = 0x208f12) (sp : b.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r b.cpu.external) (bp : r[5] = 0x123fff0)
    (strings : EntryRestore.Handoff.StringReady b) :
    Resume.PlanCost e sig (ColdEvidence.controlled w e sig) 11 i b
      (fun _ c => Arrival w e b (Launch w a (view b)) c) :=
  ColdEvidence.low hb.2.1 ⟨h,start.present hb h.cpu.present⟩ strings
    (Direction.LowGuard.ofDirect (Direction.launch (x := view b) start pc sp saved bp))
    (.refl _) (.refl _)

end Kernel.Proofs.Direct.LoaderBoundary
