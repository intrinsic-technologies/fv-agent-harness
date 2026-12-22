import Kernel.Proofs.RoleLoaderEnter
import Kernel.Proofs.LoaderBoundaryCert
import Kernel.Proofs.RegistryBoundary

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {a b : PlatformState} {x : View} {r : Regs} {J : Addr → UInt8 → Prop}

structure Launch (w : InitialWorld) (a : PlatformState) (x y : View) : Prop where
  pc : y.pc = 0x208044
  sp : y.regs[4] = 0x123ffd0
  bp : y.regs[5] = 0x123ffd0
  ret : memLoad y.ram 0x123ffd8 64 = 0x208037
  prev : memLoad y.ram 0x123ffd0 64 = 0x123fff0
  inputs : Registry.LoaderStart w a y.ram
  frame : Frame (fun p => ¬ Window 0x123ffd0 16 p) x.ram y.ram

theorem launchCert (start : Registry.LoaderStart w a x.ram)
    (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (saved : NicExec.Saved r x.ram) (bp : r[5] = 0x123fff0) :
    Cert 11 x (Launch w a x) := by
  refine (Cert.ofDirect (NicExec.resumeRoles pc sp saved)).bind (k := 2) ?_
  rintro y ⟨z,done,call⟩
  apply (Cert.ofDirect (RoleLoader.enter_roles call.pc call.sp)).weaken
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

end Kernel.Proofs.Direct.LoaderBoundary
