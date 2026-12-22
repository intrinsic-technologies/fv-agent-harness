import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.NicExecCounters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j : Nat} {m n : Ram} {p : Addr} {r : Regs}

structure ResetWords (r : Regs) (m : Ram) : Prop where
  saved : NicExec.Saved r m
  off : memLoad m 0x62a9d8 32 = 0
  code : memLoad m 0x62a9dc 32 = 1
  count : memLoad m 0x62a9e0 16 = 0
  counters : NicExec.Counters m

namespace ResetWords

def area (p : Addr) : Prop :=
  Window 0x123ffa8 56 p ∨ Window 0x62a9d8 10 p ∨ Window 0x62a9e4 8 p

theorem setup (pre : NicExec.ReadSequence w e a b) (counters : NicExec.Counters b.cpu.external) :
    ResetWords a.cpu.GPR b.cpu.external :=
  ⟨pre.setup.saved,pre.setup.unposted.online,pre.setup.result,pre.setup.unposted.aq,counters⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem workspace (hp : area p) : Workspace p := by
  unfold Workspace
  unfold area Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem frame (h : ResetWords r m) (fr : Frame area m n) : ResetWords r n := by
  have control : Inside area 0x62a9d8 10 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨lo,hi⟩)⟩
  exact ⟨h.saved.frame (fr.mono fun _ => Or.inl),
    (fr.load (a := 0x62a9d8) (n := 32) (control.sub 0 4 (by decide))).trans h.off,
    (fr.load (a := 0x62a9dc) (n := 32) (control.sub 4 4 (by decide))).trans h.code,
    (fr.load (a := 0x62a9e0) (n := 16) (control.sub 8 2 (by decide))).trans h.count,
    h.counters.frame (fr.mono fun _ hp => .inr (.inr hp))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem reset (h : ResetWords r m) (hw : valid w)
    (fr : Frame (fun p => NicAdmin.Probe.Kept w p ∧ ¬ Window 0x123fe20 112 p) m n) :
    ResetWords r n := by
  apply h.frame
  refine fr.mono fun p hp => ⟨⟨NicExec.protectedOfWorkspace hw (workspace hp),?_⟩,?_⟩
  all_goals unfold area Window at hp; unfold Window; omega

theorem admin (h : ResetWords r b.cpu.external)
    (out : NicExec.AdminStart w e sig i b j c) : ResetWords r c.cpu.external := by
  apply h.frame
  refine out.frame.mono fun p hp =>
    ⟨NicExec.protectedOfWorkspace out.ready.cpu.world (workspace hp),?_,?_⟩
  all_goals unfold area Window at hp; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem bound (h : ResetWords r m) : (memLoad m 0x62a9e0 16).toNat ≤ 11 := by
  rw [h.count]
  decide

end ResetWords

end Kernel.Proofs.Direct.BootPair
