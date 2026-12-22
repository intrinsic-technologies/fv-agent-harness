import Kernel.Proofs.FlowCertFeatureCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure FeatureEntry (w : InitialWorld) (e : PlatformEnv) (q : FeatureReq) (b c : PlatformState) :
    Prop extends FeatureArgs q (view b) (view c) where
  live : Live.Ready w e c
  cmd : Bytes c.cpu.external q.src 64 (fun j => q.data[j]!)
  ret : WordAt c.cpu.external (bump q.sp) q.ret
  frame : Frame (fun p => Resume.StableByte w p ∧ q.outside p) b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {q : FeatureReq}
variable {sig : SignalSchedule} {i n : Nat}

theorem FeatureEntry.command (h : FeatureEntry w e q b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some q.data[j]! := by
  have di : (view c).reg 7 = bump q.src := h.rdi
  rw [di,bump,← BitVec.ofNat_add]
  exact h.cmd j hj

theorem FeatureEntry.ofCall {y : View} (live : Live.Ready w e c)
    (done : FeatureCall q (view b) y) (hc : Matches y (view c))
    (kept : Frame (Resume.StableByte w) y.ram c.cpu.external)
    (lo : 0x1220000 ≤ q.sp) (sep : q.sp + 8 ≤ q.src) (hi : q.src + 64 ≤ 0x123fff8) :
    FeatureEntry w e q b c := by
  have args : FeatureArgs q (view b) (view c) := by
    refine ⟨hc.pc.trans done.pc,?_,?_,?_,?_,?_,?_,?_,hc.flags.trans done.flags⟩
    all_goals rw [hc.regs]
    · exact done.sp
    · exact done.bp
    · exact done.rdi
    · exact done.rsi
    · exact done.dx
    · exact done.cx
    · exact done.regs
  refine ⟨args,live,?_,?_,fun p hp => (kept p hp.1).trans (done.frame p hp.2)⟩
  · apply done.cmd.frame hc.mem (by omega)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply done.ret.frame hc.mem
    intro j hj
    left
    unfold Workspace bump
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

end Kernel.Proofs.Direct.FlowCert
