import Kernel.Proofs.NicBarAenq
import Kernel.Proofs.RunServicePosted
import Kernel.Proofs.NicBarEventCredit
import Kernel.Proofs.NicBarConfig

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {x y : PlatformState} {next : Addr} {src : Source} {cfg : Ena.Config} {m : Ram}
  {head : Nat} {v : UInt32}

structure Credit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (src : Source) (head i : Nat) (x : PlatformState) (j : Nat)
    (y : PlatformState) : Prop where
  result : Result w e sig next Reg.aenqHead src i x j y
  observed : ∃ k a o, j = k+1 ∧ Span e sig (Interruption w e sig) i x k a ∧
    Retirement w e sig next Reg.aenqHead src k a y o ∧
    o.mmioWrites = [⟨Reg.aenqHead,(head+16).toUInt32⟩]

theorem Result.credit (h : Result w e sig next Reg.aenqHead src i x j y)
    (bounded : head + 16 < 0xffffffff) (value : (src.value (view x)).toNat = head+16) :
    Credit w e sig next src head i x j y := by
  obtain ⟨k,a,o,idx,path,mt,_,_,ret⟩ := h.last
  refine ⟨h,k,a,o,idx,path,ret,?_⟩
  have same : src.value (view a) = src.value (view x) := by
    cases src with
    | imm => rfl
    | reg => simp only [Source.value,View.reg,mt.regs]
  have val : (head+16).toUInt32 ≠ sentinel := by
    intro eq
    have v := congrArg UInt32.toNat eq
    change (head + 16) % 4294967296 = 4294967295 at v
    omega
  rw [ret.trigger (by decide),same,value,ite_eq_right val]

theorem Programmed.aenqDma
    (post : Programmed w e x 0x2098e2 (programAenq x.cpu.external) j y) :
    Frame c6iMetalLayout.nicDma.contains x.cpu.external y.cpu.external := by
  refine Frame.trans ?_ (post.frame.mono ?_)
  · unfold programAenq
    exact ((RunService.store_dma _ (off := Reg.aenqBase) (by decide) 0x1607000).trans
      (RunService.store_dma _ (off := Reg.aenqBase+4) (by decide) 0)).trans (RunService.store_dma _ (off := Reg.aenqCaps) (by decide) 0x400010)
  · intro p hp
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
    unfold OutsideIST
    rw [InterruptFrame.inside]
    omega

end Kernel.Proofs.Direct.NicBar
