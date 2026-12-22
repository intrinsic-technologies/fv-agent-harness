import Kernel.Proofs.RandomRunSlotBytes
import Kernel.Proofs.RandomRunGenerate
import Kernel.Proofs.FsRecoverySlotForms

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Round Mixing roundPc left localStore Counted rol32X rol32)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {x y : View} {i : Nat}

slot_rule RandomRun.ip206999
slot_rule RandomRun.ip20699e
slot_rule RandomRun.ip2069a1
slot_rule RandomRun.ip2069b0
slot_rule RandomRun.ip206b11
slot_rule RandomRun.ip206b78
slot_rule RandomRun.ip206b7a
slot_rule RandomRun.ip206b81
slot_rule RandomRun.ip206b28
slot_rule RandomRun.ip206b2a
slot_rule RandomRun.ip2069bd
slot_rule RandomRun.mix2069bd
slot_rule RandomRun.ip2069c7
slot_rule RandomRun.mix2069c7
slot_rule RandomRun.ip2069d0
slot_rule RandomRun.mix2069d0
slot_rule RandomRun.ip2069e1
slot_rule RandomRun.mix2069e1
slot_rule RandomRun.ip2069ee
slot_rule RandomRun.mix2069ee
slot_rule RandomRun.ip206a01
slot_rule RandomRun.mix206a01
slot_rule RandomRun.ip206a17
slot_rule RandomRun.mix206a17
slot_rule RandomRun.ip206a25
slot_rule RandomRun.mix206a25
slot_rule RandomRun.ip206a2f
slot_rule RandomRun.mix206a2f
slot_rule RandomRun.ip206a39
slot_rule RandomRun.mix206a39
slot_rule RandomRun.ip206a46
slot_rule RandomRun.mix206a46
slot_rule RandomRun.ip206a50
slot_rule RandomRun.mix206a50
slot_rule RandomRun.ip206a5a
slot_rule RandomRun.mix206a5a
slot_rule RandomRun.ip206a64
slot_rule RandomRun.mix206a64
slot_rule RandomRun.ip206a6e
slot_rule RandomRun.mix206a6e
slot_rule RandomRun.ip206a78
slot_rule RandomRun.mix206a78
slot_rule RandomRun.ip206a85
slot_rule RandomRun.mix206a85
slot_rule RandomRun.ip206a93
slot_rule RandomRun.mix206a93
slot_rule RandomRun.ip206a9c
slot_rule RandomRun.mix206a9c
slot_rule RandomRun.ip206aa6
slot_rule RandomRun.mix206aa6
slot_rule RandomRun.ip206ab4
slot_rule RandomRun.mix206ab4
slot_rule RandomRun.ip206ac5
slot_rule RandomRun.mix206ac5
slot_rule RandomRun.ip206ad7
slot_rule RandomRun.mix206ad7
slot_rule RandomRun.ip206aec
slot_rule RandomRun.mix206aec
slot_rule RandomRun.ip206af5
slot_rule RandomRun.mix206af5
slot_rule RandomRun.ip206b03
slot_rule RandomRun.mix206b03
slot_rule RandomRun.ip206b0e
slot_rule RandomRun.mix206b0e
slot_rule RandomRun.ip206b17
slot_rule RandomRun.ip206b1b
slot_rule RandomRun.ip206b1e
slot_rule RandomRun.ip206b22
slot_rule RandomRun.ip206b25
slot_rule RandomRun.ip206c1a
slot_rule RandomRun.startCount
slot_rule RandomRun.reloadCount
slot_rule RandomRun.decrement
slot_rule RandomRun.readyOutput
slot_rule RandomRun.fillStart

theorem saveCount (hi : i < 10) (h : Round x i y) : Cert 1 y (Mixing x (left i) 0x2069b6) := by
  have ip : y.pc = 0x2069b0 := h.ip.trans (by simp [roundPc,Nat.ne_of_lt hi])
  apply Cert.atPc ip
  slot_step ip2069b0 with []
  · slot_guard [h.bp]
  apply Cert.done
  rw [h.bp,h.counter]
  refine ⟨⟨rfl,h.sp,h.bp,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · exact read_back _ 0x123fe0c (left i) (by decide) (by decide)

theorem mixTail (h : Counted x i 0x206b17 y) : Cert 5 y (Counted x i 0x206b28) := by
  apply Cert.atPc h.ip
  slot_step ip206b17 with [rol32X]
  slot_step ip206b1b with [Direct.PrepMap.add32X]
  slot_step ip206b1e with [Form.store32X,h.bp]
  · slot_guard []
  slot_step ip206b22 with [Direct.PrepCert.Form.xor32X]
  slot_step ip206b25 with [rol32]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · simp [h.counter]

end Kernel.Proofs.Direct.SlotModel.RandomRun
