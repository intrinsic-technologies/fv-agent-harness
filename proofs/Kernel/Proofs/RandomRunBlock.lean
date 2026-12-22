import Kernel.Proofs.RandomRunBlockFrame
import Kernel.Proofs.RandomRunMixChain

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem ip206b17 : Site 0x206b17 (rol32X 0x41 0xc3 8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206b1b : Site 0x206b1b (PrepMap.add32X 0x45 0xda) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206b1e : Site 0x206b1e (Form.store32X 0x44 2 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206b22 : Site 0x206b22 (PrepCert.Form.xor32X 0x44 0xd1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206b25 : Site 0x206b25 (rol32 0xc1 7) :=
  ⟨rol32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

variable {x y : View} {i : Nat} {ret : Addr}

theorem mixTail (h : Counted x i 0x206b17 y) : Cert 5 y (Counted x i 0x206b28) := by
  apply Cert.atPc h.ip
  reg_step ip206b17 with [rol32X]
  reg_step ip206b1b with [PrepMap.add32X]
  reg_step ip206b1e with [Form.store32X,h.bp]
  · direct_bounds
  reg_step ip206b22 with [PrepCert.Form.xor32X]
  reg_step ip206b25 with [rol32]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · simp [h.counter]

theorem doubleRound (hi : i < 10) (h : Round x i y) : Cert 116 y (Round x (i+1)) := by
  refine (saveCount hi h).bind (m := 115) fun _ saved => ?_
  refine (mixChain saved).bind (m := 8) fun _ mixed => ?_
  refine (reloadCount (i := i) mixed).bind (m := 7) fun _ count => ?_
  exact (mixTail count).bind fun _ tail => decrement hi tail

theorem chacha20Block (call : BlockCall ret x) : Cert 1454 x (BlockReturn x ret) := by
  refine (beginBlock call).bind (m := 1289) fun _ start => ?_
  exact (Cert.iterate (cost := 116) (limit := 10) (Round (blockBase x))
    (fun hi h => doubleRound hi h) 10 rfl start).bind fun _ h => endBlock call h

end Kernel.Proofs.Direct.RandomRun
