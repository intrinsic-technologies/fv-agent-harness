import Kernel.Proofs.NicAdminMacTrapSlot
import Kernel.Proofs.NicAdminMacCopyRxCheck
import Kernel.Proofs.SlotStackPublicCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section Copy
variable {w : InitialWorld} {s ret dst d src a : Addr} {x y : View} {n i : Nat}
variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem HighCopy.copy_cycle_tameS (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (a + bump k))
    (offD : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a n) (keyD : HighCert.OffKey w d n)
    (hi : i < n) (loop : Direct.HighCopy.Loop x s dst d a n i y) :
    HighCert.ATrackS w C K D J 5 y (Direct.HighCopy.Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [Direct.PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have source := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply HighCert.ATrackS.atPc pc
  refine HighCert.ATrackS.memory (HighCert.ip206e70 (a+bump i) (rd i hi))
    (Direct.HighCert.Form.read8_public _ _ (keyA.sub i 1 (by omega)))
    (fun c z => HighCert.read8_slot 7 _ z (offA c i hi))
    (fun _ _ _ _ mem => by cases mem)
    rfl ?_ ?_ ?_ ⟨tame_pc (by decide) mxField_rfl,.inl (by decide)⟩ fun _ => ?_
  · direct_regs [HighCert.Form.read8,source,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine HighCert.ATrackS.memory (HighCert.ip206e74 (d+bump i) (wr i hi))
    (SlotModel.HighCert.Form.store8X_public _ _ _ (keyD.sub i 1 (by omega)))
    (fun c z => HighCert.store8X_slot 0x40 7 _ z (offD c i hi))
    (fun c _ q v mem => by
      revert mem
      try delta HighCert.Form.store8X
      try delta Direct.HighCert.Form.store8X
      simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
      intro mem
      obtain ⟨rfl,_⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
      exact offD c i hi)
    rfl ?_ ?_ ?_ ⟨tame_pc (by decide) mxField_rfl,.inl (by decide)⟩ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,get⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · intro _ p v mem
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,_⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact away i hi
  · try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    direct_regs [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    exact HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_tail
        (h.buffers (by omega)) h.bound hi loop)
      kfree

theorem HighCopy.memcpy_tameS (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (a + bump k))
    (offD : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (keyA : HighCert.OffKey w a n) (keyD : HighCert.OffKey w d n)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackS w C K D J (Direct.HighCopy.cost n) x (Direct.HighCopy.Post s ret dst d a n x) :=
  (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.copy_start_highK h lo hi)
    kfree).bind fun _ start =>
    (HighCert.ATrackS.iterate (Direct.HighCopy.Loop x s dst d a n)
      (fun lt => HighCopy.copy_cycle_tameS h rd wr log offA offD away kfree keyA keyD lt)
      n (Nat.zero_add n) start).bind fun _ done =>
        HighCert.ATrackS.ofStack
          (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_restore
            h.stack h.target h.disjoint h.fetch h.len done) kfree

end Copy
end Kernel.Proofs.Direct.SlotModel.StackCopy
