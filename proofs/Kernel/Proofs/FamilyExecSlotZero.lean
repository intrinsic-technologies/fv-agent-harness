import Kernel.Proofs.NicAdminMacCopySlot
import Kernel.Proofs.RunServiceRamfsWriteZero

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

tamex_read SlotModel.StackCopy.HighCopy.fill_startK
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_tail
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_restore

section Fill
variable {s ret dst d : Addr} {x y : View} {n i : Nat}
variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem HighCopy.fill_cycle_tameS (h : SlotModel.HighCopy.FillCaller s ret dst d n x)
    (offD : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d n) (log : ∀ k, k < n → J (d + bump k) (Direct.Fill.value x))
    (hi : i < n) (loop : Direct.HighCopy.FillLoop x s dst d n i y) :
    HighCert.ATrackS w C K D J 4 y (Direct.HighCopy.FillLoop x s dst d n (i+1)) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Direct.Fill.next,Nat.ne_of_lt hi])
  have high := h.high (by omega)
  have area : SlotModel.HighCert.Store x.ram dst d n := ⟨.inl high,h.present⟩
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  have srcReg := loop.regs 6 (by decide) (by decide)
  apply HighCert.ATrackS.atPc pc
  refine HighCert.ATrackS.memory
    (HighCert.ip206f00 (d+bump i) (Direct.HighCopy.high_stable high i hi))
    (SlotModel.HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi))
    (fun c z => HighCert.store8X_slot 0x40 6 _ z (offD c i hi))
    (fun c _ q v mem => by
      change (q,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
      rw [srcReg] at mem
      obtain ⟨rfl,_⟩ := Direct.HighCopy.fill_log (x := x) (d := d) (i := i) mem
      exact offD c i hi)
    rfl ?_ ?_ ?_ ⟨tame_pc (by decide) mxField_rfl,.inl (by decide)⟩ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,index]
    exact (area.keep loop.keep).sub i 1 hi
  · intro _ q v mem _
    change (q,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,rfl⟩ := Direct.HighCopy.fill_log (x := x) (d := d) (i := i) mem
    exact log i hi
  · intro _ q v mem
    change (q,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,_⟩ := Direct.HighCopy.fill_log (x := x) (d := d) (i := i) mem
    exact away i hi
  · try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    direct_regs [View.reg,Direct.Form.operandReg,gprNumber,rexR,srcReg]
    exact HighCert.ATrackS.ofStack
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_tail
        h hi loop) kfree

theorem HighCopy.memset_tameS (h : SlotModel.HighCopy.FillCaller s ret dst d n x)
    (offD : C → ∀ k, k < n → ¬ ForkTame.ServiceByte (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d n) (log : ∀ k, k < n → J (d + bump k) (Direct.Fill.value x))
    (slo : 0x1220000 ≤ s.toNat) (shi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackS w C K D J (Direct.Fill.cost n) x (Direct.HighCopy.FillPost s ret dst d n x) :=
  (HighCert.ATrackS.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.fill_startK h slo shi)
    kfree).bind fun _ start =>
    (HighCert.ATrackS.iterate (Direct.HighCopy.FillLoop x s dst d n)
      (fun lt => HighCopy.fill_cycle_tameS h offD away kfree dest log lt)
      n (Nat.zero_add n) start).bind fun _ done =>
        HighCert.ATrackS.ofStack
          (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_restore
            h done) kfree

end Fill
end Kernel.Proofs.Direct.SlotModel.StackCopy
