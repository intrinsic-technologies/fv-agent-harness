import Kernel.Proofs.SlotPhysRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.RandomRun (ByteAt byteBranch byteBranch_eq KeyLoop Rekeyed keyPc keyAddress
  keyGrow keyPc_eq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local macro "t_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.ATrackT.issue $site ?_ ?_ (fun _ => PhysKeep.ofStack InStack.nil)
     (tame_auto $site bool_true_rfl mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

local macro "t_store " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.ATrackT.issue $site ?_ ?_ (fun _ => ?_)
     (tame_auto $site bool_true_rfl mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

local macro "t_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine PhysTrack.Rules.jcc $site $target $fall (by decide +kernel) (by decide) (by decide)
               rfl ?_
             all_goals try s_norm []))

section Rules
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x : View}
  {Q : View → Prop} {pc : Addr}

theorem PhysTrack.storeRip {d v : BitVec 32} {rex : UInt8}
    (site : SlotModel.Site pc (Form.storeImm rex (.rip d) v)) (a next value : Addr)
    (hd : pc+11+d.signExtend 64 = a) (hf : pc+11 = next) (hv : v.signExtend 64 = value)
    (ip : x.pc = pc) (safe : Inside Workspace a 8)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x62a988)
    (gap : a.toNat + 8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat)
    (tm : Tame pc (Form.storeImm rex (.rip d) v))
    (cont : HighCert.ATrackT C PhysKeep D J n ⟨next,x.regs,x.flags,memStore x.ram a value⟩ Q) :
    HighCert.ATrackT C PhysKeep D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) tm fun _ => ?_
  · change Inside Workspace (x.pc+11+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change ∀ p b, (p,b) ∈ (Write.store (x.pc+11+d.signExtend 64) (v.signExtend 64)).journal →
      ¬ PhysKeep p
    rw [ip,hd]
    exact PhysKeep.store_data lo (by omega) gap
  · change HighCert.ATrackT C PhysKeep D J n ⟨x.pc+11,x.regs,x.flags,
      memStore x.ram (x.pc+11+d.signExtend 64) (v.signExtend 64)⟩ Q
    rw [ip,hd,hf,hv]; exact cont

end Rules

section Bytes
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x y : View} {s : Addr} {n j i : Nat}

theorem PhysTrack.RandomRun.storeByte (hi : i < 64) (hj : j < n) (hn : n ≤ 4096)
    (h : ByteAt x n j i 0x206c60 y) :
    HighCert.ATrackT C PhysKeep D J 4 y (ByteAt x n (j+1) i (byteBranch i)) := by
  have num : (bump j + 0x629980#64).toNat = 0x629980 + j := by
    rw [BitVec.add_comm]; exact addr_sum 0x629980 j (by simp; omega)
  have dst : Inside Workspace (bump j + 0x629980#64) 1 := by
    rw [BitVec.add_comm]; slot_guard [bump]
  apply HighCert.ATrackT.atPc h.ip
  t_store SlotModel.RandomRun.ip206c60 with [h.pos]
  · exact dst
  · exact PhysKeep.store_data (by rw [num]; omega) (by rw [num]; omega) (.inr (by rw [num]; omega))
  t_step SlotModel.RandomRun.ip206c67 with [h.pos,bump_next]
  t_step SlotModel.RandomRun.ip206c6a with [h.off]
  t_jcc SlotModel.RandomRun.ip206c6d to 0x206c30 else 0x206c6f
  apply HighCert.ATrackT.done
  refine ⟨⟨byteBranch_eq hi,?_,?_,?_⟩,?_⟩
  · simp
  · intro k hk keep
    have a : 13 ≠ k := fun e => keep (by simp [e])
    simp [a]
    exact h.keep k hk keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ hp lo up =>
      hp (by unfold Window; omega)
  · simp [h.off]

theorem PhysTrack.RandomRun.keyCycle (stack : Inside Workspace s 64) (sep : 0x629968 ≤ s.toNat)
    (hi : i < 8) (h : KeyLoop x s i y) :
    HighCert.ATrackT C PhysKeep D J 5 y (KeyLoop x s (i+1)) := by
  have pc : y.pc = 0x206ca0 := h.pc.trans (by simp [keyPc,Nat.ne_of_lt hi])
  have src : Inside Workspace (s + Rng.offset i) 4 := stack.sub _ _ (by omega)
  have fetch : Inside Inputs (s + Rng.offset i) 4 := src.mono fun _ g => g.input
  have num : (s + Rng.offset i).toNat = s.toNat + 4*i := addr_sum _ _ (by have := stack.1; omega)
  have read : Inside (Rng.Outside i) (s + Rng.offset i) 4 := by
    refine ⟨src.1,src.2.1,?_⟩
    intro p lo _
    unfold Rng.Outside Window
    omega
  have target : Rng.offset i + 0x629940#64 = Rng.dst i := by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add 0x629940 (4*i)).symm
  have dnum : (Rng.dst i).toNat = 0x629940 + 4*i := by
    unfold Rng.dst; exact addr_nat (by omega)
  have dest : Inside Workspace (Rng.dst i) 4 := by
    unfold Inside
    rw [dnum]
    exact ⟨by omega, by omega, fun _ lo up => .inl ⟨by omega,by omega⟩⟩
  apply HighCert.ATrackT.atPc pc
  t_step SlotModel.RandomRun.ip206ca0 with []
  · rw [h.bp,h.index,keyAddress]; exact fetch
  t_store SlotModel.RandomRun.ip206ca4 with []
  · rw [h.index,target]; exact dest
  · rw [h.index,target]
    exact PhysKeep.store_data (by rw [dnum]; omega) (by rw [dnum]; omega) (.inl (by rw [dnum]; omega))
  t_step SlotModel.RandomRun.ip206caa with []
  t_step SlotModel.RandomRun.ip206cae with []
  t_jcc SlotModel.RandomRun.ip206cb2 to 0x206ca0 else 0x206cb4
  apply HighCert.ATrackT.done
  have incr2 : Rng.offset i + 4#64 = Rng.offset (i+1) := Rng.incr i
  rw [h.index,h.bp,keyAddress,target]
  simp only [incr2]
  have grow := keyGrow h hi read
  refine ⟨keyPc_eq (i := i+1) (by omega),?_,?_,?_,grow.1,grow.2⟩
  · simp
  · simp [h.bp]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
    exact h.regs j hj (by simpa using keep)

theorem PhysTrack.RandomRun.keyReset (h : KeyLoop x s 8 y) :
    HighCert.ATrackT C PhysKeep D J 1 y (Rekeyed x s) := by
  have pc : y.pc = 0x206cb4 := h.pc
  apply HighCert.ATrackT.atPc pc
  refine PhysTrack.storeRip SlotModel.RandomRun.ip206cb4 0x629960 0x206cbf 0 (by decide +kernel)
    (by decide) (by decide +kernel) rfl ?_ (by decide) (by decide) (by decide)
    (tame_second SlotModel.RandomRun.ip206cb4 rfl mxField_rfl) ?_
  · slot_guard []
  apply HighCert.ATrackT.done
  refine ⟨rfl,h.regs,?_,WordAt.write _ _ _,?_⟩
  · apply Bytes.frame h.data (Rng.reset_frame _) (by decide)
    intro p hp
    unfold Window at *
    omega
  · refine (h.frame.mono ?_).trans ((Rng.reset_frame _).mono ?_)
    · intro p hp; unfold Rng.OutsideState Rng.Outside Window at *; omega
    · intro p hp; unfold Rng.OutsideState Window at *; omega

end Bytes

phys_read RandomRun.writeByte
phys_read RandomRun.rekey
end Kernel.Proofs.Direct.SlotModel.StackCopy
