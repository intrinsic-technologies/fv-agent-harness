import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.RandomRunExtract
import Kernel.Proofs.RandomRunInvoke

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Kernel.Proofs.Direct.RandomRun (ByteAt byteBranch byteBranch_eq Clear clearExtend atDisp
  shiftTwo outputNumber KeyLoop Rekeyed keyPc keyAddress keyGrow keyPc_eq AfterBlock Scrubbed
  outsideCall outsideScratch outsideOutput)

variable {x y : View} {s ctr : Addr} {n j i : Nat}

def storeDword (am : AddrMode) (v : BitVec 32) : Form :=
  { Direct.RandomRun.storeDword am v with
    guard := fun x => Inside Workspace (x.ea am (6+am.tail.length)) 4 }

slot_rule RandomRun.storeDword_ok
slot_rule RandomRun.ip206cd0
slot_rule RandomRun.ip206c4a
slot_rule RandomRun.ip206c4c
slot_rule RandomRun.ip206c4e
slot_rule RandomRun.ip206c50
slot_rule RandomRun.ip206c55
slot_rule RandomRun.ip206c59
slot_rule RandomRun.ip206c60
slot_rule RandomRun.ip206c67
slot_rule RandomRun.ip206c6a
slot_rule RandomRun.ip206c6d
slot_rule RandomRun.ip206c6f
slot_rule RandomRun.ip206c74
slot_rule RandomRun.ip206c77
slot_rule RandomRun.ip206c79
slot_rule RandomRun.ip206c30
slot_rule RandomRun.ip206c33
slot_rule RandomRun.ip206c13
slot_rule RandomRun.ip206c1d
slot_rule RandomRun.ip206c21
slot_rule RandomRun.ip206c96
slot_rule RandomRun.ip206c98
slot_rule RandomRun.ip206ca0
slot_rule RandomRun.ip206ca4
slot_rule RandomRun.ip206caa
slot_rule RandomRun.ip206cae
slot_rule RandomRun.ip206cb2
slot_rule RandomRun.ip206cb4
slot_rule RandomRun.ip206cbf
slot_rule RandomRun.ip206cc1
slot_rule RandomRun.ip206cc5
slot_rule RandomRun.ip206cd8
slot_rule RandomRun.ip206cdb
slot_rule RandomRun.ip206cdf
slot_rule RandomRun.ip206ce1
slot_rule RandomRun.ip206ce6
slot_rule RandomRun.ip206ce9
slot_rule RandomRun.ip206cec
slot_rule RandomRun.ip206cf1
slot_rule RandomRun.ip206cf4
slot_rule RandomRun.ip206cfb
slot_rule RandomRun.ip206cff
slot_rule RandomRun.byteStart
slot_rule RandomRun.selectByte
slot_rule RandomRun.testByte
slot_rule RandomRun.clearStart
slot_rule RandomRun.keyStart

theorem storeByte (hi : i < 64) (hj : j < n) (hn : n ≤ 4096)
    (h : ByteAt x n j i 0x206c60 y) : Cert 4 y (ByteAt x n (j+1) i (byteBranch i)) := by
  have num : (bump j + 0x629980#64).toNat = 0x629980 + j := by
    rw [BitVec.add_comm]; exact addr_sum 0x629980 j (by simp; omega)
  have dst : Inside Workspace (bump j + 0x629980#64) 1 := by
    rw [BitVec.add_comm]; slot_guard [bump]
  apply Cert.atPc h.ip
  slot_step ip206c60 with [h.pos]
  · exact dst
  slot_step ip206c67 with [h.pos,bump_next]
  slot_step ip206c6a with [h.off]
  random_slot_jcc ip206c6d to 0x206c30 else 0x206c6f
  apply Cert.done
  refine ⟨⟨byteBranch_eq hi,?_,?_,?_⟩,?_⟩
  · simp
  · intro k hk keep
    have a : 13 ≠ k := fun e => keep (by simp [e])
    simp [a]
    exact h.keep k hk keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ hp lo up =>
      hp (by unfold Window; omega)
  · simp [h.off]

theorem clearWord (hi : i < 16) (h : Clear x i y) : Cert 4 y (Clear x (i+1)) := by
  have pc : y.pc = 0x206cd0 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123ff10 : Addr) + bump (4*i) + 0xffffffffffffff90#64 =
      0x123fea0 + bump (4*i) := atDisp _ _ _
  have num := outputNumber hi
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by slot_guard [bump]
  apply Cert.atPc pc
  slot_step ip206cd0 with [storeDword,Direct.RandomRun.storeDword]
  · rw [h.index,h.bp,shiftTwo,a]; exact dst
  slot_step ip206cd8 with [h.index,bump_next]
  random_slot_short ip206cdb
  random_slot_jcc ip206cdf to 0x206cd0 else 0x206ce1
  apply Cert.done
  simp only [h.bp,shiftTwo,a]
  refine ⟨?_,?_,?_,?_,?_,clearExtend hi h,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206cd0 0x206ce1
  · simp
  · simp [h.bp]
  · simp [h.user]
  · intro j hj keep
    have ne : 0 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ out lo up =>
      out (by unfold Window; omega)

theorem keyCycle (stack : Inside Workspace s 64) (sep : 0x629968 ≤ s.toNat)
    (hi : i < 8) (h : KeyLoop x s i y) : Cert 5 y (KeyLoop x s (i+1)) := by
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
  have dest : Inside Workspace (Rng.dst i) 4 := by
    unfold Inside Rng.dst
    rw [addr_nat (by omega)]
    exact ⟨by omega, by omega, fun _ lo up => .inl ⟨by omega,by omega⟩⟩
  apply Cert.atPc pc
  random_slot_short ip206ca0
  · rw [h.bp,h.index,keyAddress]; exact fetch
  slot_step ip206ca4 with []
  · rw [h.index,target]; exact dest
  random_slot_short ip206caa
  random_slot_short ip206cae
  random_slot_jcc ip206cb2 to 0x206ca0 else 0x206cb4
  apply Cert.done
  rw [h.index,h.bp,keyAddress,target,Rng.incr]
  have grow := keyGrow h hi read
  refine ⟨keyPc_eq (i := i+1) (by omega),?_,?_,?_,grow.1,grow.2⟩
  · simp
  · simp [h.bp]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
    exact h.regs j hj (by simpa using keep)

theorem keyReset (h : KeyLoop x s 8 y) : Cert 1 y (Rekeyed x s) := by
  have pc : y.pc = 0x206cb4 := h.pc
  apply Cert.atPc pc
  refine Cert.storeRip ip206cb4 0x629960 0x206cbf 0 (by decide +kernel) (by decide)
    (by decide +kernel) rfl ?_ ?_
  · slot_guard []
  apply Cert.done
  refine ⟨rfl,h.regs,?_,WordAt.write _ _ _,?_⟩
  · apply Bytes.frame h.data (Rng.reset_frame _) (by decide)
    intro p hp
    unfold Window at *
    omega
  · refine (h.frame.mono ?_).trans ((Rng.reset_frame _).mono ?_)
    · intro p hp; unfold Rng.OutsideState Rng.Outside Window at *; omega
    · intro p hp; unfold Rng.OutsideState Window at *; omega

slot_rule RandomRun.writeByte
slot_rule RandomRun.continueByte
slot_rule RandomRun.stopByte
slot_rule RandomRun.lastByte
slot_rule RandomRun.blockTest
slot_rule RandomRun.extractBlock
slot_rule RandomRun.clearBlock
slot_rule RandomRun.rekey

theorem scrub (bp : x.regs[5] = 0x123ff10) (h : AfterBlock x 0x206c96 ctr y) :
    Cert 110 y (Scrubbed x y.ram) := by
  have base := h.bp.trans bp
  refine (rekey (s := 0x123fea0) h.pc base (by slot_guard []) (by decide)).bind
    (m := 67) fun t ht => ?_
  apply (clearBlock ht.pc ((ht.regs 5 (by decide) (by decide)).trans base)).weaken
  intro u hu
  have keep (j : Nat) (hj : j < 32) (h1 : j ∉ [0,1]) (h2 : j ∉ [0,6]) :
      u.regs[j] = y.regs[j] := (hu.regs j hj h2).trans (ht.regs j hj h1)
  refine ⟨hu.pc,(keep 4 (by decide) (by decide) (by decide)).trans h.sp,
    (keep 3 (by decide) (by decide) (by decide)).trans h.bx,
    (keep 15 (by decide) (by decide) (by decide)).trans h.r15,?_,?_,?_,hu.zeros,?_⟩
  · rw [hu.user,ht.frame.load,h.frame.load]
    · refine ⟨by decide,by decide,?_⟩
      intro p lo up
      change 0x123fee0 ≤ p.toNat at lo
      change p.toNat < 0x123fee8 at up
      unfold outsideCall outsideScratch Window
      omega
    · refine ⟨by decide,by decide,?_⟩
      intro p lo up
      change 0x123fee0 ≤ p.toNat at lo
      change p.toNat < 0x123fee8 at up
      unfold Rng.OutsideState Window
      omega
  · rw [hu.frame.load,ht.counter.read]
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    change 0x629960 ≤ p.toNat at lo
    change p.toNat < 0x629968 at up
    unfold outsideOutput Window
    omega
  · apply Bytes.frame ht.data hu.frame (by decide)
    intro p hp
    unfold outsideOutput Window at *
    omega
  · refine (h.frame.mono ?_).trans
      ((ht.frame.mono fun _ f => f.2).trans (hu.frame.mono ?_))
    · intro p hp
      refine ⟨hp.1,?_⟩
      have st := hp.2
      unfold Rng.OutsideState Window at *
      omega
    · intro p hp
      have scratch := hp.1
      unfold outsideScratch outsideOutput Window at *
      omega

end Kernel.Proofs.Direct.SlotModel.RandomRun
