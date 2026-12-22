import Kernel.Proofs.UserCopyTrackBulk
import Kernel.Proofs.FamilyPathsStringSlot

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Running Post Outcome Leave)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {i : Fin 16} {s ret : Addr} {x : View}

theorem startRest (pc : x.pc = 0x205db0) (sp : x.regs[4] = s+56) (stack : Inside Workspace s 64)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 64 ≤ 0x1240000) (sample : Sample) :
    SCert 11 (UserCopy.afterPush x sample) (Direct.UserCopy.Str.Start s x) := by
  have sp' : x.regs[4] = (s+8)+48 := by simpa [BitVec.add_assoc] using sp
  have n8 : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  exact (UserCopy.saveRestKind .string pc sp' (stack.sub 8 56 (by decide)) (by omega) (by omega)
    sample).bind fun _ h => branchK stack lo hi h

theorem Caller.zeroRest (c : SlotModel.UserCopy.Str.Caller i s ret x)
    (empty : x.regs[1] = 0) (sample : Sample) :
    SCert (11+8) (UserCopy.afterPush x sample) (Post i s ret x) := by
  have lo := c.data.lo
  have hi := c.high
  have sub := c.toBounds.sub
  refine (startRest c.pc c.sp c.area (by omega) (by omega) sample).bind ?_
  intro y h
  have stop : Leave s 0xffffffffffffffea y y :=
    ⟨h.pc.trans (ite_eq_left empty),h.sp,h.result,rfl⟩
  have state : Direct.UserCopy.Str.State i s ret x 0 y.ram := by
    refine ⟨⟨Nat.zero_le _,?_,fun _ lt => by omega⟩,?_,?_⟩
    · rw [h.mem]
      refine (SlotModel.UserCopy.Str.frame c.area x).mono ?_
      intro p hp
      have off := hp.1
      unfold Direct.UserCopy.Str.scratch Window at off
      unfold Window
      omega
    · rw [h.mem,Direct.UserCopy.Str.localFrame,word64_at]
    · rw [h.mem]
      exact SlotModel.UserCopy.Str.words c.area c.fetch
  have full : Outcome i x x.regs[1].toNat 0xffffffffffffffea := by
    apply Outcome.full
    intro l lt
    simp [empty] at lt
  rw [empty] at full
  exact Caller.returned c state stop full

theorem Caller.enterRest (h : SlotModel.UserCopy.Str.Caller i s ret x) (ne : x.regs[1] ≠ 0)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 64 ≤ 0x1240000) (sample : Sample) :
    SCert (11+8) (UserCopy.afterPush x sample) (Running i s ret x 0) := by
  refine (startRest h.pc h.sp h.area lo hi sample).bind ?_
  intro y a
  refine (UserCopy.Str.begin_loop a ne h.proc).weaken ?_
  rintro z ⟨pc,live,mem⟩
  have sub := h.toBounds.sub
  have fr : Frame (Direct.UserCopy.Str.outside s x 0) x.ram z.ram := by
    rw [mem,a.mem]
    refine (SlotModel.UserCopy.Str.frame h.area x).mono ?_
    intro p hp
    have := hp.1
    unfold Direct.UserCopy.Str.scratch Window at this
    unfold Window
    omega
  refine ⟨live,⟨⟨Nat.zero_le _,fr,fun _ lt => by omega⟩,?_,?_⟩,pc,fun _ lt => by omega⟩
  · rw [mem,a.mem,Direct.UserCopy.Str.localFrame,word64_at]
  · rw [mem,a.mem]
    exact SlotModel.UserCopy.Str.words h.area h.fetch

tamex_read SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest
tamex_read SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
tamex_read SlotModel.StackCopy.UserCopy.Str.tameLoopP
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP

theorem push (c : SlotModel.UserCopy.Str.Caller i s ret x) :
    SCert 1 x (fun y => ∃ sample, y = UserCopy.afterPush x sample) := by
  have lo := c.data.lo
  have hi := c.high
  have sp : x.regs[4] = (s+8)+48 := by simpa [BitVec.add_assoc] using c.sp
  have n8 : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  exact UserCopy.pushK (Direct.UserCopy.saveSites .string) (entry_skip _) c.pc sp
    (c.area.sub 8 56 (by decide)) (by omega) (by omega)

theorem copyUX {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {i : Fin 16} {s ret : Addr} {x : View}
    (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) (mark : P x) :
    ∃ n, 0 < n ∧ HighCert.ATrackUX P w C K D J n x (Post i s ret x) := by
  have validSite : CopySite P x := ⟨by rw [c.pc]; decide,fun _ => mark⟩
  by_cases zero : x.regs[1] = 0
  · refine ⟨20,by decide,SCert.headUX (n := 19) (push c) kfree (by rw [c.pc]; decide) validSite ?_⟩
    rintro y ⟨sample,rfl⟩
    exact HighCert.ATrackUX.ofStack
      (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest c zero sample) kfree
  have lt : 0 < x.regs[1].toNat :=
    Nat.pos_of_ne_zero fun eq => zero (BitVec.eq_of_toNat_eq eq)
  have lo := c.data.lo
  have hi := c.high
  obtain ⟨n,run⟩ :=
    StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
      (P := P) (w := w) (j := 0) (D := D) (J := J) c slot kfree away
      x.regs[1].toNat lt (by omega)
  refine ⟨(19+n)+1,by omega,SCert.headUX (push c) kfree (by rw [c.pc]; decide) validSite ?_⟩
  rintro y ⟨sample,rfl⟩
  exact (HighCert.ATrackUX.ofStack
    (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
      c zero (by omega) (by omega) sample) kfree).bind fun _ h => run h

theorem copyUS {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {i : Fin 16} {s ret : Addr} {x : View}
    (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) (mark : P x) :
    ∃ n, 0 < n ∧ HighCert.ATrackUS P w C K D J n x (Post i s ret x) := by
  have validSite : CopySite P x := ⟨by rw [c.pc]; decide,fun _ => mark⟩
  by_cases zero : x.regs[1] = 0
  · refine ⟨20,by decide,SCert.headUS (n := 19) (push c) kfree (.inl (by rw [c.pc]; decide)) validSite ?_⟩
    rintro y ⟨sample,rfl⟩
    exact HighCert.ATrackUS.ofStack
      (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest c zero sample) kfree
  have lt : 0 < x.regs[1].toNat :=
    Nat.pos_of_ne_zero fun eq => zero (BitVec.eq_of_toNat_eq eq)
  have lo := c.data.lo
  have hi := c.high
  obtain ⟨n,run⟩ :=
    StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
      (P := P) (w := w) (j := 0) (D := D) (J := J) c slot kfree away
      x.regs[1].toNat lt (by omega)
  refine ⟨(19+n)+1,by omega,SCert.headUS (push c) kfree (.inl (by rw [c.pc]; decide)) validSite ?_⟩
  rintro y ⟨sample,rfl⟩
  exact (HighCert.ATrackUS.ofStack
    (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
      c zero (by omega) (by omega) sample) kfree).bind fun _ h => run h

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
