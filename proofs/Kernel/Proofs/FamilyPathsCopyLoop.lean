import Kernel.Proofs.FamilyPathsCopyByte
import Kernel.Proofs.UserCopyPrivate

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Running Located Written Post pa byte lookupCost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret : Addr} {x : View} {j : Nat}

theorem Caller.enterK (h : SlotModel.UserCopy.Str.Caller i s ret x) (ne : x.regs[1] ≠ 0)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 64 ≤ 0x1240000) :
    SCert (12+8) x (Running i s ret x 0) := by
  refine (startK h.pc h.sp h.area lo hi).bind ?_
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

theorem Located.copyTame {y : View} (h : Located i s ret x j y)
    (c : SlotModel.UserCopy.Str.Caller i s ret x)
    (lt : j < x.regs[1].toNat) (ne : pa i x j ≠ 0) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q) (away : ¬ K (x.regs[6] + bump j)) :
    HighCert.ATrackT C K D J (9+8) y (Written i s ret x j) := by
  have area := Kernel.Spec.PageTable.userByteAddress_in_slot (h.address c.toBounds lt ne)
  have back := c.backed.frame (h.toPrefix.slot c.toBounds)
  have rd := h.read c.toBounds lt ne
  refine (readTame h.toLive h.pc h.result area back
    (fun hc => Direct.UserCopy.Bulk.slot_private (slot hc) area) kfree).bind ?_
  intro z load
  refine (storeTame load.pc load.toLive (load.byte.trans rd.2.2) c.area (by rw [load.mem,h.ptr])
    (c.output.sub j 1 lt) away).weaken ?_
  intro w r
  refine ⟨?_,⟨z,r⟩,h.nonzero⟩
  rw [r.mem,load.mem]
  exact h.toState.store c.toBounds lt ne

theorem tameLoop (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) (fuel : Nat)
    (lt : j < x.regs[1].toNat) (bound : x.regs[1].toNat ≤ j+fuel) :
    ∃ n, ∀ {y}, Running i s ret x j y → HighCert.ATrackT C K D J n y (Post i s ret x) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    by_cases miss : pa i x j = 0
    · refine ⟨lookupCost i x j + (7+8),?_⟩
      intro y h
      exact HighCert.ATrackT.ofStack
        ((UserCopy.Str.Running.locate h c).bind fun _ t => UserCopy.Str.Located.miss t c lt miss)
        kfree
    by_cases nul : byte i x j = 0
    · refine ⟨lookupCost i x j + ((9+8)+(2+8)),?_⟩
      intro y h
      refine (HighCert.ATrackT.ofStack (UserCopy.Str.Running.locate h c) kfree).bind ?_
      intro z t
      exact (Located.copyTame t c lt miss slot kfree (away j lt)).bind fun _ w =>
        HighCert.ATrackT.ofStack (UserCopy.Str.Written.nul w c lt nul) kfree
    by_cases last : j+1 = x.regs[1].toNat
    · refine ⟨lookupCost i x j + ((9+8)+(3+(2+8))),?_⟩
      intro y h
      refine (HighCert.ATrackT.ofStack (UserCopy.Str.Running.locate h c) kfree).bind ?_
      intro z t
      exact (Located.copyTame t c lt miss slot kfree (away j lt)).bind fun _ w =>
        HighCert.ATrackT.ofStack (UserCopy.Str.Written.full w c nul last) kfree
    have more : j+1 < x.regs[1].toNat := by omega
    obtain ⟨n,run⟩ := ih more (by omega)
    refine ⟨lookupCost i x j + ((9+8)+(3+n)),?_⟩
    intro y h
    refine (HighCert.ATrackT.ofStack (UserCopy.Str.Running.locate h c) kfree).bind ?_
    intro z t
    refine (Located.copyTame t c lt miss slot kfree (away j lt)).bind ?_
    intro w a
    exact (HighCert.ATrackT.ofStack (UserCopy.Str.Written.more a nul more) kfree).bind
      fun _ next => run next

theorem entryTame {x : View} {s : Addr} (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184)
    (st : FsRun.Resolve.Stack s) (kfree : ∀ q, K q → ¬ KStack q) :
    HighCert.ATrackT C K D J 17 x (FsRun.Resolve.Called x s) :=
  HighCert.ATrackT.ofStack (Local.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.enter pc sp st) kfree

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
