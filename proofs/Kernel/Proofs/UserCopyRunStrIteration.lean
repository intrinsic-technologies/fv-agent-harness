import Kernel.Proofs.UserCopyRunStrState

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Located (i : Fin 16) (s ret : Addr) (x : View) (j : Nat) (y : View) : Prop extends
    Live i s (bump j) x y, State i s ret x j y.ram where
  pc : y.pc = 0x205dfc
  result : y.regs[0] = pa i x j
  nonzero : Nonzero i x j

structure Written (i : Fin 16) (s ret : Addr) (x : View) (j : Nat) (y : View) : Prop extends
    State i s ret x (j+1) y.ram where
  stored : ∃ z, Stored i s (bump j) (byte i x j).toBitVec x z y
  nonzero : Nonzero i x j

def lookupCost (i : Fin 16) (x : View) (j : Nat) :=
  3 + UserMap.translateCost x.ram i (x.regs[2]+bump j)

variable {i : Fin 16} {s ret : Addr} {x y : View} {j : Nat}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Running.locate (h : Running i s ret x j y) (c : Caller i s ret x) :
    Cert (lookupCost i x j) y (Located i s ret x j) := by
  refine (translate h.pc h.toLive (h.data c.toBounds) (h.pages c.toBounds)).weaken ?_
  intro z r
  exact ⟨r.toLive,h.toState.called c.toBounds r.frame,r.pc,r.result,h.nonzero⟩

theorem Located.miss (h : Located i s ret x j y) (c : Caller i s ret x)
    (lt : j < x.regs[1].toNat) (zero : pa i x j = 0) : Cert (7+8) y (Post i s ret x) :=
  (fault h.pc h.sp (h.result.trans zero)).bind fun _ r =>
    c.returned h.toState r (.miss j lt h.nonzero zero)

theorem Located.copy (h : Located i s ret x j y) (c : Caller i s ret x)
    (lt : j < x.regs[1].toNat) (ne : pa i x j ≠ 0) :
    HighCert.Track D J (9+8) y (Written i s ret x j) := by
  have area := userByteAddress_in_slot (h.address c.toBounds lt ne)
  have back := c.backed.frame (h.toPrefix.slot c.toBounds)
  have rd := h.read c.toBounds lt ne
  refine (read_track h.toLive h.pc h.result area back).bind ?_
  intro z load
  refine HighCert.Track.ofDirect ((store load.pc load.toLive (load.byte.trans rd.2.2)
    c.area (by rw [load.mem,h.ptr]) (c.output.sub j 1 lt)).weaken ?_)
  intro w r
  refine ⟨?_,⟨z,r⟩,h.nonzero⟩
  rw [r.mem,load.mem]
  exact h.toState.store c.toBounds lt ne

theorem Written.nul (h : Written i s ret x j y) (c : Caller i s ret x)
    (lt : j < x.regs[1].toNat) (zero : byte i x j = 0) :
    Cert (2+8) y (Post i s ret x) := by
  obtain ⟨_,r⟩ := h.stored
  rw [zero] at r
  exact (Str.nul r).bind fun _ a => c.returned h.toState a (.nul j lt h.nonzero zero)

theorem Written.advance (h : Written i s ret x j y) (nz : byte i x j ≠ 0) :
    Cert 3 y (fun z =>
      z.pc = (if j+1 = x.regs[1].toNat then 0x205e58 else 0x205df0) ∧
      Live i s (bump (j+1)) x z ∧ State i s ret x (j+1) z.ram ∧ Nonzero i x (j+1)) := by
  obtain ⟨_,r⟩ := h.stored
  have diff : (byte i x j).toBitVec ≠ 0 := fun eq => nz (congrArg UInt8.ofBitVec eq)
  have eq : bump j+1 = bump (j+1) := bump_next j
  have same : x.regs[1] = bump (j+1) ↔ j+1 = x.regs[1].toNat := by
    have fit := Nat.lt_of_le_of_lt h.le x.regs[1].isLt
    have size : (bump (j+1)).toNat = j+1 := Nat.mod_eq_of_lt fit
    exact ⟨fun a => ((congrArg BitVec.toNat a).trans size).symm,
      fun a => BitVec.eq_of_toNat_eq (a.symm.trans size.symm)⟩
  refine (Str.advance (r.pc.trans (ite_eq_right diff)) r.toLive).weaken ?_
  rintro z ⟨pc,live,mem⟩
  rw [eq] at pc live
  simp only [same] at pc
  exact ⟨pc,live,mem.symm ▸ h.toState,h.nonzero.next nz⟩

theorem Written.full (h : Written i s ret x j y) (c : Caller i s ret x)
    (nz : byte i x j ≠ 0) (last : j+1 = x.regs[1].toNat) :
    Cert (3+(2+8)) y (Post i s ret x) := by
  refine (h.advance nz).bind ?_
  rintro z ⟨pc,live,state,nonzero⟩
  refine (exhausted (pc.trans (ite_eq_left last)) live.sp).bind ?_
  intro w ans
  rw [last] at state nonzero
  exact c.returned state ans (.full nonzero)

theorem Written.more (h : Written i s ret x j y)
    (nz : byte i x j ≠ 0) (more : j+1 < x.regs[1].toNat) :
    Cert 3 y (Running i s ret x (j+1)) := by
  refine (h.advance nz).weaken ?_
  rintro z ⟨pc,live,state,nonzero⟩
  exact ⟨live,state,pc.trans (ite_eq_right (Nat.ne_of_lt more)),nonzero⟩

end Kernel.Proofs.Direct.UserCopy.Str
