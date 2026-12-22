import Kernel.Proofs.RoleLoaderCommit
import Kernel.Proofs.PrepCopyBus

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Scratch (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat + 40 ≤ 0x123fff8

def OutsideReset (s : Addr) (i : Fin 16) (p : Addr) :=
  ¬ Window s.toNat 16 p ∧ ¬ ContextRegion i p

structure ResetCall (s : Addr) (i : Fin 16) (entry sp : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206e60
  stack : y.regs[4] = s+8
  dst : y.regs[7] = proc i
  src : y.regs[6] = 0x20c040
  len : y.regs[2] = bump 512
  regs : KeepsRegs [0,2,4,6,7] x.regs y.regs
  mem : y.ram = memStore (reset x.ram i entry sp) (s+8) 0x20181a#64

variable {s entry sp : Addr} {i : Fin 16} {x y z : View} {m : Ram}

theorem Scratch.safe (h : Scratch s) : Inside Workspace s 40 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Scratch.pair (h : Scratch s) : Inside Workspace s 16 :=
  ⟨by have := h.safe.1; omega,h.safe.2.1,fun p lo hi => h.safe.2.2 p lo (by omega)⟩

theorem Scratch.read (h : Scratch s) (m : Ram) (i : Fin 16) (entry : Addr) :
    memLoad (memStore m (proc i + 0x288#64) entry) (s+32#64) 64 =
      memLoad m (s+32#64) 64 := by
  have := proc_nat i
  obtain ⟨lo,hi⟩ := h
  apply read_past
  unfold Separate
  rw [show (proc i + 0x288#64).toNat = (proc i).toNat + 648 from addr_sum _ 648 (by omega),
    show (s+32#64).toNat = s.toNat + 32 from addr_sum _ 32 (by omega)]
  omega

theorem reset_stores (pc : x.pc = 0x2017ca) (bx : x.regs[3] = proc i)
    (ip : x.regs[14] = entry) (stack : Scratch s)
    (push : x.regs[4] - 8#64 = s+8#64)
    (arg : x.regs[5] + 0xffffffffffffffd0#64 = s+32#64)
    (read : memLoad x.ram (s+32#64) 64 = sp) :
    Cert 11 x (ResetCall s i entry sp x) := by
  have area := proc_inside i
  apply Cert.atPc pc
  wide_step ip2017ca
  · rw [bx]; exact area.sub 648 8 (by decide)
  rw [bx,ip]
  wide_step ip2017d1
  · rw [arg]; exact (stack.safe.sub 32 8 (by decide)).mono fun _ => .inl
  rw [arg,stack.read,read]
  wide_step ip2017d5
  · rw [bx]; exact area.sub 672 8 (by decide)
  direct_step ip2017dc
  · rw [bx]; exact area.sub 656 8 (by decide)
  direct_step ip2017e7
  · rw [bx]; exact area.sub 680 8 (by decide)
  direct_step ip2017f2
  · rw [bx]; exact area.sub 664 8 (by decide)
  direct_step ip2017fd
  · rw [bx]; exact area.sub 736 8 (by decide)
  direct_step ip201808
  direct_step ip20180d
  direct_step ip201812
  direct_call ip201815 to 0x206e60 return 0x20181a
  · rw [push]; exact stack.pair.sub 8 8 (by decide)
  rw [push,bx]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp [bump],?_,?_⟩
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  · simp [reset,cell,tf,BitVec.add_assoc]

theorem reset_frame (m : Ram) (i : Fin 16) (entry sp : Addr) :
    Frame (fun p => ¬ SavedRegion i p) m (reset m i entry sp) := by
  have step {t : Ram} {k : Nat} (v : Addr) (hk : k < 22 ∨ k = 27 ∨ k = 28)
      (prior : Frame (fun p => ¬ SavedRegion i p) m t) :
      Frame (fun p => ¬ SavedRegion i p) m (memStore t (cell i k) v) := by
    have area := cell_inside i hk
    refine Frame.afterWrite _ _ _ prior (by have := area.1; omega) ?_
    exact fun p hp lo hi => hp (area.2.2 p lo hi)
  unfold reset
  iterate 6 refine step _ (by decide) ?_
  exact Frame.refl _

theorem ResetCall.frame (h : ResetCall s i entry sp x y) (stack : Scratch s) :
    Frame (OutsideReset s i) x.ram y.ram := by
  rw [h.mem]
  have hi := stack.hi
  have off : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  refine Frame.afterWrite _ _ _ ((reset_frame _ _ _ _).mono ?_) (by omega) ?_
  · exact fun _ hp saved => hp.2 (.inl saved)
  · intro p hp lo up
    exact hp.1 (by unfold Window; omega)

theorem ResetCall.saved (h : ResetCall s i entry sp x y) (stack : Scratch s)
    (clear : Bytes x.ram (tf i).toNat 176 (fun _ => 0))
    (root : memLoad x.ram (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i) :
    Saved y.ram i entry sp := by
  rw [h.mem]
  have := proc_nat i
  obtain ⟨lo,hi⟩ := stack
  have off : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  apply (reset_saved entry sp clear root).frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp low up
  unfold SavedRegion Window at hp
  omega

theorem OutsideReset.rom (stack : Scratch s) (i : Fin 16) {p : Addr} (hp : imm p) :
    OutsideReset s i p := by
  have := proc_nat i
  have := stack.lo
  unfold imm inRO inText at hp
  unfold OutsideReset ContextRegion SavedRegion Window
  omega

theorem fx_caller (stack : Scratch s)
    (pc : y.pc = 0x206e60) (rsp : y.regs[4] = s+8)
    (dst : y.regs[7] = proc i) (src : y.regs[6] = 0x20c040) (len : y.regs[2] = bump 512)
    {ret : Addr} (target : ret.toNat < 2^30) (fetch : memLoad y.ram (s+8) 64 = ret) :
    PrepCopy.Bus.Caller s ret (proc i) 0x20c040 512 y := by
  have := proc_nat i
  have area := proc_inside i
  refine ⟨pc,rsp,dst,src,len,stack.pair,target,fetch,fun _ => ?_,
    fun _ => ⟨by omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩,?_,?_,?_⟩
  · direct_bounds
  all_goals
    obtain ⟨lo,hi⟩ := stack
    intro _
    unfold Separate
    try simp only [BitVec.reduceToNat]
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem fx_copied {ret : Addr} (code : Immutable y.ram)
    (copied : PrepCopy.Bus.Post s ret (proc i) 0x20c040 512 y z) :
    Fx z.ram (proc i) := by
  have same {a b : Option UInt8} {v : UInt8} (h : a = some (b.getD 0))
      (g : b = some v) : a = some v := by rw [h,g]; rfl
  intro j hj
  exact same (copied.copied j hj) (canonical_fx code j hj)

structure ResetPost (s : Addr) (i : Fin 16) (entry sp : Addr) (x z : View) : Prop where
  pc : z.pc = 0x20181a
  stack : z.regs[4] = s+16
  regs : KeepsRegs [0,1,2,4,6,7] x.regs z.regs
  saved : Saved z.ram i entry sp
  fx : Fx z.ram (proc i)
  frame : Frame (OutsideReset s i) x.ram z.ram

end Kernel.Proofs.Direct.RoleLoader
