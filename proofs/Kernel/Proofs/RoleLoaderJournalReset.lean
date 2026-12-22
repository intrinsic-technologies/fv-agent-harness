import Kernel.Proofs.RoleLoaderJournalCopy
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y z a : View} {r : Role} {entry sp endVa s : Addr}

theorem reset_stores (pc : x.pc = 0x2017ca) (bx : x.regs[3] = proc i)
    (ip : x.regs[14] = entry) (stack : Scratch s)
    (push : x.regs[4] - 8#64 = s+8#64)
    (arg : x.regs[5] + 0xffffffffffffffd0#64 = s+32#64)
    (read : memLoad x.ram (s+32#64) 64 = sp) :
    GuardCert 11 x (ResetCall s i entry sp x) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip2017ca rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  · rw [bx]; exact (proc_inside i).sub 648 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 648 8 (by decide) (by decide)).store _
  rw [bx,ip]
  journal_wide_step ip2017d1 with []
  · rw [arg]; exact (stack.safe.sub 32 8 (by decide)).mono fun _ => .inl
  rw [arg,stack.read,read]
  refine GuardCert.issue ip2017d5 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  · rw [bx]; exact (proc_inside i).sub 672 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 672 8 (by decide) (by decide)).store _
  refine GuardCert.issue ip2017dc rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [bx]; exact (proc_inside i).sub 656 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 656 8 (by decide) (by decide)).store _
  refine GuardCert.issue ip2017e7 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [bx]; exact (proc_inside i).sub 680 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 680 8 (by decide) (by decide)).store _
  refine GuardCert.issue ip2017f2 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [bx]; exact (proc_inside i).sub 664 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 664 8 (by decide) (by decide)).store _
  refine GuardCert.issue ip2017fd rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [bx]; exact (proc_inside i).sub 736 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 736 8 (by decide) (by decide)).store _
  journal_direct_step ip201808 with []
  journal_direct_step ip20180d with []
  journal_direct_step ip201812 with []
  refine GuardCert.call ip201815 0x206e60 0x20181a (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; exact stack.pair.sub 8 8 (by decide)
  · have lo := stack.lo
    have hi := stack.hi
    have high : 0x62a9dc ≤ (x.regs[4]-8#64).toNat := by
      rw [push,show (s+8#64).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
      omega
    simpa using high
  rw [push,bx]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp [bump],?_,?_⟩
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  · simp [reset,cell,tf,BitVec.add_assoc]

theorem reset_copy [Kernel.Proofs.NetworkConfig] (call : ResetCall s i entry sp x y) (stack : Scratch s)
    (code : Immutable x.ram) (clear : Bytes x.ram (tf i).toNat 176 (fun _ => 0))
    (root : memLoad x.ram (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i) :
    GuardCert (PrepCopy.Bus.cost 512) y (ResetPost s i entry sp x) := by
  have f := call.frame stack
  have rom := code.frame (f.mono fun _ hp => OutsideReset.rom stack i hp)
  have fetch : memLoad y.ram (s+8) 64 = 0x20181a := by rw [call.mem,word64_at]; rfl
  have c := fx_caller stack call.pc call.stack call.dst call.src call.len (by decide) fetch
  apply (fx_copy c stack).weaken
  intro z copy
  refine ⟨copy.pc,copy.sp,?_,(call.saved stack clear root).frame ?_,fx_copied rom copy,
    f.trans (copy.frame.mono ?_)⟩
  · refine (call.regs.mono ?_).trans (copy.regs.mono ?_)
    all_goals intro j hj; simp at hj ⊢; omega
  · apply copy.frame.mono
    intro p hp
    have := proc_nat i
    have := stack.lo
    unfold SavedRegion Window at hp
    unfold PrepCopy.outside Window
    omega
  · intro p hp
    refine ⟨fun g => hp.2 (.inr (.inl g)),fun g => hp.1 ?_⟩
    unfold Window at g ⊢
    omega

theorem break_stores (pc : x.pc = 0x20185a) (bx : x.regs[3] = proc i)
    (info : Inside Inputs (x.regs[15]+8) 8)
    (read : memLoad x.ram (x.regs[15]+8) 64 = endVa)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000) :
    GuardCert 3 x (Written i endVa x) := by
  have rd : memLoad x.ram (x.regs[15]+8#64) 64 = endVa := read
  apply GuardCert.atPc pc
  journal_wide_step ip20185a with []
  · exact info
  rw [rd]
  refine GuardCert.issue ip20185e rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  · rw [bx]; exact (proc_inside i).sub 744 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 744 8 (by decide) (by decide)).store _
  refine GuardCert.issue ip201865 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  · rw [bx]; exact (proc_inside i).sub 752 8 (by decide)
  · rw [bx]; exact ((proc_off i).sub 752 8 (by decide) (by decide)).store _
  rw [bx]
  apply GuardCert.done
  refine ⟨rfl,by simp,?_,rfl,rfl,setBreak_bounds x.ram i lo hi⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

end Kernel.Proofs.Direct.RoleLoader.Journal
