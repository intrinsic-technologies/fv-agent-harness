import Kernel.Proofs.SysTransitionAccessStack
import Kernel.Proofs.SlotStackBulk
import Kernel.Proofs.FsSyscallPipe2Sites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {i : Fin 16} {m : Ram} {x y z : View}

structure AtAccess (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x202cf5
  sp : x.regs[4] = 0x123fed0
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  len : x.regs[2] = 8
  write : x.regs[1] = 1
  data : Direct.UserMap.LayoutWords x.ram

noncomputable def access (i : Fin 16) (m : Ram) (x : View) : Addr :=
  Direct.UserCopy.Access.result m true i x.regs[6] 8

structure Tested (i : Fin 16) (m : Ram) (x y : View) : Prop where
  pc : y.pc = if access i m x = 0 then 0x202d18 else 0x202d09
  sp : y.regs[4] = 0x123fed0
  ax : y.regs[0] = 0xfffffffffffffff2
  regs : KeepsRegs [0,1,2,4,6,7,8,9] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123fec0 16 p) x.ram y.ram

def called (x : View) : View :=
  ⟨0x205890,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) (0x202cfa : Addr)⟩

theorem called_sp (h : AtAccess i x) : x.sp - 8 = 0x123fec8 := by
  simp [View.sp,View.reg,h.sp]

theorem called_frame (h : AtAccess i x) :
    Frame (fun p => ¬ Window 0x123fec8 8 p) x.ram (called x).ram := by
  unfold called
  rw [called_sp h]
  apply Direct.BootPT.store_frame
  refine ⟨by decide,fun p hp => ?_⟩
  unfold Window at hp
  simp only [BitVec.reduceToNat]
  omega

theorem called_reg (j : Nat) (hj : j < 32) (ne : j ≠ 4) : (called x).regs[j] = x.regs[j] := by
  simp [called,View.put,Ne.symm ne]

theorem called_request (h : AtAccess i x) (pages : Frame (SlotInit.pages i) m x.ram) :
    SlotModel.UserCopy.Access.Request m true i x.regs[6] 8 0x123fec0 0x202cfa (called x) := by
  have fr := called_frame h
  refine ⟨⟨rfl,?_,?_,?_,by decide⟩,?_,(called_reg 6 (by decide) (by decide)),?_,?_,?_,?_,
    by decide,by decide⟩
  · simp [called,View.put,View.sp,View.reg,h.sp]
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · show memLoad (memStore x.ram (x.sp-8) (0x202cfa : Addr)) (0x123fec0+8) 64 = 0x202cfa
    have e8 : (0x123fec0 : Addr) + 8 = 0x123fec8 := by decide
    rw [called_sp h,e8]
    exact word64_at _ _ _
  · rw [called_reg 7 (by decide) (by decide)]
    exact h.proc
  · rw [called_reg 2 (by decide) (by decide)]
    exact h.len
  · simp [Direct.UserCopy.Leaf.mode,called_reg 1 (by decide) (by decide),h.write]
  · refine h.data.frame (fr.mono ?_)
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Window
    omega
  · refine pages.trans (fr.mono ?_)
    intro p hp
    have lo := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega

theorem accessK (h : AtAccess i x) (pages : Frame (SlotInit.pages i) m x.ram) :
    ∃ n, SCert n x (Tested i m x) := by
  obtain ⟨n,run⟩ := Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Access.uaccess_frame
    m true i x.regs[6] 8
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  have fr := called_frame h
  refine ⟨(n+4)+1,?_⟩
  refine Rules.callAt ip202cf5 0x205890 0x202cfa (by decide) rfl (by decide) h.pc ?_ ?_ ?_ ?_
  · rw [called_sp h]
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · rw [called_sp h]; decide
  · rw [called_sp h]; decide
  refine (run (called_request h pages)).bind fun z post => ?_
  have pc := post.pc
  apply SCert.atPc pc
  s_step ip202cfa with []
  s_step ip202cfd with []
  s_step ip202d04 with []
  s_jcc ip202d07 to 0x202d18 else 0x202d09
  apply SCert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [test,post.value,access] <;> congr
  · simp [post.sp]
  · simp
  · intro j hj keep
    have kz := post.regs j hj keep
    simp at keep
    have ne4 : j ≠ 4 := keep.2.2.2.1
    have kx : z.regs[j] = x.regs[j] := by
      first
        | exact kz.trans (called_reg j hj ne4)
        | exact kz.symm.trans (called_reg j hj ne4)
    simp [Ne.symm keep.1,Ne.symm keep.2.1]
    first | exact kx | exact kx.symm
  · refine (fr.mono ?_).trans (post.frame.mono ?_)
    · intro p hp
      unfold Window at hp ⊢
      omega
    · intro p hp
      unfold Window at hp ⊢
      simp only [BitVec.reduceToNat]
      omega

theorem epilogueK {u : View} (pc : y.pc = 0x202d09) (sp : y.regs[4] = 0x123fed0)
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u y.ram) :
    SCert 8 y (fun z => ∃ v, KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram ∧
      Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  have sites : Direct.UserCopy.PopSites 0x202d0d := by constructor <;> decide +kernel
  have stack : Inside SlotModel.Workspace 0x123fee8 56 := by
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  have first : SCert 1 y (fun v => v.pc = 0x202d0d ∧ v.regs[4] = 0x123fee8 ∧
      KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram) := by
    apply SCert.atPc pc
    s_step ip202d09 with [sp]
    apply SCert.done
    refine ⟨rfl,?_,?_,rfl⟩
    · simp
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep]
  refine first.bind (m := 7) fun v ⟨vpc,vsp,keep,ram⟩ => ?_
  refine (Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.restoreAt sites vpc vsp stack
    (by decide) (by rw [ram]; exact words)).weaken fun z r => ⟨v,keep,ram,r⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
