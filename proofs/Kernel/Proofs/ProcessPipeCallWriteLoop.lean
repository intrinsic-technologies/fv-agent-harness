import Kernel.Proofs.ProcessPipeCallWriteIssue
import Kernel.Proofs.PrepCopyPipe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition (WriteCode WriteAvoid WriteEffect storeOK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {e : PlatformEnv} {sig : SignalSchedule} {p : Fin 16} {n k : Nat} {x y : View}

theorem writeEntryRows (pos : 0 < n) (pc : x.pc = 0x202872) (pipe : x.regs[14] = delta p) :
    WriteCode w C K D J e sig p n x.ram 6 x (Writing p n x 0) := by
  apply WriteCode.atPc pc
  refine WriteCode.silent ip202872 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202872 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [pipe,count_delta]
  tame_regs [pipe,count_delta]
  refine WriteCode.silent ip202879 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202879 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs []
    exact (count_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs []
  refine WriteCode.silent ip20287b rfl ?_
    (SlotModel.StackCopy.tame_auto ip20287b rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,pipe,head_delta]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,pipe,head_delta]
  refine WriteCode.silent ip202882 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202882 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,low32]
  tame_regs [PrepMap.add32,low32]
  refine WriteCode.silent ip202884 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202884 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine WriteCode.silent ip202886 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202886 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  apply SlotModel.SysTransition.TrapCodeU.done
  refine ⟨?_,?_,?_,?_,?_,?_,Transfer.start⟩
  · simp [next,Ne.symm (Nat.ne_of_gt pos)]
  · simp
  · simp [count]
  · simp [head,count]
  · simp [bump]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,_,_⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

theorem writeStepRows (avoid : WriteAvoid K p) (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (pipe : x.regs[14] = delta p) (lt : k < n) (h : Writing p n x k y) :
    WriteCode w C K D J e sig p n x.ram 7 y (Writing p n x (k+1)) := by
  have pc : y.pc = 0x202890 := h.pc.trans (by simp [next, Nat.ne_of_lt lt])
  have r14 := (h.regs 14 (by decide) (by decide)).trans pipe
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  have hi : k < 4096 := Nat.lt_of_lt_of_le lt size
  apply WriteCode.atPc pc
  refine WriteCode.silent ip202890 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202890 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [h.si,scratch_ea]
    exact (buf_inside hi).mono fun _ => SlotModel.Workspace.input
  tame_regs [h.si,scratch_ea]
  refine WriteCode.silent ip202897 rfl ?_
    (SlotModel.StackCopy.tame_auto ip202897 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [PrepMap.lea32X,leaSpec,h.dx,h.si]
  tame_regs [PrepMap.lea32X,leaSpec,h.dx,h.si]
  refine WriteCode.silent ip20289b rfl ?_
    (SlotModel.StackCopy.tame_auto ip20289b rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [IngressFilter.andImm32X,and_value,low32]
  tame_regs [IngressFilter.andImm32X,and_value,low32]
  refine WriteCode.issue ip2028a2 rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028a2 rfl SlotModel.StackCopy.mxField_rfl) (by decide) ?_
    (fun step => WriteEffect.cell step lt h.mem ?_) (fun _ => ?_)
  · tame_regs [r14]
    rw [ring_address]
    exact ring_inside p (head x.ram p + count x.ram p) k
  · intro sample
    tame_regs [r14]
    rw [ring_address]
    exact storeOK fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using avoid.ring (head x.ram p + count x.ram p) k
  · intro sample
    tame_regs [r14]
    rw [ring_address]
    all_goals rfl
  tame_regs [r14]
  rw [ring_address]
  refine WriteCode.silent ip2028aa rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028aa rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [h.si,bump_next]
  tame_regs [h.si,bump_next]
  refine WriteCode.silent ip2028ad rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028ad rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [rbx,bump_next]
  tame_regs [rbx,bump_next]
  refine WriteCode.branch ip2028b0 (SlotModel.StackCopy.tame_auto ip2028b0 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) 0x202890 0x2028b2 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply SlotModel.SysTransition.TrapCodeU.done
  refine ⟨?_,?_,?_,?_,?_,?_,WriteBytes.step h.mem hi⟩
  · exact forward_branch _ _ lt (by omega)
  · simp [h.ax]
  · simp [h.cx]
  · simp [h.dx]
  · simp
  · intro j hj keep
    have rs : 6 ≠ j := fun e => keep (by simp [e])
    have rd : 7 ≠ j := fun e => keep (by simp [e])
    have r8 : 8 ≠ j := fun e => keep (by simp [e])
    simp [rs,rd,r8]
    exact h.regs j hj keep

theorem writeFinishRows (avoid : WriteAvoid K p) (len : x.regs[3] = bump n) (h : Writing p n x n y) :
    WriteCode w C K D J e sig p n x.ram 3 y (WritePost p n x) := by
  have pc : y.pc = 0x2028b2 := h.pc.trans (by simp [next])
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  apply WriteCode.atPc pc
  refine WriteCode.silent ip2028b2 rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028b2 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,h.cx,rbx,low32,narrow]
  tame_regs [PrepMap.add32,h.cx,rbx,low32,narrow]
  refine WriteCode.issue ip2028b4 rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028b4 rfl SlotModel.StackCopy.mxField_rfl) (by decide) ?_
    (fun step => WriteEffect.publish step h.mem ?_ ?_) (fun _ => ?_)
  · tame_regs [h.ax,low32]
    exact count_inside p
  · intro sample
    tame_regs [h.ax,low32]
    exact storeOK fun j hj => avoid.count j hj
  · tame_regs [h.ax]
  · intro sample
    tame_regs [h.ax,low32,writeRam]
  tame_regs [h.ax,low32]
  refine WriteCode.silent ip2028b6 rfl ?_
    (SlotModel.StackCopy.tame_auto ip2028b6 rfl SlotModel.StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => rfl) (fun _ => ?_)
  · tame_regs [rbx]
  tame_regs [rbx]
  apply SlotModel.SysTransition.TrapCodeU.done
  refine ⟨rfl,?_,?_,h.mem.frame,h.mem.preserve,h.mem.copied,
    fun q hq => memStore_isSome _ _ _ _ (Transfer.present h.mem q hq),?_⟩
  · simp
  · intro j hj keep
    have ra : 0 ≠ j := fun e => keep (by simp [e])
    have rc : 1 ≠ j := fun e => keep (by simp [e])
    simp [ra,rc]
    exact h.regs j hj keep
  · exact read_back _ _ _ (by decide) (by decide)

theorem writeRowsCode (avoid : WriteAvoid K p) (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x202872) (len : x.regs[3] = bump n) (pipe : x.regs[14] = delta p) :
    WriteCode w C K D J e sig p n x.ram (6+(7*n+3)) x (WritePost p n x) := by
  refine WriteCode.sequence (writeEntryRows pos pc pipe) fun y entry => ?_
  refine WriteCode.sequence (WriteCode.loop (Writing p n x)
    (writeStepRows avoid size len pipe) n (Nat.zero_add _) entry) ?_
  exact fun _ h => writeFinishRows avoid len h

end Kernel.Proofs.Direct.PrepCopy.Pipe
