import Kernel.Proofs.PrepCopyPipeRead

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Writing (p : Fin 16) (n : Nat) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = next 0x202890 0x2028b2 n k
  ax : y.regs[0] = countAddr p
  cx : y.regs[1] = (count x.ram p).setWidth 64
  dx : y.regs[2] = (head x.ram p + count x.ram p).setWidth 64
  si : y.regs[6] = bump k
  regs : KeepsRegs [0,1,2,6,7,8] x.regs y.regs
  mem : WriteBytes p x.ram k y.ram

structure WritePost (p : Fin 16) (n : Nat) (x y : View) : Prop where
  pc : y.pc = 0x2028b9
  ax : y.regs[0] = bump n
  regs : KeepsRegs [0,1,2,6,7,8] x.regs y.regs
  frame : Frame (outsideWrite p) x.ram y.ram
  preserve : Frame (fun q => untouched (ring p (head x.ram p + count x.ram p)) n q ∧
    ¬ Window (countAddr p).toNat 4 q) x.ram y.ram
  copied : ∀ i, i < n → peek y.ram (ring p (head x.ram p + count x.ram p) i) =
    some ((peek x.ram (buf + bump i)).getD 0)
  present : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome
  count : Pipe.count y.ram p = Pipe.count x.ram p + BitVec.ofNat 32 n

variable {p : Fin 16} {n k : Nat} {x y : View}

theorem writeEntryTrace (pos : 0 < n) (pc : x.pc = 0x202872) (pipe : x.regs[14] = delta p) :
    Trace p 6 x (Writing p n x 0) := by
  apply Trace.atPc pc
  pipe_step ip202872 with [pipe,count_delta]
  pipe_step ip202879 with []
  · exact (count_inside p).mono fun _ => SlotModel.Workspace.input
  pipe_step ip20287b with [RandomRun.load32X,pipe,head_delta]
  · exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  pipe_step ip202882 with [PrepMap.add32,low32]
  pipe_step ip202884 with []
  pipe_step ip202886 with []
  apply Trace.done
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

theorem writeStepTrace (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (pipe : x.regs[14] = delta p) (lt : k < n) (h : Writing p n x k y) :
    Trace p 7 y (Writing p n x (k+1)) := by
  have pc : y.pc = 0x202890 := h.pc.trans (by simp [next, Nat.ne_of_lt lt])
  have r14 := (h.regs 14 (by decide) (by decide)).trans pipe
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  have hi : k < 4096 := Nat.lt_of_lt_of_le lt size
  apply Trace.atPc pc
  pipe_step ip202890 with [h.si,scratch_ea]
  · exact (buf_inside hi).mono fun _ => SlotModel.Workspace.input
  pipe_step ip202897 with [PrepMap.lea32X,leaSpec,h.dx,h.si]
  pipe_step ip20289b with [IngressFilter.andImm32X,and_value,low32]
  pipe_step ip2028a2 with [r14]
  all_goals rw [ring_address]
  · exact ring_inside p (head x.ram p + count x.ram p) k
  · exact FixedRows.ringStore _ _ _
  pipe_step ip2028aa with [h.si,bump_next]
  pipe_step ip2028ad with [rbx,bump_next]
  refine Trace.jcc ip2028b0 (by decide +kernel) 0x202890 0x2028b2 (by decide +kernel) rfl
    (by decide) rfl ?_
  direct_normalize
  apply Trace.done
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

theorem writeFinishTrace (len : x.regs[3] = bump n) (h : Writing p n x n y) :
    Trace p 3 y (WritePost p n x) := by
  have pc : y.pc = 0x2028b2 := h.pc.trans (by simp [next])
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  apply Trace.atPc pc
  pipe_step ip2028b2 with [PrepMap.add32,h.cx,rbx,low32,narrow]
  pipe_step ip2028b4 with [h.ax,low32]
  · exact count_inside p
  · exact FixedRows.countStore _
  pipe_step ip2028b6 with [rbx]
  apply Trace.done
  refine ⟨rfl,?_,?_,h.mem.frame,h.mem.preserve,h.mem.copied,
    fun q hq => memStore_isSome _ _ _ _ (Transfer.present h.mem q hq),?_⟩
  · simp
  · intro j hj keep
    have ra : 0 ≠ j := fun e => keep (by simp [e])
    have rc : 1 ≠ j := fun e => keep (by simp [e])
    simp [ra,rc]
    exact h.regs j hj keep
  · exact read_back _ _ _ (by decide) (by decide)

theorem writeTrace (p : Fin 16) (n : Nat) {x : View} (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x202872) (len : x.regs[3] = bump n) (pipe : x.regs[14] = delta p) :
    Trace p (6+(7*n+3)) x (WritePost p n x) := by
  refine (writeEntryTrace pos pc pipe).bind fun y entry => ?_
  exact (Trace.iterate (Writing p n x) (writeStepTrace size len pipe) n
    (Nat.zero_add _) entry).bind fun _ h => writeFinishTrace len h

theorem write (p : Fin 16) (n : Nat) {x : View} (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x202872) (len : x.regs[3] = bump n) (pipe : x.regs[14] = delta p) :
    SlotModel.Cert (6+(7*n+3)) x (WritePost p n x) :=
  (writeTrace p n pos size pc len pipe).cert

end Kernel.Proofs.Direct.PrepCopy.Pipe
