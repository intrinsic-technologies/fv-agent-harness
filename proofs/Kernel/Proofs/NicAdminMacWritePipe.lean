import Kernel.Proofs.SysTransitionReadPublic
import Kernel.Proofs.PrepCopyPipe

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep NonRow storeOK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {p : Fin 16} {n k : Nat} {x y : View}

theorem writeEntryTameP (pos : 0 < n) (pc : x.pc = 0x202872) (pipe : x.regs[14] = delta p) :
    SlotModel.HighCert.ATrackTP w C (NonRow ParkKeep) D J 6 x (Writing p n x 0) := by
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip202872 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202872 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [pipe,count_delta]
  tame_regs [pipe,count_delta]
  refine SlotModel.HighCert.ATrackTP.issue ip202879 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202879 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
    exact (count_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip20287b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20287b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,pipe,head_delta]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,pipe,head_delta]
  refine SlotModel.HighCert.ATrackTP.issue ip202882 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202882 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,low32]
  tame_regs [PrepMap.add32,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip202884 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202884 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip202886 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202886 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  apply SlotModel.HighCert.ATrackTP.done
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

theorem writeStepTameP (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (pipe : x.regs[14] = delta p) (lt : k < n) (h : Writing p n x k y) :
    SlotModel.HighCert.ATrackTP w C (NonRow ParkKeep) D J 7 y (Writing p n x (k+1)) := by
  have pc : y.pc = 0x202890 := h.pc.trans (by simp [next, Nat.ne_of_lt lt])
  have r14 := (h.regs 14 (by decide) (by decide)).trans pipe
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  have hi : k < 4096 := Nat.lt_of_lt_of_le lt size
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip202890 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202890 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.si,scratch_ea]
    exact (buf_inside hi).mono fun _ => SlotModel.Workspace.input
  tame_regs [h.si,scratch_ea]
  refine SlotModel.HighCert.ATrackTP.issue ip202897 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202897 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.lea32X,leaSpec,h.dx,h.si]
  tame_regs [PrepMap.lea32X,leaSpec,h.dx,h.si]
  refine SlotModel.HighCert.ATrackTP.issue ip20289b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20289b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [IngressFilter.andImm32X,and_value,low32]
  tame_regs [IngressFilter.andImm32X,and_value,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip2028a2 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip2028a2 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [r14]
    rw [ring_address]
    exact ring_inside p (head x.ram p + count x.ram p) k
  · intro sample
    tame_regs [r14]
    rw [ring_address]
    exact storeOK fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using ParkKeep.nonRow_ring p (head x.ram p + count x.ram p) k
  tame_regs [r14]
  rw [ring_address]
  refine SlotModel.HighCert.ATrackTP.issue ip2028aa rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2028aa rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.si,bump_next]
  tame_regs [h.si,bump_next]
  refine SlotModel.HighCert.ATrackTP.issue ip2028ad rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2028ad rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx,bump_next]
  tame_regs [rbx,bump_next]
  refine tameJccP ip2028b0 (SlotModel.StackCopy.tame_auto ip2028b0 rfl SlotModel.StackCopy.mxField_rfl)
    0x202890 0x2028b2 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply SlotModel.HighCert.ATrackTP.done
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

theorem writeFinishTameP (len : x.regs[3] = bump n) (h : Writing p n x n y) :
    SlotModel.HighCert.ATrackTP w C (NonRow ParkKeep) D J 3 y (WritePost p n x) := by
  have pc : y.pc = 0x2028b2 := h.pc.trans (by simp [next])
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip2028b2 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2028b2 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,h.cx,rbx,low32,narrow]
  tame_regs [PrepMap.add32,h.cx,rbx,low32,narrow]
  refine SlotModel.HighCert.ATrackTP.issue ip2028b4 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip2028b4 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.ax,low32]
    exact count_inside p
  · intro sample
    tame_regs [h.ax,low32]
    exact storeOK fun j hj => ParkKeep.nonRow_count p hj
  tame_regs [h.ax,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip2028b6 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2028b6 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx]
  tame_regs [rbx]
  apply SlotModel.HighCert.ATrackTP.done
  refine ⟨rfl,?_,?_,h.mem.frame,h.mem.preserve,h.mem.copied,
    fun q hq => memStore_isSome _ _ _ _ (Transfer.present h.mem q hq),?_⟩
  · simp
  · intro j hj keep
    have ra : 0 ≠ j := fun e => keep (by simp [e])
    have rc : 1 ≠ j := fun e => keep (by simp [e])
    simp [ra,rc]
    exact h.regs j hj keep
  · exact read_back _ _ _ (by decide) (by decide)

theorem writeTameP (p : Fin 16) (n : Nat) {x : View} (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x202872) (len : x.regs[3] = bump n) (pipe : x.regs[14] = delta p) :
    SlotModel.HighCert.ATrackTP w C (NonRow ParkKeep) D J (6+(7*n+3)) x (WritePost p n x) := by
  refine (writeEntryTameP pos pc pipe).bind fun y entry => ?_
  exact (SlotModel.HighCert.ATrackTP.iterate (Writing p n x) (writeStepTameP size len pipe) n
    (Nat.zero_add _) entry).bind fun _ h => writeFinishTameP len h

end Kernel.Proofs.Direct.PrepCopy.Pipe
