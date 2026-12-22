import Kernel.Proofs.VisitTxFilterLength
import Kernel.Proofs.EgressRunTemplate

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Start (cfg : FilterConfig) (f : ByteArray) (root : View) : Prop where
  arg : Arguments f root
  dx : root.regs[2].toNat = f.size
  bx : root.regs[3].toNat = f.size
  settings : Settings root.ram cfg
  mac : addresses cfg f = true
  sp : root.regs[4] = 0x123fef8
  ret : memLoad root.ram 0x123fef8 64 = 0x209523

def Result (cfg : FilterConfig) (f : ByteArray) (root y : View) : Prop :=
  EgressRun.Filtered cfg f y ∧ y.regs[4] = 0x123ff00 ∧ y.regs[3] = root.regs[3] ∧
    y.regs[15] = root.regs[15] ∧ Frame (fun p => ¬ Window 0x123fee8 16 p) root.ram y.ram

structure Before (root x : View) : Prop where
  keep : KeepsRegs [0,1,2,8,9,10,11] root.regs x.regs
  ram : x.ram = root.ram

def stackMem (root : View) : Ram :=
  memStore (memStore root.ram 0x123fef0 root.regs[5]) 0x123fee8 root.regs[3]

structure Stacked (root x : View) : Prop where
  sp : x.regs[4] = 0x123fee8
  r15 : x.regs[15] = root.regs[15]
  ram : x.ram = stackMem root

variable {w : InitialWorld} {cfg : FilterConfig} {root x y : View} {f : ByteArray}
  {rs : List Nat}

theorem Before.step (h : Before root x) (keep : KeepsRegs rs x.regs y.regs)
    (ram : y.ram = x.ram) (sub : ∀ i ∈ rs, i ∈ [0,1,2,8,9,10,11]) : Before root y :=
  ⟨h.keep.trans (keep.mono sub),ram.trans h.ram⟩

theorem Before.arg (h : Before root x) (s : Start cfg f root) : Arguments f x :=
  ⟨by rw [h.ram]; exact s.arg.packet,s.arg.lo,(h.keep 6 (by decide) (by decide)).trans s.arg.si,
    (h.keep 7 (by decide) (by decide)).trans s.arg.di⟩

theorem Stacked.step (h : Stacked root x) (keep : KeepsRegs rs x.regs y.regs)
    (ram : y.ram = x.ram) (sp : 4 ∉ rs) (r15 : 15 ∉ rs) : Stacked root y :=
  ⟨(keep 4 (by decide) sp).trans h.sp,(keep 15 (by decide) r15).trans h.r15,ram.trans h.ram⟩

theorem stackTop : Inside StackOnly.Workspace 0x123fef0 8 := by
  unfold StackOnly.Workspace
  direct_bounds

theorem stackBottom : Inside StackOnly.Workspace 0x123fee8 8 := by
  unfold StackOnly.Workspace
  direct_bounds

theorem Stacked.packet (h : Stacked root x) (s : Start cfg f root) : Packet x.ram f := by
  rw [h.ram]
  exact (s.arg.packet.push (stackTop.mono fun _ => StackOnly.Workspace.slot) _).push
    (stackBottom.mono fun _ => StackOnly.Workspace.slot) _

theorem Stacked.settings (h : Stacked root x) (s : Start cfg f root) : Settings x.ram cfg := by
  rw [h.ram]
  exact (s.settings.push (a := 0x123fef0) (by decide) (by decide) _).push
    (a := 0x123fee8) (by decide) (by decide) _

theorem stackFrame (root : View) :
    Frame (fun p => ¬ Window 0x123fee8 16 p) root.ram (stackMem root) := by
  unfold stackMem
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
  all_goals
    intro p hp lo hi
    apply hp
    simp only [Window,BitVec.reduceToNat] at *
    omega

theorem stackRet (s : Start cfg f root) : memLoad (stackMem root) 0x123fef8 64 = 0x209523 := by
  unfold stackMem
  rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),s.ret]

theorem prologue (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x206684) :
    Run w 4 x (fun y => y.pc = 0x206690 ∧ Stacked root y ∧ y.regs[11] = -2 ∧
      KeepsRegs [4,5,11] x.regs y.regs) := by
  have sp := (h.keep 4 (by decide) (by decide)).trans s.sp
  have bp := h.keep 5 (by decide) (by decide)
  have bx := h.keep 3 (by decide) (by decide)
  have first : Inside StackOnly.Workspace (x.sp - 8) 8 := by
    change Inside StackOnly.Workspace (x.regs[4]-8) 8
    rw [sp]
    exact stackTop
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206684 rfl
    (first.mono fun _ => StackOnly.Workspace.slot) (fun _ => first) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206685 rfl trivial (fun _ => trivial) fun _ => ?_
  refine .low ⟨by decide,by decide,rfl⟩ ip206688 rfl ?_ (fun _ => ?_) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206689 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,⟨?_,?_,?_⟩,?_,?_⟩
  · change Inside Workspace _ 8
    direct_regs [Form.push,Direct.Form.move,sp]
    exact stackBottom.mono fun _ => StackOnly.Workspace.slot
  · change Inside StackOnly.Workspace _ 8
    direct_regs [Form.push,Direct.Form.move,sp]
    exact stackBottom
  · direct_regs [Form.push,Direct.Form.move,sp]
  · direct_regs [Form.push,Direct.Form.move,h.keep 15 (by decide) (by decide)]
  · direct_regs [Form.push,Direct.Form.move,shortReg,stackMem,sp,bp,bx,h.ram]
  · direct_regs [Form.push,Direct.Form.move]
  · intro j hj ne
    simp at ne
    direct_regs [Form.push,Direct.Form.move,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem clearAx {pc : Addr} (ip : x.pc = pc) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310)
    (site : Site pc (Form.xor32 0xc0)) :
    Run w 1 x (fun y => y.pc = pc+2 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨skip.1,skip.2,rfl⟩ site rfl trivial (fun _ => trivial) fun _ =>
    .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Direct.Form.xor32]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.xor32,Ne.symm ne]

theorem returnToCaller {pc : Addr} (s : Start cfg f root) (ip : x.pc = pc)
    (site : Site pc Form.ret) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310)
    (sp : x.regs[4] = 0x123fef8) (rd : memLoad x.ram 0x123fef8 64 = 0x209523)
    (bx : x.regs[3] = root.regs[3]) (r15 : x.regs[15] = root.regs[15])
    (frame : Frame (fun p => ¬ Window 0x123fee8 16 p) root.ram x.ram)
    (ok : x.regs[0] ≠ 0 → allowedEgressFrame cfg f = true) :
    Run w 1 x (Result cfg f root) := by
  have top : x.sp = 0x123fef8 := sp
  refine ret site skip ip ?_ ?_ ⟨⟨rfl,?_,?_⟩,?_,?_,?_,frame⟩
  · rw [top]; direct_bounds
  · rw [top,rd]
  · simpa [View.put] using (congrArg BitVec.toNat bx).trans s.bx
  · simpa [View.put] using ok
  · simp [View.put,top]
  · simpa [View.put] using bx
  · simpa [View.put] using r15

theorem shortRet (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x2066ea)
    (zero : x.regs[0] = 0) : Run w 1 x (Result cfg f root) :=
  returnToCaller s ip ip2066ea (by decide) ((h.keep 4 (by decide) (by decide)).trans s.sp)
    (by rw [h.ram,s.ret]) (h.keep 3 (by decide) (by decide)) (h.keep 15 (by decide) (by decide))
    (by rw [h.ram]; exact .refl _) fun bad => (bad zero).elim

theorem shortReject (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x2066e8) :
    Run w 2 x (Result cfg f root) := by
  refine (clearAx (w := w) ip (by decide) ip2066e8).bind (k := 1) ?_
  rintro y ⟨pc,zero,keep,ram⟩
  exact shortRet s (h.step keep ram (by simp)) pc zero

theorem restore (s : Start cfg f root) (h : Stacked root x) (ip : x.pc = 0x2066e5)
    (ok : x.regs[0] ≠ 0 → allowedEgressFrame cfg f = true) :
    Run w 3 x (Result cfg f root) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066e5 rfl ?_ (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066e6 rfl ?_ (fun _ => trivial) fun _ => ?_
  · change Inside Inputs x.regs[4] 8
    rw [h.sp]
    exact stackBottom.mono fun _ => StackOnly.Workspace.input
  · change Inside Inputs _ 8
    direct_regs [Direct.Form.pop,shortReg,h.sp]
    exact stackTop.mono fun _ => StackOnly.Workspace.input
  refine returnToCaller (pc := 0x2066e7) s rfl ip2066e7 (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · direct_regs [Direct.Form.pop,shortReg,h.sp]
  · change memLoad x.ram 0x123fef8 64 = 0x209523
    rw [h.ram,stackRet s]
  · direct_regs [Direct.Form.pop,shortReg,h.sp,h.ram,stackMem]
  · direct_regs [Direct.Form.pop,shortReg,h.r15]
  · change Frame (fun p => ¬ Window 0x123fee8 16 p) root.ram x.ram
    rw [h.ram]
    exact stackFrame root
  · simpa [Direct.Form.pop,shortReg,Effect.apply,View.put,gprNumber,opcodeReg] using ok

theorem lateReject (s : Start cfg f root) (h : Stacked root x) (ip : x.pc = 0x2066e3) :
    Run w 4 x (Result cfg f root) := by
  refine (clearAx (w := w) ip (by decide) ip2066e3).bind (k := 3) ?_
  rintro y ⟨pc,zero,keep,ram⟩
  exact restore s (h.step keep ram (by decide) (by decide)) pc fun bad => (bad zero).elim

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
