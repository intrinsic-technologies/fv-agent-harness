import Kernel.Proofs.SysCallAdminBellAt
import Kernel.Proofs.SysCallAdminPostBell
import Kernel.Proofs.AssemblyAdminBell
import Kernel.Proofs.AssemblyAdminCut
import Kernel.Proofs.SysCallAdminSaves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
open Kernel.Proofs.Direct.NanoTime (mhz)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k h : Nat}
  {b0 : PlatformState}

structure AdminDone (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (bb : PlatformState) (c : DestroyCommand) (b0 : PlatformState) (k j : Nat)
    (d : PlatformState) : Prop where
  ready : HighCert.Ready w e d
  state : KernelState d
  ip : d.cpu.RIP = NetRun.Destroy.returnPc c
  sp : (view d).regs[4] = 0x123fe50
  bx : (view d).regs[3] = (view b0).regs[3]
  r12 : (view d).regs[12] = (view b0).regs[12]
  r13 : (view d).regs[13] = (view b0).regs[13]
  r14 : (view d).regs[14] = (view b0).regs[14]
  r15 : (view d).regs[15] = (view b0).regs[15]
  bp : (view d).regs[5] = (view b0).regs[5]
  frame : Frame (fun p => BellKeep p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (view b0).ram d.cpu.external
  bell : ∃ l, k ≤ l ∧ l < j ∧
    Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig bb) (obsWith e sig bb) l c.index ∧
    Kernel.Proofs.Direct.DmaRun.History (traceWith e sig bb) (obsWith e sig bb) (l+1)

omit [Kernel.Proofs.NetworkConfig] in
theorem midFrame {c1 c2 c3 : PlatformState} {y1 y2 y3 : View} {op flag : BitVec 8}
    (hh : h < 13) (my1 : Matches y1 (view c1))
    (post : AqPosted h op flag (view c1) y2) (my2 : HighCert.Matches DmaRun.InputByte y2 (view c2))
    (tl : Tail h (view c2) y3) (my3 : Matches y3 (view c3)) :
    Frame (fun p => Inputs p ∧ ¬ Window 0x62a9e0 2 p) y1.ram c3.cpu.external := by
  have s2 : Frame (fun p => Inputs p ∧ ¬ Window 0x62a9e0 2 p) y1.ram y2.ram :=
    (my1.mem.mono fun _ hp => hp.1).trans ((post.frame hh).mono fun _ hp aq => inputs_not_aq hp.1 aq)
  have s3 : Frame (fun p => Inputs p ∧ ¬ Window 0x62a9e0 2 p) y2.ram y3.ram := by
    refine (my2.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1).trans ?_
    rw [tl.ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun p hp lo hi => hp.2 ⟨by simpa using lo,
      by simpa using hi⟩
  exact s2.trans (s3.trans (my3.mem.mono fun _ hp => hp.1))

omit [Kernel.Proofs.NetworkConfig] in
theorem stackIn {a : Addr} (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
    Inside (fun p => Inputs p ∧ ¬ Window 0x62a9e0 2 p) a 8 :=
  ⟨by omega,by omega,fun p l u => ⟨(inputArea (n := 8) lo hi).2.2 p l u,
    fun w => by unfold Window at w; omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem lowNotNic (hw : valid w) {p : Addr} (hi : p.toNat < 0x1600000) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem flagKeep (i : Fin 4) : BellKeep (Kernel.Proofs.Direct.MacLog.flagAddr i) := by
  have fa : (Kernel.Proofs.Direct.MacLog.flagAddr i).toNat = 0x62a9d8 + i.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 i.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  have := i.isLt
  exact ⟨.inr (.inr (.inr (.inr (.inl (Kernel.Proofs.Direct.MacLog.flag_bss i))))),
    fun w => by unfold PollArea Window at w; omega,fun w => by unfold Window at w; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bellReg {c1 c2 c3 : PlatformState} {y1 y2 y3 : View} {op flag : BitVec 8}
    (my1 : Matches y1 (view c1)) (post : AqPosted h op flag (view c1) y2)
    (my2 : HighCert.Matches DmaRun.InputByte y2 (view c2)) (tl : Tail h (view c2) y3)
    (my3 : Matches y3 (view c3)) (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) :
    (view c3).regs[j] = y1.regs[j] := by
  rw [my3.regs,tl.keep j hj (by simp [n0,n1]),my2.regs,post.keep j hj (by simp [n0,n1,n2]),
    my1.regs]

omit [Kernel.Proofs.NetworkConfig] in
theorem savedWord {c3 : PlatformState} {y1 : View} {m : Ram} {a : Addr} (hw : valid w)
    (st : Start 0x123fe48 0x123fe90 h (view b0) y1)
    (M : Frame (fun p => Inputs p ∧ ¬ Window 0x62a9e0 2 p) y1.ram c3.cpu.external)
    (B : Frame (fun p => Inputs p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) c3.cpu.external m)
    (lo : 0x123fe18 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fe50) :
    memLoad m a 64 = memLoad (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 (view b0)) a 64 := by
  rw [B.load (n := 64) ⟨by omega,by omega,fun p l u =>
      ⟨(inputArea (n := 8) (by omega) (by omega)).2.2 p l u,stackNotNic hw (by omega) (by omega)⟩⟩,
    M.load (n := 64) (stackIn (by omega) (by omega)),st.ram,patchKeeps _ _ _ lo (by omega)]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
