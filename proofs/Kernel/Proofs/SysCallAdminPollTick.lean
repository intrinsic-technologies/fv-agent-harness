import Kernel.Proofs.SysCallAdminPollFront
import Kernel.Proofs.SysCallTxCompleteLeaf
import Kernel.Proofs.SysCallAdminPollSlotSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther followOther)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NicAdmin.Submit (OwnerTest)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {pc pc0 : Addr} {op : Form} {Q : View → Prop} {x y z : View} {h : Nat}

structure PAt (w : InitialWorld) (e : PlatformEnv) (z : View) (h : Nat) (pc : Addr)
    (b : PlatformState) : Prop where
  ready : HighCert.Ready w e b
  state : KernelState b
  ip : b.cpu.RIP = pc
  sp : (view b).regs[4] = 0x123fe00
  bp : (view b).regs[5] = 0x123fe40
  bx : (view b).regs[3] = 1
  r12 : (view b).regs[12] = bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3
  r13 : (view b).regs[13] = z.regs[13]
  r15 : (view b).regs[15] = z.regs[15]
  frame : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p) z.ram b.cpu.external

theorem PAt.ofMatch (inv : PAt w e z h pc0 b) (rc : HighCert.Ready w e c) (kc : KernelState c)
    (ip : y.pc = pc) (my : Matches y (view c))
    (r3 : y.regs[3] = (view b).regs[3]) (r4 : y.regs[4] = (view b).regs[4])
    (r5 : y.regs[5] = (view b).regs[5]) (r12 : y.regs[12] = (view b).regs[12])
    (r13 : y.regs[13] = (view b).regs[13]) (r15 : y.regs[15] = (view b).regs[15])
    (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p) (view b).ram y.ram) :
    PAt w e z h pc c :=
  ⟨rc,kc,my.pc.trans ip,by rw [my.regs,r4]; exact inv.sp,by rw [my.regs,r5]; exact inv.bp,
    by rw [my.regs,r3]; exact inv.bx,by rw [my.regs,r12]; exact inv.r12,
    by rw [my.regs,r13]; exact inv.r13,by rw [my.regs,r15]; exact inv.r15,
    inv.frame.trans fun p hp => (my.mem p hp.1).trans (fr p hp)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ownerInside (hh : h < 13) :
    Inside FlowCert.Dma (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3) 1 := by
  have key : ∀ n : Fin 13,
      0x1600000 ≤ (bump (Kernel.Proofs.Direct.NicAdmin.slot n.val) + 3 : Addr).toNat ∧
      (bump (Kernel.Proofs.Direct.NicAdmin.slot n.val) + 3 : Addr).toNat + 1 ≤ 0x1a00000 := by
    decide +kernel
  obtain ⟨lo,hi⟩ : 0x1600000 ≤ (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 : Addr).toNat ∧
      (bump (Kernel.Proofs.Direct.NicAdmin.slot h) + 3 : Addr).toNat + 1 ≤ 0x1a00000 := key ⟨h,hh⟩
  refine ⟨by omega,by omega,fun q l u => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem testOwnerA {K : Addr → Prop} (ip : x.pc = 0x209e55) (owner : x.regs[3] = 1) :
    OtherCert K 3 x (OwnerTest x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.ip209e55 rfl unchanged rfl) with [Form.imm83,
    Form.immGroup,Form.ImmMode.code,Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,
    UserMap.and_value]
  slot_avoid_step (markOther _ _ ip209e58 rfl unchanged rfl) with [PrepMap.cmpReg32]
  refine AvoidCert.jcc (markOther _ _ NicAdmin.Submit.ip209e5a rfl unchanged rfl) 0x209e7d 0x209e5c
    (by decide) (by decide) (by decide) rfl ?_
  refine AvoidCert.done ⟨?_,?_,rfl⟩
  · dsimp only
    split
    · rename_i cond
      refine .inl ⟨rfl,fun zero => ?_⟩
      simp [StatusFlags.ofRFLAGS_store,owner,zero] at cond
      exact (by decide : condHolds 4 (cmpSpec 1#32 0#32) ≠ true) cond
    · exact .inr rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
