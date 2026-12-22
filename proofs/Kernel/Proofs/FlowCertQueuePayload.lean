import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.FlowCertCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def queueOutside (p : Addr) := ¬ Window 0x123fe30 64 p ∧ ¬ Window 0x123fde8 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem peekValue (m : Ram) (a p : Addr) {n : Nat} (v : BitVec n)
    (fit : a.toNat+n/8 ≤ 2^64) :
    peek (memStore m a v) p = if a.toNat ≤ p.toNat ∧ p.toNat < a.toNat+n/8 then
      some (storedByte v (p.toNat-a.toNat)) else peek m p := by
  have eq : memStore m a v = put m a.toNat (n/8) (storedByte v) := by
    rw [← put_range,BitVec.ofNat_toNat]
    rfl
  rw [eq,peek_put _ _ _ _ _ fit]

omit [Kernel.Proofs.NetworkConfig] in
theorem peekRelative (m : Ram) (a : Addr) {n : Nat} (v : BitVec n)
    (base i : Nat) (lo : base ≤ a.toNat) (fit : a.toNat+n/8 ≤ 2^64) (hi : base+i < 2^64) :
    peek (memStore m a v) (BitVec.ofNat 64 (base+i)) =
      if a.toNat-base ≤ i ∧ i < a.toNat-base+n/8 then some (storedByte v (i-(a.toNat-base)))
      else peek m (BitVec.ofNat 64 (base+i)) := by
  rw [peekValue _ _ _ _ fit,addr_nat hi,show base+i-a.toNat = i-(a.toNat-base) by omega]
  split <;> split <;> first | rfl | omega

omit [Kernel.Proofs.NetworkConfig] in
theorem queuePayloadBytes (m : Ram) : Bytes (queuePayload m) 0x123fe30 64 queueByte := by
  intro i hi
  unfold queuePayload queueCommandRam
  unfold queueByte
  have fit : 0x123fe30+i < 2^64 := by omega
  iterate 5
    rw [peekRelative _ _ _ 0x123fe30 i (by decide) (by decide) fit]
    simp only [BitVec.reduceToNat,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd]
    split
    · rfl
  iterate 8
    rw [zeroWordAt _ _ _ (by decide),addr_nat fit]
    split
    · rfl
  simp only [BitVec.reduceToNat] at *
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem queueStackBytes (m : Ram) : Bytes (queueStack m) 0x123fe30 64 queueByte := by
  refine (queuePayloadBytes m).frame (P := fun p => Window 0x123fe30 64 p) ?_ (by decide)
    (fun _ hp => hp)
  refine Frame.afterWrite (queuePayload m) 0x123fde8 0x20a044#64 (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  unfold Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem queueStackFrame (m : Ram) : Frame queueOutside m (queueStack m) := by
  intro p hp
  unfold queueOutside Window at hp
  unfold queueStack queuePayload queueCommandRam
  iterate 14
    rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      simp only [BitVec.reduceToNat]
      omega)]

omit [Kernel.Proofs.NetworkConfig] in
theorem queueReturn (m : Ram) : WordAt (queueStack m) 0x123fde8 0x20a044 :=
  WordAt.write _ _ _

structure QueueEntry (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  pc : c.cpu.RIP = 0x209d70
  sp : c.cpu.GPR[4] = 0x123fde8
  bp : c.cpu.GPR[5] = 0x123fe80
  rdi : c.cpu.GPR[7] = 0x123fe30
  rsi : c.cpu.GPR[6] = 0x123fdf0
  dx : c.cpu.GPR[2] = 0xb2d05e00
  cx : c.cpu.GPR[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  cmd : Bytes c.cpu.external 0x123fe30 64 queueByte
  ret : WordAt c.cpu.external 0x123fde8 0x20a044
  frame : Frame (fun p => Resume.StableByte w p ∧ queueOutside p)
    b.cpu.external c.cpu.external

theorem queueEntry {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {y : View}
    (h : Live.Ready w e c) (done : QueueCall (view b) y)
    (hc : Matches y (view c)) (kept : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    QueueEntry w e b c := by
  have regs : c.cpu.GPR = y.regs := hc.regs
  have ram : y.ram = queueStack b.cpu.external := done.ram
  rw [ram] at kept
  have mem : Frame Inputs (queueStack b.cpu.external) c.cpu.external := by
    rw [← ram]
    exact hc.mem
  refine ⟨h,hc.pc.trans done.pc,by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.dx,by rw [regs]; exact done.cx,
    by rw [regs]; exact done.regs,hc.flags.trans done.flags,?_,?_,?_⟩
  · apply (queueStackBytes _).frame mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply (queueReturn _).frame mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact fun p hp => (kept p hp.1).trans (queueStackFrame _ p hp.2)

end Kernel.Proofs.Direct.FlowCert
