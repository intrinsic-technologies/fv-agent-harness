import Kernel.Proofs.FsSyscallPipe2Front
import Kernel.Proofs.FsSyscallPipe2Runtime

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {U : Fin 4 → Prop} {m0 : Ram} {q j1 j2 f0 f1 : Nat} {p : Fin 16}

theorem proc_eq (i : Fin 16) : procAddr i = Transport.proc KernelLinkMap.pinned i := by
  revert i
  decide +kernel

theorem alloc_rd1 (h2 : j2 < 128) :
    memLoad (allocRam m0 q j1 j2) 0x123fee0 32 = BitVec.ofNat 32 j1 := by
  unfold allocRam
  rw [read_past _ _ _ _ _ (by decide)]
  rw [(row_frame (m := midRam m0 q j1) (q := q) h2 true).load (n := 32)
    ⟨by decide,by decide,fun a lo hi w => by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window at w
      omega⟩]
  unfold midRam
  exact read_back _ _ _ rfl (by decide)

theorem alloc_rd2 : memLoad (allocRam m0 q j1 j2) 0x123fee4 32 = BitVec.ofNat 32 j2 := by
  unfold allocRam
  exact read_back _ _ _ rfl (by decide)

theorem installsA {w : View} (pc : w.pc = 0x202d97) (sp : w.regs[4] = 0x123fed0)
    (bp : w.regs[5] = 0x123ff10) (r14 : w.regs[14] = procAddr p)
    (r13 : w.regs[13] = BitVec.ofNat 64 f0) (r12 : w.regs[12] = BitVec.ofNat 64 f1)
    (hf0 : f0 < 32) (hf1 : f1 < 32) (h1 : j1 < 128) (h2 : j2 < 128)
    (ram : w.ram = allocRam m0 q j1 j2) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (5 + (4 + 6)) w (fun z =>
      z.pc = 0x202dde ∧ z.regs[4] = 0x123fed0 ∧ z.regs[2] = 0x123fed8 ∧ z.regs[1] = 8 ∧
      z.regs[7] = procAddr p ∧ z.regs[6] = w.regs[3] ∧
      ∃ (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (V0 V1 : BitVec 32),
        z.ram = memStore (memStore (installed (allocRam m0 q j1 j2) p f0 f1 A0 A1 F0 F1)
          0x123fed8 V0) 0x123fedc V1 ∧
        A0.toNat = j1 + 1 ∧ A1.toNat = j2 + 1 ∧ V0.toNat = f0 ∧ V1.toNat = f1) := by
  have rd : memLoad w.ram 0x123fee0 32 = BitVec.ofNat 32 j1 := by rw [ram]; exact alloc_rd1 h2
  refine (installFirst (U := U) pc bp r14 r13 hf0 rd h1).bind fun y1 ⟨p1,k1,_,A0,F0,ram1,a0,_⟩ => ?_
  have kk1 (t : Nat) (ht : t < 32) (n0 : t ≠ 0) (n15 : t ≠ 15) : y1.regs[t] = w.regs[t] :=
    k1 t ht (by simp [n0,n15])
  have s0 := Fcntl.slot_nat p (fd_small hf0)
  have g0 := Fcntl.flag_nat p (fd_small hf0)
  have hp := p.isLt
  rw [ofNat64 hf0] at s0
  have wr : memLoad y1.ram 0x123fee4 32 = BitVec.ofNat 32 j2 := by
    rw [ram1,read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),ram]
    exact alloc_rd2
  refine (installSecond (U := U) p1 ((kk1 5 (by decide) (by decide) (by decide)).trans bp)
    ((kk1 14 (by decide) (by decide) (by decide)).trans r14)
    ((kk1 12 (by decide) (by decide) (by decide)).trans r12) hf1 wr h2).bind
    fun y2 ⟨p2,k2,A1,F1,ram2,a1,_⟩ => ?_
  have kk2 (t : Nat) (ht : t < 32) (n0 : t ≠ 0) : y2.regs[t] = y1.regs[t] :=
    k2 t ht (by simp [n0])
  refine (outsA (U := U) p2 ((kk2 5 (by decide) (by decide)).trans
      ((kk1 5 (by decide) (by decide) (by decide)).trans bp))
    ((kk2 13 (by decide) (by decide)).trans ((kk1 13 (by decide) (by decide) (by decide)).trans r13))
    ((kk2 12 (by decide) (by decide)).trans ((kk1 12 (by decide) (by decide) (by decide)).trans r12))
    hf0 hf1).weaken fun z ⟨p3,dx,cx,di,si,k3,V0,V1,ram3,v0,v1⟩ => ?_
  have kk3 (t : Nat) (ht : t < 32) (n1 : t ≠ 1) (n2 : t ≠ 2) (n6 : t ≠ 6) (n7 : t ≠ 7) :
      z.regs[t] = y2.regs[t] :=
    k3 t ht (by simp [n1,n2,n6,n7])
  refine ⟨p3,?_,dx,cx,?_,?_,A0,A1,F0,F1,V0,V1,?_,a0,a1,v0,v1⟩
  · rw [kk3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      kk2 4 (by decide) (by decide),kk1 4 (by decide) (by decide) (by decide)]
    exact sp
  · rw [di,kk2 14 (by decide) (by decide),kk1 14 (by decide) (by decide) (by decide)]
    exact r14
  · rw [si,kk2 3 (by decide) (by decide),kk1 3 (by decide) (by decide) (by decide)]
  · rw [ram3,ram2,ram1,ram]
    rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
