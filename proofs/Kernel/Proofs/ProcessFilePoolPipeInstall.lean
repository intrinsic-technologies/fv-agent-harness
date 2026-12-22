import Kernel.Proofs.ProcessFilePoolPipeHit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.ProcessFilePool (Headers Slots IncludeHeaders)
open Kernel.Proofs.Direct.FsRun.Create (refs used)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
set_option pp.structureInstances false
local notation "lm" => Direct.FsRun.lm

variable {m : Ram} {U : Fin 4 → Prop}

theorem storeSlot {f n : Nat} {a : Addr} {v : BitVec n} {hf : f < 32} (i : Fin 16)
    (empty : memLoad m (fdAddr lm i ⟨f,hf⟩) 16 = 0)
    (lo : 0x20d210 + 912*i.val + 776 + 4*f ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912*i.val + 776 + 4*f + 4) :
    Avoids (Region m U) (Write.store a v).journal := by
  apply avoidUsed (Pipe.descriptor i (by omega) (by omega)) (by omega)
  rintro p win (⟨g,live,cell⟩ | ⟨_,_,row⟩)
  · unfold Window at cell win
    have eq : i = 1 := Fin.ext (by change i.val = 1; omega)
    subst i
    have same : g = ⟨f,hf⟩ := Fin.ext (by change g.val = f; omega)
    subst g
    exact live empty
  unfold Window at row win
  omega

theorem installFirst {y : View} {p : Fin 16} {f0 j1 : Nat} (pc : y.pc = 0x202d97)
    (bp : y.regs[5] = 0x123ff10) (r14 : y.regs[14] = procAddr p)
    (r13 : y.regs[13] = BitVec.ofNat 64 f0) (hf0 : f0 < 32)
    (empty : memLoad m (fdAddr lm p ⟨f0,hf0⟩) 16 = 0)
    (rd : memLoad y.ram 0x123fee0 32 = BitVec.ofNat 32 j1) (hj1 : j1 < 128) :
    OtherCert (Region m U) 5 y (fun z => z.pc = 0x202db1 ∧
      KeepsRegs [0,15] y.regs z.regs ∧
      z.regs[15].toNat = y.regs[15].toNat % 4294967296 / 524288 ∧
      ∃ (A : BitVec 16) (F : BitVec 8),
        z.ram = memStore (memStore y.ram (slotAddr (procAddr p) (BitVec.ofNat 64 f0)) A)
          (Fcntl.flagAddr p (BitVec.ofNat 64 f0)) F ∧
        A.toNat = j1 + 1 ∧ F.toNat = y.regs[15].toNat % 4294967296 / 524288 % 256) := by
  have small := fd_small hf0
  have base := Fcntl.slot_nat p small
  have flagb : (Fcntl.flagAddr p (BitVec.ofNat 64 f0)).toNat =
      (slotAddr (procAddr p) (BitVec.ofNat 64 f0)).toNat + 2 := by
    rw [Fcntl.flag_offset]
    exact addr_sum _ 2 (by omega)
  have b0 : (procAddr p + BitVec.ofNat 64 f0 <<< 2 + 776#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f0).toNat := base
  have b2 : (procAddr p + BitVec.ofNat 64 f0 <<< 2 + 778#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f0).toNat + 2 := by
    rw [show procAddr p + BitVec.ofNat 64 f0 <<< 2 + 778#64 = Fcntl.flagAddr p (BitVec.ofNat 64 f0)
      from rfl,flagb,base]
  have rd' : (memLoad y.ram 19136224#64 32).toNat = j1 := by
    rw [show (19136224#64 : Addr) = 0x123fee0 from rfl,rd]
    simp
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip202d97 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.UserAlloc.shr32X]
  slot_avoid_step (markOther _ _ ip202d9b rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.load32,bp]
  all_goals try (slot_guard [bp])
  slot_avoid_step (markOther _ _ ip202d9e rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.inc32]
  slot_avoid_step (markOther _ _ ip202da0 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [FsRun.Fcntl.store16X,r14,r13]
  · exact Fcntl.slot_word p small
  · exact storeSlot p empty (by rw [b0,ofNat64 hf0] <;> omega) (by rw [b0,ofNat64 hf0] <;> omega)
  slot_avoid_step (markOther _ _ ip202da9 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.store8X,r14,r13]
  · exact Fcntl.flag_inside p small
  · exact storeSlot p empty (by rw [b2,ofNat64 hf0] <;> omega) (by rw [b2,ofNat64 hf0] <;> omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,_,_,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [shrSpec,Nat.shiftRight_eq_div_pow] <;> omega
  · simp
    omega
  · simp [shrSpec,Nat.shiftRight_eq_div_pow] <;> omega

theorem installSecond {y : View} {p : Fin 16} {f1 j2 : Nat} (pc : y.pc = 0x202db1)
    (bp : y.regs[5] = 0x123ff10) (r14 : y.regs[14] = procAddr p)
    (r12 : y.regs[12] = BitVec.ofNat 64 f1) (hf1 : f1 < 32)
    (empty : memLoad m (fdAddr lm p ⟨f1,hf1⟩) 16 = 0)
    (wr : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 j2) (hj2 : j2 < 128) :
    OtherCert (Region m U) 4 y (fun z => z.pc = 0x202dc7 ∧
      KeepsRegs [0] y.regs z.regs ∧
      ∃ (B : BitVec 16) (F : BitVec 8),
        z.ram = memStore (memStore y.ram (slotAddr (procAddr p) (BitVec.ofNat 64 f1)) B)
          (Fcntl.flagAddr p (BitVec.ofNat 64 f1)) F ∧
        B.toNat = j2 + 1 ∧ F.toNat = y.regs[15].toNat % 256) := by
  have small := fd_small hf1
  have base := Fcntl.slot_nat p small
  have flagb : (Fcntl.flagAddr p (BitVec.ofNat 64 f1)).toNat =
      (slotAddr (procAddr p) (BitVec.ofNat 64 f1)).toNat + 2 := by
    rw [Fcntl.flag_offset]
    exact addr_sum _ 2 (by omega)
  have b0 : (procAddr p + BitVec.ofNat 64 f1 <<< 2 + 776#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f1).toNat := base
  have b2 : (procAddr p + BitVec.ofNat 64 f1 <<< 2 + 778#64).toNat =
      0x20d210 + 912 * p.val + 776 + 4 * (BitVec.ofNat 64 f1).toNat + 2 := by
    rw [show procAddr p + BitVec.ofNat 64 f1 <<< 2 + 778#64 = Fcntl.flagAddr p (BitVec.ofNat 64 f1)
      from rfl,flagb,base]
  have wr' : (memLoad y.ram 19136228#64 32).toNat = j2 := by
    rw [show (19136228#64 : Addr) = 0x123fee4 from rfl,wr]
    simp
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip202db1 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.load32,bp]
  all_goals try (slot_guard [bp])
  slot_avoid_step (markOther _ _ ip202db4 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.inc32]
  slot_avoid_step (markOther _ _ ip202db6 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [FsRun.Fcntl.store16X,r14,r12]
  · exact Fcntl.slot_word p small
  · exact storeSlot p empty (by rw [b0,ofNat64 hf1] <;> omega) (by rw [b0,ofNat64 hf1] <;> omega)
  slot_avoid_step (markOther _ _ ip202dbf rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Form.store8X,r14,r12]
  · exact Fcntl.flag_inside p small
  · exact storeSlot p empty (by rw [b2,ofNat64 hf1] <;> omega) (by rw [b2,ofNat64 hf1] <;> omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,_,_,rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]
  · simp
    omega
  · simp

variable {m0 : Ram} {q j1 j2 f0 f1 : Nat} {p : Fin 16}

theorem installsA {w : View} (pc : w.pc = 0x202d97) (sp : w.regs[4] = 0x123fed0)
    (bp : w.regs[5] = 0x123ff10) (r14 : w.regs[14] = procAddr p)
    (r13 : w.regs[13] = BitVec.ofNat 64 f0) (r12 : w.regs[12] = BitVec.ofNat 64 f1)
    (hf0 : f0 < 32) (hf1 : f1 < 32) (h1 : j1 < 128) (h2 : j2 < 128)
    (empty0 : memLoad m (fdAddr lm p ⟨f0,hf0⟩) 16 = 0)
    (empty1 : memLoad m (fdAddr lm p ⟨f1,hf1⟩) 16 = 0)
    (ram : w.ram = allocRam m0 q j1 j2) :
    OtherCert (Region m U) (5 + (4 + 6)) w (fun z =>
      z.pc = 0x202dde ∧ z.regs[4] = 0x123fed0 ∧ z.regs[2] = 0x123fed8 ∧ z.regs[1] = 8 ∧
      z.regs[7] = procAddr p ∧ z.regs[6] = w.regs[3] ∧
      ∃ (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (V0 V1 : BitVec 32),
        z.ram = memStore (memStore (installed (allocRam m0 q j1 j2) p f0 f1 A0 A1 F0 F1)
          0x123fed8 V0) 0x123fedc V1 ∧
        A0.toNat = j1 + 1 ∧ A1.toNat = j2 + 1 ∧ V0.toNat = f0 ∧ V1.toNat = f1) := by
  have rd : memLoad w.ram 0x123fee0 32 = BitVec.ofNat 32 j1 := by rw [ram]; exact alloc_rd1 h2
  refine (Pool.installFirst (U := U) pc bp r14 r13 hf0 empty0 rd h1).bind fun y1 ⟨p1,k1,_,A0,F0,ram1,a0,_⟩ => ?_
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
  refine (Pool.installSecond (U := U) p1 ((kk1 5 (by decide) (by decide) (by decide)).trans bp)
    ((kk1 14 (by decide) (by decide) (by decide)).trans r14)
    ((kk1 12 (by decide) (by decide) (by decide)).trans r12) hf1 empty1 wr h2).bind
    fun y2 ⟨p2,k2,A1,F1,ram2,a1,_⟩ => ?_
  have kk2 (t : Nat) (ht : t < 32) (n0 : t ≠ 0) : y2.regs[t] = y1.regs[t] :=
    k2 t ht (by simp [n0])
  refine (narrow (m := m) (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.outsA (U := U) p2 ((kk2 5 (by decide) (by decide)).trans
      ((kk1 5 (by decide) (by decide) (by decide)).trans bp))
    ((kk2 13 (by decide) (by decide)).trans ((kk1 13 (by decide) (by decide) (by decide)).trans r13))
    ((kk2 12 (by decide) (by decide)).trans ((kk1 12 (by decide) (by decide) (by decide)).trans r12))
    hf0 hf1)).weaken fun z ⟨p3,dx,cx,di,si,k3,V0,V1,ram3,v0,v1⟩ => ?_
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

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
