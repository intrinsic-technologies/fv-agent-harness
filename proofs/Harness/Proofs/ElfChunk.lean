import Harness.Proofs.ElfSpill

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

variable {f : Body .load} {file : FileData} {savedIndex : Word} {z : Prop}

def ChunkSize (offset size : Word) :=
  0 < size.toNat ∧ offset.toNat + size.toNat < 2^64

theorem ChunkSize.move {v : Word} (size : ChunkSize off w) (eq : v = w) :
    ChunkSize off v := eq.symm ▸ size

theorem remainingSize (x y : Word) (skip : condHolds 6 (cmpSpec x y) ≠ true) :
    ChunkSize y (x-y) := by
  have cf : (cmpSpec x y).CF = decide (x.toNat < y.toNat) := rfl
  rw [condHolds_6,cmpSpec_ZF,cf] at skip
  have nlt : ¬ x.toNat < y.toNat := fun lt => skip (by rw [decide_eq_true lt]; rfl)
  have ne : x.toNat ≠ y.toNat := by
    intro eq
    apply skip
    rw [BitVec.eq_of_toNat_eq eq,beq_self_eq_true,Bool.or_true]
  have hi := x.isLt
  unfold ChunkSize
  rw [BitVec.toNat_sub]
  omega

theorem memoryLeft (o : Ordinary r) (h : Reached r k root 0x2063aa)
    (skip : cc (stage r (k+1)) 6 ≠ true) : ChunkSize (R r k 15) (R r (k+1) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063ad
    (sub_r64_r64_effect_step 0x2063aa 0x4d 0xfe (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2063aa 0x4d 0xfe (by decide) rfl)
    h.pc b2063aa rfl rfl
  have flagsEq : flags (stage r (k+1)) = cmpSpec (R r k 14) (R r k 15) := by
    rw [(Fetched.result edge o).next o]
    exact exactFlags e.flags
  rw [cc,flagsEq] at skip
  exact (remainingSize _ _ skip).move ((Fetched.regs edge o 14).trans e.writes)

theorem fileLeft (o : Ordinary r) (h : Reached r k root 0x2063e9)
    (skip : cc (stage r (k+1)) 6 ≠ true) : ChunkSize (R r k 15) (R r (k+1) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063ec
    (sub_r64_r64_effect_step 0x2063e9 0x4c 0xfb (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2063e9 0x4c 0xfb (by decide) rfl)
    h.pc b2063e9 rfl rfl
  have flagsEq : flags (stage r (k+1)) = cmpSpec (R r k 3) (R r k 15) := by
    rw [(Fetched.result edge o).next o]
    exact exactFlags e.flags
  rw [cc,flagsEq] at skip
  exact (remainingSize _ _ skip).move ((Fetched.regs edge o 3).trans e.writes)

theorem pageOffset (o : Ordinary r) (h : Reached r k root 0x2063cf) :
    (R r (k+1) 3).toNat < 4096 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063d5
    (and_r32_imm32_effect_step 0x2063cf 0xe3 0xfff rfl rfl)
    (and_r32_imm32_effect_exact 0x2063cf 0xe3 0xfff rfl rfl)
    h.pc b2063cf rfl rfl
  have eq : R r (k+1) 3 = (((R r k 3).setWidth 32 &&& 4095).setWidth 64) :=
    (Fetched.regs edge o 3).trans e.writes
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_and,show (4095 : BitVec 32).toNat = 4095 from rfl]
  have : ((R r k 3).setWidth 32).toNat &&& 4095 ≤ 4095 := Nat.and_le_right
  omega

theorem pageLength (o : Ordinary r) (h : Reached r k root 0x2063d5) :
    R r (k+1) 13 = 4096 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063db
    (mov_r32_imm32_rex_effect_step 0x2063d5 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1000)
    (mov_r32_imm32_rex_effect_exact 0x2063d5 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1000)
    h.pc b2063d5 rfl rfl
  exact (Fetched.regs edge o 13).trans e.writes

theorem pageLeft (o : Ordinary r) (h : Reached r k root 0x2063db)
    (len : R r k 13 = 4096) (lt : (R r k 3).toNat < 4096) :
    0 < (R r (k+1) 13).toNat := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063de
    (sub_r64_r64_effect_step 0x2063db 0x49 0xdd (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2063db 0x49 0xdd (by decide) rfl)
    h.pc b2063db rfl rfl
  have eq : R r (k+1) 13 = R r k 13 - R r k 3 := (Fetched.regs edge o 13).trans e.writes
  rw [eq,len,BitVec.toNat_sub,show (4096 : Word).toNat = 4096 from rfl]
  omega

theorem chooseMemory (o : Ordinary r) (h : Reached r k root 0x2063e1)
    (cmp : flags (stage r k) = cmpSpec (R r k 13) (R r k 14))
    (left : ChunkSize off (R r k 14)) (pos : 0 < (R r k 13).toNat) :
    ChunkSize off (R r (k+1) 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063e5
    (cmov_r64_r64_effect_step 0x2063e1 3 0x4d (by decide) 0xee rfl (cc (stage r k) 3))
    (cmov_r64_r64_effect_exact 0x2063e1 3 0x4d (by decide) 0xee rfl (cc (stage r k) 3))
    ⟨h.pc,rfl⟩ b2063e1 rfl rfl
  have eq : R r (k+1) 13 = if cc (stage r k) 3 then R r k 14 else R r k 13 :=
    (Fetched.regs edge o 13).trans e.writes
  rw [eq,cc,cmp,condHolds_3]
  have cf : (cmpSpec (R r k 13) (R r k 14)).CF =
      decide ((R r k 13).toNat < (R r k 14).toNat) := rfl
  rw [cf]
  split
  · exact left
  · rename_i h
    have lt : (R r k 13).toNat < (R r k 14).toNat := by
      apply Decidable.byContradiction
      intro bad
      exact h (by rw [decide_eq_false bad]; rfl)
    unfold ChunkSize at *
    omega

theorem chooseFile (o : Ordinary r) (h : Reached r k root 0x2063f1)
    (cmp : flags (stage r k) = cmpSpec (R r k 13) (R r k 3))
    (left : ChunkSize off (R r k 13)) (pos : 0 < (R r k 3).toNat) :
    ChunkSize off (R r (k+1) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2063f5
    (cmov_r64_r64_effect_step 0x2063f1 2 0x49 (by decide) 0xdd rfl (cc (stage r k) 2))
    (cmov_r64_r64_effect_exact 0x2063f1 2 0x49 (by decide) 0xdd rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ b2063f1 rfl rfl
  have eq : R r (k+1) 3 = if cc (stage r k) 2 then R r k 13 else R r k 3 :=
    (Fetched.regs edge o 3).trans e.writes
  rw [eq,cc,cmp,condHolds_2]
  have cf : (cmpSpec (R r k 13) (R r k 3)).CF =
      decide ((R r k 13).toNat < (R r k 3).toNat) := rfl
  rw [cf]
  split
  · exact left
  · rename_i h
    simp only [decide_eq_true_eq] at h
    unfold ChunkSize at *
    omega

end JobChannel.HTTPS.Agent.Low.ElfExec
