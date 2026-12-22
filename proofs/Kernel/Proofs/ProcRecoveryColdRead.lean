import Kernel.Proofs.ProcRecoveryColdAreas
import Kernel.Proofs.JournalBlocks

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader NicExec LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Rd64
open Kernel.Proofs.Direct.ProcRecovery.Rd64
variable {s ret a : Addr} {x : View}

theorem run (h : Caller s ret a x) (low : 0x62a9dc ≤ s.toNat) : GuardCert 5 x (Post s ret a x) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have top : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega, h.stack.2.1, fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have saved : Inside Inputs s 8 := top.mono fun _ => .inl
  have second : Inside Inputs (s + 8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have get : memLoad (memStore x.ram s x.regs[5]) (s + 8) 64 = ret := by
    rw [read_past _ _ _ _ _ ?_, h.fetch]
    have limit := h.stack.1
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have past : memLoad (memStore x.ram s x.regs[5]) a 64 = memLoad x.ram a 64 :=
    read_past x.ram s x.regs[5] a 64 h.apart
  apply GuardCert.atPc h.pc
  refine Cold.store ip206240 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [off]; exact top
  · rw [off]; exact bound top low
  journal_direct_step ip206241 with []
  journal_wide_step ip206244 with []
  · rw [h.arg]; exact h.area
  journal_direct_step ip206247 with []
  · rw [off]; exact saved
  refine GuardCert.retTo ip206248 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,off] using second
  · simpa [View.sp,View.reg,off] using get
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp [View.put,View.sp,View.reg,off,BitVec.add_assoc]
  · simp [View.put,off,h.arg,past]
  · intro j hj keep
    simp at keep
    obtain ⟨na,sp⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,off,word64_at]
    · simp [View.put,Ne.symm sp,Ne.symm bp,Ne.symm na]
  · simp [off]

theorem atCall (site : ReadAt ret a) (low : 0x123fe10 ≤ s.toNat)
    (high : s.toNat ≤ 0x123fec0)
    (pc : x.pc = 0x206240) (sp : x.regs[4] = s + 8)
    (arg : x.regs[7] = a) (fetch : memLoad x.ram (s + 8) 64 = ret) :
    GuardCert 5 x (Post s ret a x) := by
  have within : 0x629580 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x629940 := by
    cases site with
    | offset | entry => decide
    | segment i =>
      have addr := addr_sum (0x6295c0 : Addr) (56 * i.val)
        (by simp only [BitVec.reduceToNat]; omega)
      simp only [BitVec.reduceToNat] at addr
      rw [BitVec.toNat_add, addr]
      simp only [BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  refine Cold.Rd64.run ⟨pc,sp,arg,?_,?_,?_,?_,fetch⟩ (by omega)
  · exact ⟨by omega, by omega, fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  · exact ⟨by omega, by omega, fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  · unfold Separate
    omega
  · cases site <;> decide

end Rd64

namespace Check
open Kernel.Proofs.Direct.ProcRecovery.Check
variable {s ph size : Addr} {x y : View}

theorem accept (h : Caller s ph size x) (a : Active s x y)
    (pc : y.pc = 0x2062a4) (len : y.regs[1] = phMemsz x.ram ph)
    (va : y.regs[6] = phVa x.ram ph) :
    GuardCert 5 y (Post s ph x true) := by
  have dst := (a.regs 2 (by decide) (by decide)).trans h.dst
  have put : Inside Workspace (s + 32) 8 := h.stack.sub 32 8 (by decide)
  apply GuardCert.atPc pc
  journal_reg_step ip2062a4 with [len,va]
  refine Cold.store ip2062a7 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_wide
  · rw [dst]; exact put
  · have := h.low
    have := h.high
    rw [dst]
    exact bound put (by have pos : (s+32).toNat = s.toNat+32 := addr_sum s 32 (by omega); omega)
  journal_direct_step ip2062aa with []
  apply Cold.Check.restore h
  refine ⟨rfl,?_,a.regs.trans ?_,?_,?_⟩
  · simpa using a.sp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1]
  · simp [returned,endVal,a.mem,dst]
  · simp [Form.xor_self]

end Check

namespace Source
open Kernel.Proofs.Direct.ProcRecovery.Source
variable {s src off : Addr} {n : Nat} {x : View}

theorem enter (h : Caller s src off n x) : GuardCert 7 x (Entered s src x) := by
  have p : x.regs[4] - 8#64 = s + 16#64 := by rw [h.sp]; bv_omega
  have q : s + 16#64 - 8#64 = s + 8#64 := by bv_omega
  have r : s + 8#64 - 8#64 = s := BitVec.add_sub_cancel _ _
  have top : Inside Workspace s 8 := ⟨by have := h.high; omega,h.stack.2.1,
    fun u lo hi => h.stack.2.2 u lo (by omega)⟩
  have nz : bump n ≠ 0 := by
    intro he
    have v := congrArg BitVec.toNat he
    have := h.pos
    have := h.limit
    rw [bump,addr_nat (by omega)] at v
    change n = 0 at v
    omega
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have cold := bound h.stack (by have := h.low; omega)
  apply GuardCert.atPc h.pc
  refine Cold.store ip2061b0 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [p]; exact h.stack.sub 16 8 (by decide)
  · rw [p]; exact cold.sub 16 8 (by decide)
  journal_direct_step ip2061b1 with []
  refine Cold.store ip2061b4 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [p,q]; exact h.stack.sub 8 8 (by decide)
  · rw [p,q]; exact cold.sub 8 8 (by decide)
  refine Cold.store ip2061b5 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [p,q,r]; exact top
  · rw [p,q,r]; exact bound top (by have := h.low; omega)
  journal_reg_step ip2061b6 with [p,q,r,h.cx]
  journal_direct_jcc ip2061b9 to 0x206237 else 0x2061bb
  simp only [form,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte]
  journal_wide_step ip2061bb with []
  · rw [h.di]; exact h.desc.1.sub 16 8 (by decide)
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simpa [h.di,ProcRecovery.Source.pushed] using h.readSize
  · intro j hj keep
    simp at keep
    obtain ⟨ax,sp,bp⟩ := keep
    simp [Ne.symm ax,Ne.symm sp,Ne.symm bp]

end Source

elf_guard Table.start
boundary_direction ProcRecovery.Cold.Table.start
elf_guard Table.afterRead
boundary_direction ProcRecovery.Cold.Table.afterRead
elf_guard Source.prepare
boundary_direction ProcRecovery.Cold.Source.prepare
elf_guard Scan.accepted
boundary_direction ProcRecovery.Cold.Scan.accepted
elf_guard Scan.fetch
boundary_direction ProcRecovery.Cold.Scan.fetch

end Kernel.Proofs.Direct.ProcRecovery.Cold
