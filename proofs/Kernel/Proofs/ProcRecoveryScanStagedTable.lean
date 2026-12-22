import Kernel.Proofs.ProcRecoveryScanExact
import Kernel.Proofs.ProcRecoveryScanDecision

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure ScanRejected (s info : Addr) (z : View) : Prop where
  pc : z.pc = 0x206198
  sp : z.regs[4] = s+32
  bp : z.regs[5] = s+144
  error : z.regs[3] = negEnoexec

def scanCostG (src : Addr) (m : Ram) : Nat :=
  19 + ((loopG src m (Count.value m).toNat).1 +
    if (loopG src m (Count.value m).toNat).2 = true ∨
        (accG m (memLoad m 0x629598 64) (Count.value m).toNat).found = false then 13 else 0)

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {x y z : View}

theorem gseedA (h : Validate.Caller s ret src info x) (nz : 0 < n.toNat)
    (head : Head s src info n 0 z) (mem : z.ram = startMem s src entry n m) :
    GPrefixA s src info entry n m 0 z := by
  have ne : 0 ≠ n.toNat := by omega
  refine ⟨by rw [ite_eq_right ne]; exact head,?_,?_,Acc.empty_bounds _,
    fun _ lt => absurd lt (Nat.not_lt_zero _),?_⟩
  · rw [mem]; exact start_fixed h.localArea
  · rw [mem]; exact start_values h.localArea
  · rw [mem]; exact start_frame h.localArea

theorem giterateA (h : Validate.Caller s ret src info z) (small : n.toNat ≤ 16)
    (p : GPrefixA s src info entry n m 0 x) (i : Nat) (hi : i ≤ n.toNat) :
    Cert (loopG src m i).1 x (fun y =>
      if (loopG src m i).2 = true then End s info true y ∧ Frame (outside s) m y.ram
      else GPrefixA s src info entry n m i y) := by
  induction i with
  | zero => exact .done (by simpa [loopG] using p)
  | succ k ih =>
    cases hst : (loopG src m k).2
    · have e1 : loopG src m (k+1) =
          ((loopG src m k).1 + rowCostG src m k, decide (rowStops src m k)) := by
        simp [loopG,hst]
      rw [e1]
      refine (ih (by omega)).bind fun y q => ?_
      have q' : GPrefixA s src info entry n m k y := by simpa [hst] using q
      refine (gcycleA h small (by omega) q').weaken fun u r => ?_
      rcases r with ⟨ns,g⟩ | ⟨st,e,f⟩
      · simpa [ns] using g
      · simpa [st] using (⟨e,f⟩ : End s info true u ∧ Frame (outside s) m u.ram)
    · have e1 : loopG src m (k+1) = loopG src m k := by simp [loopG,hst]
      rw [e1]
      refine (ih (by omega)).weaken fun y q => ?_
      simp only [hst,ite_true] at q ⊢
      exact q

theorem rejectG (st : Inside Inputs s 160) {bad : Bool} (a : End s info bad z)
    (err : ¬ errors s z &&& 1#8 = 0) :
    Cert 13 z (fun u => ScanRejected s info u ∧ u.ram = z.ram) :=
  (decision st a).weaken fun u d => ⟨⟨by rw [d.pc,ite_eq_right err],d.sp,d.bp,d.error⟩,d.mem⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
