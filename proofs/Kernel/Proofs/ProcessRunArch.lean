import Kernel.Proofs.ProcessRunArchSites
import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.ProcessRunGetpid

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def ArchPrctlOk (code addr : Addr) : Prop := code = 0x1002 ∧ addr >>> 47 = 0

instance (code addr : Addr) : Decidable (ArchPrctlOk code addr) := by
  unfold ArchPrctlOk
  infer_instance

theorem ArchPrctlOk.low {code addr : Addr} (h : ArchPrctlOk code addr) :
    addr.toNat < 2^47 := by
  have eq := congrArg BitVec.toNat h.2
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at eq
  change addr.toNat / 2^47 = 0 at eq
  omega

def FsBound (m : Ram) (i : Fin 16) : Prop :=
  (memLoad m (fieldAddr i 736) 64).toNat < 2^47

def FsBytes (i : Fin 16) := Window (0x20d210 + 912*i.val + 736) 8

variable {m n : Ram} {i j : Fin 16} {addr : Addr} {x : View}

theorem FsBound.frame (h : FsBound m i) (f : Frame (FsBytes i) m n) : FsBound n i := by
  have inside : Inside (FsBytes i) (fieldAddr i 736) 8 := by
    unfold Inside FsBytes
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  unfold FsBound
  rw [f.load (n := 64) inside]
  exact h

theorem FsBound.write (h : addr.toNat < 2^47) :
    FsBound (memStore m (fieldAddr i 736) addr) i := by
  unfold FsBound
  rw [word64_at]
  exact h

theorem ip2013c5 : Site 0x2013c5 (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2013cc : Site 0x2013cc (UserMap.imul32Imm32 0xc7 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

def archCost (rs : Regs) := if rs[6] = 0x1002 then 6 else 3

structure ArchCheck (rs : Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = if ArchPrctlOk rs[6] rs[2] then 0x2013b9 else 0x2013e9
  ax : y.regs[0] = 0xffffffffffffffea
  keep : KeepsRegs [0,1] rs y.regs
  ram : y.ram = m

theorem archCheck (rs : Regs) (fl : Addr) (m : Ram) :
    Cert (archCost rs) ⟨0x2013a0,rs,fl,m⟩ (ArchCheck rs m) := by
  by_cases code : rs[6] = 0x1002
  · rw [archCost,ite_eq_left code]
    process_arch_code [BitVec.add_assoc]
    apply Cert.atPc (pc := 0x2013b0)
    · simp [code]
      decide
    process_arch_base [BitVec.add_assoc]
    apply Cert.done
    refine ⟨?_,by simp,?_,rfl⟩
    · change (if !(rs[2] >>> 47 == 0#64) then 0x2013e9 else 0x2013b9) = _
      by_cases low : rs[2] >>> 47 = 0#64
      · have ok : ArchPrctlOk rs[6] rs[2] := ⟨code,low⟩
        rw [ite_eq_left ok,low]
        decide
      · have bad : ¬ ArchPrctlOk rs[6] rs[2] := fun h => low h.2
        rw [ite_eq_right bad,beq_eq_false_iff_ne.mpr low]
        rfl
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep.1,Ne.symm keep.2]
  · rw [archCost,ite_eq_right code]
    process_arch_code [BitVec.add_assoc]
    apply Cert.done
    refine ⟨?_,by simp,?_,rfl⟩
    · have bad : ¬ ArchPrctlOk rs[6] rs[2] := fun h => code h.1
      change (if condHolds 5 (cmpSpec rs[6] 0x1002) then 0x2013e9 else 0x2013b0) = _
      rw [ite_eq_right bad,neq_branch,beq_eq_false_iff_ne.mpr code]
      rfl
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep.1]

structure ArchReturn (rs : Regs) (m : Ram) (result : Addr) (y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = result
  keep : KeepsRegs [0,1,2,4,7] rs y.regs
  ram : y.ram = m

structure ArchStored (rs : Regs) (m : Ram) (i : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x2013d2
  ax : y.regs[0] = bump i.val
  keep : KeepsRegs [0,1,7] rs y.regs
  ram : y.ram = memStore m (fieldAddr i 736) rs[2]
  bound : FsBound y.ram i

end Kernel.Proofs.Direct.ProcessRun
