import Kernel.Proofs.EntryRestoreRepForms
import Kernel.Proofs.Access

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

inductive Op where
  | q | b

def Op.bytes : Op → List UInt8
  | .q => [0xf3,0x48,0xab]
  | .b => [0xf3,0xaa]

def Op.pcs : Op → List Nat
  | .q => [0x200206,0x200268,0x20036e,0x208bf1,0x208c30]
  | .b => [0x20024b]

def Op.bits : Op → Nat
  | .q => 64
  | .b => 8

def Op.width (k : Op) := k.bits / 8

variable {σ : Type}

def nextIP (k : Op) (s : X86.State σ) := BitVec.add s.RIP (BitVec.ofNat 64 k.bytes.length)

def stage (k : Op) (s : X86.State σ) :=
  { afterFetches (beforeFetch (clearResumeFlag s)) (k.bytes.length + 1) with Next_IP := nextIP k s }

def value (k : Op) (s : X86.State σ) := (regRax s).setWidth k.bits

variable [PhysicalMemory σ]

def iteration (k : Op) (p : Addr) (s : X86.State σ) :=
  { dataAccess (stage k s) "store" with
    external := memStore s.external p (value k s)
    GPR := Vector.set (Vector.set s.GPR 7 (regRdi s + BitVec.ofNat 64 k.width)) 1 (regRcx s - 1#64 : Addr)
    Repeat_String_Operation := (regRcx s - 1 != 0) }

def result (k : Op) (p : Addr) (s : X86.State σ) :=
  { iteration k p s with RIP := if regRcx s - 1 = 0 then nextIP k s else s.RIP }

theorem stepIteration (k : Op) (p : Addr) (s : X86.State σ) :
    X86Proofs.repCount (stored p k.bits (stage k s)) = iteration k p s := by
  simp [X86Proofs.repCount,stored,Operand.read,Operand.write,mergeGPR_64,gprIndex,
    Vector.getElem_set,iteration,regRax,regRdi,regRcx,value,Op.width,dataAccess,stage,
    beforeFetch,resetStepFields,afterFetches,clearResumeFlag]
  repeat' first | apply And.intro | rfl | exact (Bool.not_not (regRcx s - 1#64 == 0#64)).symm

theorem finish (k : Op) (p : Addr) (s : X86.State σ) (msr : s.«MSRLIST::In_Process» = false) :
    finishStep (iteration k p s) = result k p s := by
  have take : (!(iteration k p s).Branch_Taken && !(iteration k p s).Repeat_String_Operation &&
      !(iteration k p s).«MSRLIST::In_Process») = decide (regRcx s - 1 = 0) := by
    change (!false && !(regRcx s - 1 != 0) && !s.«MSRLIST::In_Process») = _
    by_cases last : regRcx s - 1 = 0
    · rw [last,msr] <;> rfl
    · have more : (regRcx s - 1 != 0) = true := bne_iff_ne.mpr last
      rw [more,msr,decide_eq_false last] <;> rfl
  rw [finishStep,take,result]
  by_cases last : regRcx s - 1 = 0
  · rw [ite_eq_left (decide_eq_true last),ite_eq_left last]
    rfl
  · rw [ite_eq_right (by simpa using last : ¬ decide (regRcx s - 1 = 0) = true),ite_eq_right last]
    rfl

theorem pinned (k : Op) (pc : Addr) (h : pc.toNat ∈ k.pcs) : Encoded pc k.bytes := by
  have base : ∀ n ∈ k.pcs, Encoded (BitVec.ofNat 64 n) k.bytes := by
    cases k <;> simp only [Op.pcs, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro n hn
    · rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · subst n
      decide +kernel
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using base _ h

end Kernel.Proofs.Direct.EntryRestore.Rep
