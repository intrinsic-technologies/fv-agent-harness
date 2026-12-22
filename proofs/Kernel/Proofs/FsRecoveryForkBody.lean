import Kernel.Proofs.FsRecoveryForkBranch
import Kernel.Proofs.RandomRunDec

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "lm" => KernelLinkMap.pinned
variable {x : View} {p c : Fin 16} {d : Fin 32}

theorem ip208669 : Site 0x208669 (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem dec_index (j : Nat) (hj : j < 128) :
    ((BitVec.ofNat 32 (j+1) - 1#32).setWidth 64) = BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add]
  have eq : BitVec.ofNat 32 j + BitVec.ofNat 32 1 - 1#32 = BitVec.ofNat 32 j := by
    exact BitVec.add_sub_cancel _ _
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem triple (j : Nat) :
    BitVec.ofNat 64 j + (BitVec.ofNat 64 j <<< 1) = BitVec.ofNat 64 (3*j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 j + BitVec.ofNat 64 j * BitVec.ofNat 64 2 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,show j+j*2 = 3*j by omega]

theorem address {j : Nat} (hj : j < 128) (pc : x.pc = 0x208669)
    (rcx : x.regs[1] = BitVec.ofNat 64 (j+1)) :
    Cert 2 x (fun y => y.pc = 0x20866f ∧ y.regs[1] = BitVec.ofNat 64 (3*j) ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  reg_step ip208669 with [RandomRun.dec32,RandomRun.dec_value,rcx]
  reg_step ip20866b with [RandomRun.dec_value]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [dec_index j hj,triple]
  · intro i hi free
    have ne : 1 ≠ i := fun h => free (by simp [h])
    simp [ne]

structure Updated (x : View) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20863b
  regs : KeepsRegs [1] x.regs y.regs
  ram : y.ram = m

theorem addRef {n : Nat} (bound : n ≤ 128)
    (pc : x.pc = if n = 0 then 0x20863b else 0x208669)
    (rcx : x.regs[1] = BitVec.ofNat 64 n) :
    Cert (if n = 0 then 0 else 4) x (Updated x (bump x.ram n)) := by
  cases n with
  | zero => exact .done ⟨pc,.refl _ _,rfl⟩
  | succ j =>
    have hj : j < 128 := bound
    refine (address hj pc rcx).bind (m := 2) ?_
    rintro y ⟨ip,offset,keep,ram⟩
    apply (increment hj ip offset).weaken
    rintro z ⟨out,regs,write⟩
    exact ⟨out,regs.symm ▸ keep,write.trans (congrArg (fun m => bump m (j+1)) ram)⟩

def copyCost (v : BitVec 32) : Nat := 2 + (3 + if number v = 0 then 0 else 4)

theorem unmarked (diff : p ≠ c) (bound : number (entry x.ram p d) ≤ 128)
    (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    Cert (copyCost (entry x.ram p d)) x
      (Updated x (bump (memStore x.ram (fdAddr lm c d) (entry x.ram p d))
        (number (entry x.ram p d)))) := by
  refine (copy pc index src dst).bind (m := 3 + if number (entry x.ram p d) = 0 then 0 else 4) ?_
  intro y hy
  have src' := (hy.regs 6 (by decide) (by decide)).trans src
  have index' := (hy.regs 0 (by decide) (by decide)).trans index
  have eq : entry y.ram p d = entry x.ram p d := by
    rw [hy.ram, store_entry, ite_eq_right (fun h => diff h.1)]
  have looked := lookup hy.pc index' src'
  rw [eq] at looked
  refine looked.bind (m := if number (entry x.ram p d) = 0 then 0 else 4) ?_
  intro z hz
  apply (addRef bound hz.pc hz.rcx).weaken
  intro t ht
  refine ⟨ht.pc,hy.regs.trans (hz.regs.trans ht.regs),?_⟩
  rw [ht.ram,hz.ram,hy.ram]

def bodyCost (v : BitVec 32) : Nat :=
  2 + if v.extractLsb' 16 8 &&& 2 = 0 then copyCost v else 1

theorem body (diff : p ≠ c) (bound : number (entry x.ram p d) ≤ 128)
    (pc : x.pc = 0x208644) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    Cert (bodyCost (entry x.ram p d)) x (Updated x (forkStep x.ram p c d)) := by
  unfold bodyCost
  apply (select pc index src).bind
  rintro y ⟨ip,regs,ram⟩
  have index' : y.regs[0] = BitVec.ofNat 64 d.val := by rw [regs,index]
  have dst' : y.regs[7] = proc lm c := by rw [regs,dst]
  by_cases h : (entry x.ram p d).extractLsb' 16 8 &&& 2 = 0
  · rw [ite_eq_left h] at ip ⊢
    have src' : y.regs[6] = proc lm p := by rw [regs,src]
    have b : number (entry y.ram p d) ≤ 128 := by rw [ram]; exact bound
    have u := unmarked diff b ip index' src' dst'
    rw [ram] at u
    apply u.weaken
    intro z hz
    refine ⟨hz.pc,?_,?_⟩
    · rw [← regs]
      exact hz.regs
    · rw [hz.ram,forkStep,inherited,ite_eq_left h]
  · rw [ite_eq_right h] at ip ⊢
    apply (clear ip index' dst').weaken
    rintro z ⟨out,keep,write⟩
    refine ⟨out,?_,?_⟩
    · rw [keep,regs]
      exact .refl _ _
    · rw [write,ram,forkStep,inherited,ite_eq_right h]
      rfl

end Kernel.Proofs.Direct.FsRecovery.Fork
