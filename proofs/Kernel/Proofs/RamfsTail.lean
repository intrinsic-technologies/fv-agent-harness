import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsTailLimit
import Kernel.Proofs.RamfsTailExit

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def tailCost (len : Nat) : Nat :=
  if len = 0 then 6 else 6 + (5 + (10 * ((len+4095)/4096) + 1))

theorem tail {x : View} {len : Nat} (pc : x.pc = 0x203ad7)
    (bp : x.regs[5] = 0x123ffd0) (si : x.regs[6] = 2)
    (saved : memLoad x.ram 0x123ff98 64 = bump len) (hi : len ≤ 0x800000)
    (zero : memLoad x.ram 0x226bb8 64 = 0) (maps : Allocation.Maps 0 x.ram) :
    GuardCert (tailCost len) x (fun y => y.pc = 0x203b41 ∧
      KeepsRegs [0,1,2,6,7,8] x.regs y.regs ∧ Allocation.Maps ((len+4095)/4096) y.ram ∧
      memLoad y.ram 0x226bb8 64 = bump len ∧
      Frame (fun p => ¬ Allocation.Region p ∧ ¬ Window 0x226bb8 8 p) x.ram y.ram) := by
  by_cases z : len = 0
  · subst len
    apply (sizeLimit pc bp saved hi).weaken
    rintro y ⟨ip,_,keep,ram⟩
    rw [ram]
    exact ⟨ip,keep.mono (by decide),maps,zero,.refl _⟩
  rw [tailCost,ite_eq_right z]
  refine (sizeLimit pc bp saved hi).bind ?_
  rintro y ⟨ip,ax,keep,ram⟩
  rw [ite_eq_right z] at ip
  have sy := (keep 6 (by decide) (by decide)).trans si
  refine (setupBlocks ip ax sy hi).bind ?_
  rintro v ⟨pv,idx,cnt,off,kv,mv⟩
  have hm : Allocation.Maps 0 v.ram := by
    rw [mv,ram]
    exact maps
  refine (guardedBlocks (n := (len+4095)/4096) (by omega) (by omega) pv idx cnt off hm).bind ?_
  rintro a ⟨pa,ka,ma,fa⟩
  have value := (ka 0 (by decide) (by decide)).trans ((kv 0 (by decide) (by decide)).trans ax)
  have offset := (ka 6 (by decide) (by decide)).trans off
  apply (setLength pa value offset).weaken
  rintro u ⟨pcu,regu,memu⟩
  rw [regu,memu]
  have frame : Frame (fun p => ¬ Window 0x226bb8 8 p) a.ram
      (memStore a.ram 0x226bb8 (bump len)) :=
    away _ 0x226bb8 _ (by decide) (fun _ h disjoint => disjoint h)
  refine ⟨pcu,(keep.mono (by decide)).trans ((kv.mono (by decide)).trans (ka.mono (by decide))),
    ma.frame (frame.mono ?_),word64_at _ _ _,?_⟩
  · unfold Allocation.Region Window
    omega
  · rw [mv,ram] at fa
    exact (fa.mono fun _ h => h.1).trans (frame.mono fun _ h => h.2)

end Kernel.Proofs.Direct.Ramfs
