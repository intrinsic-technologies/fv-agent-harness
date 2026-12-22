import Kernel.Proofs.RamfsAssemble

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x d z : View} {len : Nat}

theorem Published.finish (p : Published len x d) (pc : z.pc = 0x203b41)
    (keep : KeepsRegs [0,1,2,6,7,8] d.regs z.regs)
    (maps : Allocation.Maps ((len+4095)/4096) z.ram)
    (size : memLoad z.ram 0x226bb8 64 = bump len)
    (f : Frame (fun q => ¬ Allocation.Region q ∧ ¬ Window 0x226bb8 8 q) d.ram z.ram) :
    GuardCert 8 z (Post len x) := by
  have saved : Saved x z.ram := by
    refine p.saved.frame (f.mono ?_)
    intro q hq; unfold Allocation.Region Window at *; omega
  have high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → z.regs[j] = x.regs[j] := by
    intro j hj lo
    exact (keep j hj (by simp; omega)).trans (p.high j hj lo)
  have sp := (keep 4 (by decide) (by decide)).trans p.sp
  apply (epilogue pc sp saved high).weaken
  rintro y ⟨ip,stack,bp,bx,upper,mem⟩
  refine ⟨ip,stack,bp,bx,upper,?_,?_⟩
  · rw [mem]
    refine ⟨p.root.frame (f.mono ?_),p.secret.frame (f.mono ?_),p.key.frame (f.mono ?_),
      p.work.frame (f.mono ?_),maps,size,(f.load ?_).trans p.next,(f.load ?_).trans p.hint,
      (f.load ?_).trans p.published,p.rest.frame f (by decide) ?_⟩
    all_goals simp [Inside,Allocation.Region,Window] <;> intros <;> omega
  · rw [mem]
    refine p.frame.trans (f.mono ?_)
    intro q hq
    exact ⟨hq.2.2.2,by have := hq.2.1; unfold Window at this ⊢; omega⟩

theorem run (h : Caller len x) : GuardCert (cost len) x (Post len x) := by
  unfold cost
  refine (enter h.pc h.sp).bind fun _ e =>
    (nextSecret h e).bind fun _ s =>
      (nextKey h e s).bind fun _ k =>
        (nextWork h e s k).bind fun _ w => ?_
  have p := publish h e s k w
  apply (tail p.pc p.bp p.si p.length h.limit p.size p.maps).bind
  rintro z ⟨pc,keep,maps,size,f⟩
  exact p.finish pc keep maps size f

theorem cost_eq (len : Nat) :
    cost len = if len = 0 then 133025 else 133031 + 10 * ((len+4095)/4096) := by
  rw [cost,entryCost_eq,secretCost_eq,keyCost_eq,workCost_eq,tailCost]
  split <;> omega

end Kernel.Proofs.Direct.Ramfs
