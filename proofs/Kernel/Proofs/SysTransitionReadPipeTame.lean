import Kernel.Proofs.SysTransitionPipeTame
import Kernel.Proofs.PrepQuietReadRing

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta countAddr headAddr consumeRam)
local notation "lm" => KernelLinkMap.pinned

variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret : Addr} {x y : View} {i p : Fin 16} {n : Nat}

theorem buffer_ringTame (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (pos : 0 < n) (size : n ≤ 4096)
    (g : Guarded false s ret (delta p) (bump n) 0 x y) :
    HighCert.ATrackT C ParkKeep D J (4+(7*n+4)) y
      (fun z => Buffered false i s ret (countAddr p) (bump n) x z ∧
        PrepCopy.Pipe.ReadPost p n y z) := by
  have pc : y.pc = 0x2025fe := g.pc.trans (ite_eq_left rfl)
  refine (PrepCopy.Pipe.readTame p n pos size pc g.bx g.ptrReg).weaken ?_
  intro z r
  have lo := st.lo
  have addr := st.words_nat
  refine ⟨⟨r.pc,⟨(r.regs 4 (by decide) (by decide)).trans g.sp,
      r.di.trans (g.proc.trans arg),r.si.trans g.va,r.dx,r.cx,?_,fun a ha => r.present a (g.keep a ha)⟩,
    (r.regs 3 (by decide) (by decide)).trans g.bx,r.count,?_⟩,r⟩
  · refine (g.frame.mono ?_).trans (r.frame.mono ?_)
    all_goals intro a ha; unfold stable Window at ha; unfold Window; omega
  · refine UserCopy.Words.frame g.words h.upper (r.frame.mono ?_)
    intro a ha
    unfold Window at ha ⊢
    omega

theorem consume_ringTame (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x20264f)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (ptr : y.regs[12] = countAddr p) (bx : y.regs[3] = bump n) :
    HighCert.ATrackT C (SysTransition.ParkKeepExcept p.val) D J 16 y (fun z => Returned s ret (bump n) x z ∧
      z.ram = consumeRam p n y.ram ∧
      Frame (fun q => ¬ Window (headAddr p).toNat 8 q) y.ram z.ram) := by
  refine HighCert.ATrackT.bind (k := 10) (PrepCopy.Pipe.consumeTame p n pc bx ptr) ?_
  intro u a
  have saved : Direct.UserCopy.Words (s+8) ret x u.ram := by
    refine UserCopy.Words.frame words h.upper (a.frame.mono ?_)
    intro q hq
    have lo := st.lo
    have addr := st.words_nat
    have fromPipe := PrepCopy.Pipe.head_nat p
    unfold Window at hq ⊢
    omega
  have tail := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value h
    ((a.regs 4 (by decide) (by decide)).trans sp) saved
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success a.pc)
  refine (HighCert.ATrackT.ofStack tail fun q hq => park_kstack q hq.1).weaken ?_
  rintro z ⟨back,mem⟩
  rw [a.regs 3 (by decide) (by decide),bx] at back
  exact ⟨back,mem.trans a.ram,by rw [mem]; exact a.frame⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
