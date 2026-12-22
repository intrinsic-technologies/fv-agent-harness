import Kernel.Proofs.SlotModelCounter
import Kernel.Proofs.SlotModelDispatchAll
import Kernel.Proofs.SysTransitionTrace

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k : Nat}
  {a : PlatformState} {s : TraceStates} {ip : Addr} {i : Fin 16} {m r : Ram} {x y z u : View}

theorem CallFrame.guards (fr : CallFrame i m r) : Frame GuardBytes m r :=
  fun p hp => fr p ⟨hp.outside i,hp.input⟩

structure OrdinaryAt (s : TraceStates) (j : Nat) (i : Fin 16) (x z : View) : Prop
    extends SavedAt s j i x z where
  frame : CallFrame i x.ram z.ram
  pc : z.pc = handler (regRax (s j).cpu).toNat
  proc : z.regs[7] = procAddr i
  first : z.regs[6] = regRdi (s j).cpu
  second : z.regs[2] = regRsi (s j).cpu
  third : z.regs[1] = regRdx (s j).cpu
  extra : regRax (s j).cpu = 19 → z.regs[8] = (s j).cpu.GPR[10] ∧ z.regs[9] = (s j).cpu.GPR[8]

variable [Kernel.Proofs.NetworkConfig]

theorem Fresh.ordinaryAt (f : Fresh i x y) (o : Origin s j i ip x)
    (out : Handler y (regRax (s j).cpu).toNat 0x200cae u) (mt : Matches u z) :
    OrdinaryAt s j i x z := by
  have ram := mt.mem
  rw [out.mem] at ram
  obtain ⟨nr,di,si,dx,r10,r8⟩ := f.user _ o.regs
  obtain ⟨proc,first,second,third,extra,sp,_⟩ := out.args 0
  have rg (n : Nat) (hn : n < 32) : z.regs[n] = u.regs[n] := by rw [mt.regs]
  refine ⟨f.afterPush.serviced o (z := z) ram ((rg 4 (by decide)).trans sp) ?_ ?_ ?_,
    f.callFrame out.mem mt,mt.pc.trans out.pc,(rg 7 (by decide)).trans (proc.trans f.proc),
    (rg 6 (by decide)).trans (first.trans di),(rg 2 (by decide)).trans (second.trans si),
    (rg 1 (by decide)).trans (third.trans dx),?_⟩
  · exact (rg 3 (by decide)).trans (out.keep 3 (by decide) (by decide))
  · exact (rg 14 (by decide)).trans (out.keep 14 (by decide) (by decide))
  · exact (rg 15 (by decide)).trans (out.keep 15 (by decide) (by decide))
  · intro mm
    obtain ⟨fourth,fifth⟩ := extra (nr.trans mm)
    exact ⟨(rg 8 (by decide)).trans (fourth.trans r10),(rg 9 (by decide)).trans (fifth.trans r8)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
