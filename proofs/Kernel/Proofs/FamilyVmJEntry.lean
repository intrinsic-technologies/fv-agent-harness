import Kernel.Proofs.FamilyVmReject
import Kernel.Proofs.FamilyVmTick
import Kernel.Proofs.FamilyVmMunmap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep AtDispatchEntry
  GuardBytes)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x y : View} {t : TraceStates} {j n : Nat} {ip v : Addr} {Q : View → Prop}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem toJournal (h : SysTransition.History.Safe.Proof n x Q) : Registry.PC.Journal.Cert n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard safe _ ih =>
    refine .issue ⟨⟨site.original,site.mxcsr⟩,site.skip⟩ pc guard (fun q => (safe q).mono ?_) ih
    rintro p (role | files)
    · exact .inl (.inl (.inr role))
    · exact .inr files

theorem munmapRouted (o : Origin t j s ip x) (nr : regRax (t j).cpu = 20) :
    SysTransition.History.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh s x y ∧ SysTransition.Handler y 20 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2083c2 (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeMunmap
  apply AvoidCert.bind (k := 2)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail2083c2 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (k : Nat) (hk : k < 32) (other : k ∉ [4,5]) : u.regs[k] = z.regs[k] := by
    rw [regs]
    exact popped_keep z k hk other
  refine ⟨y,f,pc,?_,keep,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (20 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

omit [Kernel.Proofs.NetworkConfig] in
theorem postJ (r : Unmap.Returned s x v y) (d : DispatchFrame s x)
    (nb : v ≠ KernelObjects.Dispatch.kBlock) : Registry.PC.Journal.Cert 14 y (Posted s x v) := by
  have frame := r.effect.kept
  refine (toJournal (SysTransition.History.Safe.Reply.nonblocking (d.reply r)
    (d.stack (y := y) frame) (d.state (y := y) frame)
    (fun eq => nb (r.value.symm.trans eq)))).weaken ?_
  rintro z ⟨sched,eq⟩
  rw [r.value] at eq
  have store : Frame (offResult s) y.ram z.ram := eq.symm ▸ storeResult s y.ram v
  refine ⟨sched,?_,(r.effect.frame.mono fun _ h => h.1).trans (store.mono fun _ h => h.2),
    fun img => resultImage store (r.effect.image img),fun b => resultBrk store (r.effect.brk b)⟩
  rw [eq]
  exact WordAt.write _ _ _

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
