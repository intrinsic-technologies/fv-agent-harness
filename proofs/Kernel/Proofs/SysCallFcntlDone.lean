import Kernel.Proofs.FsRecoverySysClosePlan
import Kernel.Proofs.ColdGuardSlotFcntlPlan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerAt AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

def Outside (i : Fin 16) (q : Addr) : Prop :=
  Inputs q ∧ SysTransition.OutsideCall i q ∧ ¬ (0x1220000 ≤ q.toNat ∧ q.toNat < 0x1240000) ∧
    ¬ Window (0x20d210 + 912 * i.val + 776) 128 q ∧ ¬ (0x211d60 ≤ q.toNat ∧ q.toNat < 0x212960)

variable {w : InitialWorld} {e : PlatformEnv} {t : TraceStates} {k : Nat} {i : Fin 16} {ip ret : Addr}
  {u x y z v : View} {c : PlatformState}

theorem toEntry (fresh : Fresh i u y) (h : SysTransition.Handler y 29 0x200cae x) (mt : Matches x z) :
    Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) u.ram z.ram := by
  apply Frame.trans (m' := y.ram)
  · exact fresh.frame.mono fun _ hq => hq.2
  apply Frame.trans (m' := x.ram)
  · rw [h.mem,SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    exact hq.2.2.1 ⟨by omega,by omega⟩
  · exact mt.mem.mono fun _ hq => hq.1

theorem afterUpdates {r : Ram} {act : Action} (upd : Updates z i ret r act) :
    Frame (Outside i) z.ram r := by
  have hi := i.isLt
  refine upd.inputs.mono ?_
  intro q hq
  refine ⟨hq.1,?_⟩
  cases upd.change with
  | reply => trivial
  | setfd src =>
    have sm := src.small
    have base := slot_nat i src.small
    have flag := flag_nat i src.small
    change q ≠ flagAddr i z.regs[6]
    intro eq
    rw [eq] at hq
    exact hq.2.2.2.1 (by unfold Window; omega)
  | dup d src found =>
    have small := found.upper
    have sm : d.toNat < 32 := small
    have addr := slot_nat i small
    have ref := ref_nat src.valid
    have hn := src.valid.2
    have lo := src.stack.lower
    have up := src.stack.upper
    obtain ⟨_,_,stk,fd,tbl⟩ := hq
    refine ⟨fun w => stk ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩,
      fun w => tbl ⟨by unfold Window at w; omega,by unfold Window at w; omega⟩,
      fun w => fd (by unfold Window at w ⊢; omega)⟩

theorem afterHandler (sched : Scheduled z i 0x200cae v) :
    Frame (Outside i) z.ram v.ram :=
  afterUpdates sched.toUpdates

theorem afterStore (m : Ram) (r : Addr) :
    Frame (Outside i) m (memStore m (SysTransition.raxCell i) r) := by
  have ra := SysTransition.rax_nat i
  have st := procTF_nat i
  intro q hq
  apply (Kernel.Proofs.KernelObjects.FdPipe.Linked.store_frame m (SysTransition.raxCell i) r (by omega)).outside
  simp only [outside_cons,outside_nil]
  have call := hq.2.1.1
  unfold OutsideTF Window at call
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem tablesAt (fresh : Fresh i u y) (h : SysTransition.Handler y 29 0x200cae x)
    (mt : Matches x (view c)) (rt : RuntimeTables w u.ram) (rd : Ready w e c) :
    RuntimeTables w c.cpu.external := by
  apply rt.fields ((toEntry fresh h mt).mono fun _ hp =>
    ⟨Records.input (Kernel.Proofs.Direct.FsRun.TableBytes.records hp),FsRecovery.SysClose.tables_outside hp i⟩)
  intro p lo hi _
  exact rd.present p (Records.input ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
