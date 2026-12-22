import Kernel.Proofs.ProcessPipeCallRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {j : Nat}
  {b a start : PlatformState} {p : Fin 16} {pc : Addr} {op : Form}

structure ReadCursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b start : PlatformState) (j : Nat) (x : View) (a : PlatformState) : Prop where
  atStore : AtStore (fun _ => False) w e start x a
  actual : traceWith e sig b j = a
  covered : CoveredPrefix e sig b j

theorem silentRead (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (site : SlotModel.Site pc op) (tame : StackCopy.Tame pc op)
    (rx : pc ≠ FsRun.lm.rxCopyEntryPc) (away : pc ≠ 0x20265b)
    (cur : ReadCursor w e sig b start j x a)
    (ip : x.pc = pc) (guard : op.guard x) (silent : ∀ v, (op.eval x v).write = .none) :
    Resume.PlanCost e sig (ConsumeCheck C K J w e sig b p) 1 j a
      (fun t c => ∃ v, ReadCursor w e sig b start t ((op.eval x v).apply x) c) := by
  have origin : HighCert.Origin (fun _ => False) J x pc op := .direct site
  refine followStore (i := j) (Kc := TameKcR C K e sig)
    (P := ReadRows w e sig b p)
    (R := fun t c => ∃ v, ReadCursor w e sig b start t ((op.eval x v).apply x) c)
    handler safe Direct.HighCert.Policy.none origin
    ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
    ip guard tame.1 rx cur.atStore
    (fun pause => ⟨TameKcR.pause pause avoid.nmi,ReadRows.pause pause⟩) ?_
  intro k d c o path edge h post
  obtain ⟨covered,atD,_⟩ := path.traced cur.actual cur.covered
  obtain ⟨covered',atC,_⟩ := edge.actual atD covered
  obtain ⟨_,_,_,pre,after⟩ := storeWitness h
  have zero : ((op.eval x (reading e sig op k d)).apply x).ram = x.ram := by
    change (op.eval x _).write.ram x.ram = _
    rw [silent]
    rfl
  rw [zero] at after
  have fr : Frame FsRun.Records d.cpu.external c.cpu.external := fun q hq =>
    (after q hq).trans (pre q hq).symm
  refine ⟨⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h site⟩,
    ReadRows.silent fr (fun hit => away ((h.same.pc.trans ip).symm.trans hit)),
    _,post,atC,covered'⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log,silent]
  exact fun _ _ mem => (List.not_mem_nil mem).elim

end Kernel.Proofs.Direct.SlotModel.SysTransition
