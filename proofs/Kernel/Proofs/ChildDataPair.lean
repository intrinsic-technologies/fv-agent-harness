import Kernel.Proofs.FamilyWait4RxCheckCode
import Kernel.Proofs.ChildDataEffect
import Kernel.Proofs.ProcessPipeCallWriteLoop
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Kernel.Proofs.Direct.ChildData.Wide
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (storeWitness tailAt recordsQuiet)

def Coupled (p : Fin 16) (n : Nat) (m : Ram) (t : Nat) (a c : PlatformState) (o : StepObs) : Prop :=
  Effect p n m t a c o ∧ SlotModel.SysTransition.WriteEffect p n m t a c o

section Stores
variable {p : Fin 16} {n : Nat} {m : Ram} {t : Nat} {a c : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Coupled.put {i : Nat} {r : Ram} {v : BitVec 8}
    (priv : a.cpu.CPL = 0) (pc : a.cpu.RIP = 0x2028a2) (lt : i < n)
    (written : Pipe.WriteBytes p m i r) (pre : Frame FsRun.Records r a.cpu.external)
    (post : Frame FsRun.Records (memStore r (tailAt m p i) v) c.cpu.external) :
    Coupled p n m t a c o :=
  ⟨.put priv pc lt written pre post,.put priv pc lt written pre post⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Coupled.raise {r : Ram}
    (priv : a.cpu.CPL = 0) (pc : a.cpu.RIP = 0x2028b4) (reg : a.cpu.GPR[0] = Pipe.countAddr p)
    (written : Pipe.WriteBytes p m n r) (pre : Frame FsRun.Records r a.cpu.external)
    (post : Frame FsRun.Records (Pipe.writeRam p n m r) c.cpu.external) :
    Coupled p n m t a c o :=
  ⟨.raise priv pc reg written pre post,.raise priv pc reg written pre post⟩
end Stores

copy_replay Kernel.Proofs.ChildDataJointReplay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteEffect => Kernel.Proofs.Direct.ChildData.Wide.Coupled
] in Kernel.Proofs.Direct.SlotModel.SysTransition.WriteCode.issue
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteCode.asX

open Kernel.Proofs.ChildDataJointReplay.Kernel.Proofs.Direct.SlotModel.SysTransition (WriteCode)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {n k : Nat} {p : Fin 16}
  {pc : Addr} {op : Form} {Q : View → Prop} {m : Ram}

theorem silent (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : SlotModel.StackCopy.Tame pc op)
    (away : SlotModel.StackCopy.awayEntries pc = true)
    (notHead : pc ≠ 0x20265b) (skip : ∀ v, (op.eval x v).write = .none)
    (next : ∀ sample, WriteCode w C K D J e sig p n m k ((op.eval x sample).apply x) Q) :
    WriteCode w C K D J e sig p n m (k+1) x Q := by
  refine WriteCode.issue site ip guard tame away ?_ ?_ next
  · intro v
    rw [skip]
    exact Pipe.silentOK
  intro t a c o h
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have zero : ((op.eval x (reading e sig op t a)).apply x).ram = x.ram := by
    change (op.eval x _).write.ram x.ram = _
    rw [skip]
    rfl
  rw [zero] at post
  have fr : Frame FsRun.Records a.cpu.external c.cpu.external :=
    fun q hq => (post q hq).trans (pre q hq).symm
  refine ⟨.still fr,.still ?_⟩
  rintro s rfl rfl q
  exact ⟨recordsQuiet fr q,fun hit => notHead ((h.same.pc.trans ip).symm.trans hit.2.1)⟩

copy_replay Kernel.Proofs.ChildDataJointReplay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteEffect => Kernel.Proofs.Direct.ChildData.Wide.Coupled,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteEffect.put => Kernel.Proofs.Direct.ChildData.Wide.Coupled.put,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteEffect.raise => Kernel.Proofs.Direct.ChildData.Wide.Coupled.raise,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WriteCode.silent => Kernel.Proofs.Direct.ChildData.Wide.silent
] in Kernel.Proofs.Direct.PrepCopy.Pipe.writeRowsCode

open Kernel.Proofs.ChildDataJointReplay.Kernel.Proofs.Direct.PrepCopy.Pipe (writeRowsCode)

theorem loopCode (C : Prop) (avoid : SlotModel.SysTransition.WriteAvoid K p) (pos : 0 < n)
    (size : n ≤ 4096) (pc : x.pc = 0x202872) (len : x.regs[3] = bump n)
    (pipe : x.regs[14] = Pipe.delta p) :
    SlotModel.SysTransition.TrapCodeX D J w e sig (fun t a c o =>
      SlotModel.SysTransition.TameKcR C K e sig t a c o ∧ Coupled p n x.ram t a c o)
      (6+(7*n+3)) x (Pipe.WritePost p n x) :=
  (WriteCode.asX (writeRowsCode (w := w) (C := C) (D := D)
    (J := J) (e := e) (sig := sig) avoid pos size pc len pipe)).mono fun h => ⟨h.1.1,h.2⟩

end Kernel.Proofs.Direct.ChildData.Wide
