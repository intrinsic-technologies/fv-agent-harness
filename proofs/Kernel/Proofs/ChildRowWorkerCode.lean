import Kernel.Proofs.ChildRowSingleStores
import Kernel.Proofs.ChildRowReadSpec
import Kernel.Proofs.ChildRowWorkerSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.ProcessPipeCall (headOp countOp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {J : Addr → UInt8 → Prop} {x : View} {n k : Nat} {p : Fin 16}
  {pc : Addr} {op : Form} {m : Ram} {Q : View → Prop}

def MeasuredRead (C : Prop) (e : PlatformEnv) (sig : SignalSchedule)
    (m : Ram) : Check := fun t a c o =>
  SingleStep m t a c o ∧ TameKcR C (NonRow ParkKeep) e sig t a c o

variable {C : Prop}

private theorem measuredAt (ip : x.pc = pc)
    (h : TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) k
      ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) k x Q := by
  rw [← ip] at h
  exact h

private theorem issueAt (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : StackCopy.Tame pc op)
    (keep : ∀ v q z, (q,z) ∈ (op.eval x v).write.journal → ¬ NonRow ParkKeep q)
    (mark : ∀ {t a c o}, SlotModel.HighCert.TrapWitness (fun _ => False) J w e sig t a c o x pc op →
      SingleStep m t a c o)
    (next : ∀ sample, TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) k
      ((op.eval x sample).apply x) Q) :
    TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) (k+1) x Q := by
  have origin : SlotModel.HighCert.Origin (fun _ => False) J x pc op := .direct site
  refine .step origin ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
    tame.1 ?_ ip guard (fun sample _ => next sample)
  intro t a c o h
  refine ⟨mark h,⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h site⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log]
  exact keep _

private theorem silentAt (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : StackCopy.Tame pc op)
    (silent : ∀ v, (op.eval x v).write = .none)
    (next : ∀ sample, TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) k
      ((op.eval x sample).apply x) Q) :
    TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig m) (k+1) x Q := by
  refine issueAt site ip guard tame ?_ (fun h => SingleStep.silent h silent) next
  intro v q z hit
  rw [silent] at hit
  exact (List.not_mem_nil hit).elim

theorem schedulerCode (avoid : ReadAvoid (NonRow ParkKeep) p) (entry : ConsumeEntry p n x) :
    TrapCode (fun _ => False) J w e sig (MeasuredRead C e sig x.ram)
      6 x (Pipe.ConsumePost p n x) := by
  obtain ⟨ip,reg,len,_,_,le⟩ := entry
  apply measuredAt ip
  refine silentAt ip20264f rfl ?_ (StackCopy.tame_auto ip20264f rfl StackCopy.mxField_rfl)
    (fun _ => rfl) (fun _ => ?_)
  · tame_regs [Direct.RandomRun.load32X,reg,Pipe.head_back]
    exact (Pipe.head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [Direct.RandomRun.load32X,reg,Pipe.head_back]
  refine silentAt ip202654 rfl ?_ (StackCopy.tame_auto ip202654 rfl StackCopy.mxField_rfl)
    (fun _ => rfl) (fun _ => ?_)
  · tame_regs [Direct.PrepMap.add32,len,Pipe.narrow,Pipe.low32]
  tame_regs [Direct.PrepMap.add32,len,Pipe.narrow,Pipe.low32]
  refine silentAt ip202656 rfl ?_ (StackCopy.tame_auto ip202656 rfl StackCopy.mxField_rfl)
    (fun _ => rfl) (fun _ => ?_)
  · tame_regs [Direct.PrepPci.andEax,Pipe.and_value,Pipe.low32]
  tame_regs [Direct.PrepPci.andEax,Pipe.and_value,Pipe.low32]
  refine issueAt ip20265b rfl ?_ (StackCopy.tame_auto ip20265b rfl StackCopy.mxField_rfl) ?_
    (fun h => SingleStep.storeHead (p := p) h ?_ rfl) (fun _ => ?_)
  · tame_regs [reg,Pipe.head_back,Pipe.low32]
    exact Pipe.head_inside p
  · intro v
    tame_regs [reg,Pipe.head_back,Pipe.low32]
    exact storeOK fun i hi => avoid.head i (by omega)
  · tame_regs [reg]
  tame_regs [reg,Pipe.head_back,Pipe.low32]
  refine issueAt ip202660 rfl ?_ (StackCopy.tame_auto ip202660 rfl StackCopy.mxField_rfl) ?_
    (fun h => SingleStep.storeCount h ?_ ?_ ?_ le) (fun _ => ?_)
  · tame_regs [subMem32,reg,len,Pipe.narrow]
    exact Pipe.count_inside p
  · intro v
    tame_regs [subMem32,reg,len,Pipe.narrow]
    exact storeOK fun i hi => avoid.count i (by omega)
  · tame_regs [reg]
  · tame_regs [len]
  · rfl
  tame_regs [subMem32,reg,len,Pipe.narrow]
  refine silentAt ip202664 rfl ?_ (StackCopy.tame_auto ip202664 rfl StackCopy.mxField_rfl)
    (fun _ => rfl) (fun _ => .done ?_)
  · show (0x202664#64 + 5 + (0x92#32).signExtend 64).toNat < 2^30
    decide
  have rd (v : BitVec 32) := read_past x.ram (Pipe.headAddr p) v (Pipe.countAddr p) 32
    (Pipe.headerSep p)
  rw [rd]
  refine ⟨?_,?_,rfl,Pipe.consume_frame _ _ _,fun q hq =>
    memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)⟩
  · show 0x202664#64 + 5 + (0x92#32).signExtend 64 = 0x2026fb
    decide
  intro j hj keep
  have ne : 0 ≠ j := fun h => keep (by simp [h])
  tame_regs [Direct.Form.jmp32,Direct.Form.jump,ne]

end Kernel.Proofs.Direct.ChildRow
