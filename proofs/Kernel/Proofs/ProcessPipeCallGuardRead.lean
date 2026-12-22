import Kernel.Proofs.ProcessPipeCallMeasure
import Kernel.Proofs.UserCopyTrackFollowTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.ProcessPipeCall (Measured)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {n k : Nat} {p : Fin 16}
  {pc : Addr} {op : Form} {P : Check} {Q : View → Prop}

structure ConsumeEntry (p : Fin 16) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x20264f
  reg : x.regs[12] = Pipe.countAddr p
  len : x.regs[3] = bump n
  pos : 0 < n
  cap : n ≤ 4096
  le : n ≤ (Pipe.count x.ram p).toNat

def InsideRead (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => Trap.Interruption w e sig t a c o ∨
    (a.cpu.Event_Blocked.NMI_BLOCKED = false ∧ a.cpu.RIP ≠ 0x2026fb)

def GuardRead (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun t a c o => TameKcS C K (fun _ => False) J w e sig t a c o ∧
    InsideRead w e sig t a c o ∧ P t a c o

private abbrev Code (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  TrapCodeU (fun _ => False) (fun _ => False) J w e sig (GuardRead C K J w e sig P)

private theorem atAddress (ip : x.pc = pc)
    (h : Code C K J w e sig P k ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Code C K J w e sig P k x Q := by
  rw [← ip] at h
  exact h

private theorem directStep (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : StackCopy.Tame pc op) (away : StackCopy.awayEntries pc = true)
    (before : pc ≠ 0x2026fb)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p)
    (mark : ∀ {t a c o}, HighCert.TrapWitness (fun _ => False) J w e sig t a c o x pc op →
      P t a c o)
    (next : ∀ sample, Code C K J w e sig P k ((op.eval x sample).apply x) Q) :
    Code C K J w e sig P (k+1) x Q := by
  have origin : HighCert.Origin (fun _ => False) J x pc op := .direct site
  have rx : pc ≠ FsRun.lm.rxCopyEntryPc := by
    simp only [StackCopy.awayEntries, Bool.and_eq_true, bne_iff_ne] at away
    exact away.1.1.2
  refine .step origin ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
    tame.1 (.inl rx) (.other ip away) ?_ ip guard (fun sample _ => next sample)
  intro t a c o h
  refine ⟨⟨⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h site⟩,
    fun _ => .inr (.inl ⟨x,pc,op,h,site⟩)⟩,
    .inr ⟨h.ready.free,fun hit => before ((h.same.pc.trans ip).symm.trans hit)⟩,mark h⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log]
  exact st _

theorem guardedReadCode (avoid : ReadAvoid K p) (entry : ConsumeEntry p n x) :
    TrapCodeU (fun _ => False) (fun _ => False) J w e sig
      (GuardRead C K J w e sig (Measured p n x.ram)) 6 x (Pipe.ConsumePost p n x) := by
  obtain ⟨ip,reg,len,_,_,le⟩ := entry
  apply atAddress ip
  refine directStep ip20264f rfl ?_ (StackCopy.tame_auto ip20264f rfl StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => Pipe.silentOK) (fun h => Measured.silent h (fun _ => rfl)) (fun _ => ?_)
  · tame_regs [Direct.RandomRun.load32X,reg,Pipe.head_back]
    exact (Pipe.head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [Direct.RandomRun.load32X,reg,Pipe.head_back]
  refine directStep ip202654 rfl ?_ (StackCopy.tame_auto ip202654 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => Pipe.silentOK) (fun h => Measured.silent h (fun _ => rfl)) (fun _ => ?_)
  · tame_regs [Direct.PrepMap.add32,len,Pipe.narrow,Pipe.low32]
  tame_regs [Direct.PrepMap.add32,len,Pipe.narrow,Pipe.low32]
  refine directStep ip202656 rfl ?_ (StackCopy.tame_auto ip202656 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => Pipe.silentOK) (fun h => Measured.silent h (fun _ => rfl)) (fun _ => ?_)
  · tame_regs [Direct.PrepPci.andEax,Pipe.and_value,Pipe.low32]
  tame_regs [Direct.PrepPci.andEax,Pipe.and_value,Pipe.low32]
  refine directStep ip20265b rfl ?_ (StackCopy.tame_auto ip20265b rfl StackCopy.mxField_rfl)
    (by decide) (by decide) ?_ (fun h => Measured.storeHead h ?_) (fun _ => ?_)
  · tame_regs [reg,Pipe.head_back,Pipe.low32]
    exact Pipe.head_inside p
  · intro sample
    tame_regs [reg,Pipe.head_back,Pipe.low32]
    exact storeOK fun i hi => avoid.head i (by omega)
  · tame_regs [reg]
  tame_regs [reg,Pipe.head_back,Pipe.low32]
  refine directStep ip202660 rfl ?_ (StackCopy.tame_auto ip202660 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) ?_ (fun h => Measured.storeCount h ?_ ?_ ?_ le) (fun _ => ?_)
  · tame_regs [subMem32,reg,len,Pipe.narrow]
    exact Pipe.count_inside p
  · intro sample
    tame_regs [subMem32,reg,len,Pipe.narrow]
    exact storeOK fun i hi => avoid.count i (by omega)
  · tame_regs [reg]
  · tame_regs [len]
  · rfl
  tame_regs [subMem32,reg,len,Pipe.narrow]
  refine directStep ip202664 rfl ?_ (StackCopy.tame_auto ip202664 rfl StackCopy.mxField_rfl)
    (by decide) (by decide) (fun _ => Pipe.silentOK) (fun h => Measured.silent h (fun _ => rfl))
    (fun _ => .done ?_)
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

end Kernel.Proofs.Direct.SlotModel.SysTransition
