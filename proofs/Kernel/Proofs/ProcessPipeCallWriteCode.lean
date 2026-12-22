import Kernel.Proofs.ProcessPipeCallWriteRows
import Kernel.Proofs.UserCopyTrackTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure WriteAvoid (K : Addr → Prop) (p : Fin 16) : Prop where
  nmi : ∀ q, K q → ¬ NmiFrameBytes awsInterruptProfile q
  count : ∀ i, i < 4 → ¬ K (Pipe.countAddr p + BitVec.ofNat 64 i)
  ring : ∀ v i, ¬ K (Pipe.ring p v i)

def WriteStep (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) (m : Ram) : Check := fun t a c o =>
  TameKcS C K D J w e sig t a c o ∧ WriteEffect p n m t a c o

abbrev WriteCode (w : InitialWorld) (C : Prop) (K D : Addr → Prop)
    (J : Addr → UInt8 → Prop) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) (m : Ram) :=
  TrapCodeU (fun _ => False) D J w e sig (WriteStep w C K D J e sig p n m)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {n i k : Nat} {p : Fin 16}
  {pc : Addr} {op : Form} {Q : View → Prop} {m : Ram}

theorem WriteCode.atPc (ip : x.pc = pc)
    (h : WriteCode w C K D J e sig p n m k ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    WriteCode w C K D J e sig p n m k x Q := by
  rw [← ip] at h
  exact h

theorem WriteCode.issue (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : StackCopy.Tame pc op) (away : StackCopy.awayEntries pc = true)
    (st : ∀ sample a v, (a,v) ∈ (op.eval x sample).write.journal → ¬ K a)
    (mark : ∀ {t a c o}, HighCert.TrapWitness D J w e sig t a c o x pc op →
      WriteEffect p n m t a c o)
    (next : ∀ sample, WriteCode w C K D J e sig p n m k ((op.eval x sample).apply x) Q) :
    WriteCode w C K D J e sig p n m (k+1) x Q := by
  have origin : HighCert.Origin D J x pc op := .direct site
  have rx : pc ≠ FsRun.lm.rxCopyEntryPc := by
    simp only [StackCopy.awayEntries, Bool.and_eq_true, bne_iff_ne] at away
    exact away.1.1.2
  refine .step origin ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
    tame.1 (.inl rx) (.other ip away) ?_ ip guard (fun sample _ => next sample)
  intro t a c o h
  refine ⟨⟨⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h site⟩,
    fun _ => .inr (.inl ⟨x,pc,op,h,site⟩)⟩,mark h⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log]
  exact st _

theorem WriteCode.silent (site : SlotModel.Site pc op) (ip : x.pc = pc)
    (guard : op.guard x) (tame : StackCopy.Tame pc op) (away : StackCopy.awayEntries pc = true)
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
  apply WriteEffect.still
  rintro s rfl rfl q
  exact ⟨recordsQuiet fr q,fun hit => notHead ((h.same.pc.trans ip).symm.trans hit.2.1)⟩

theorem WriteCode.sequence {R : View → Prop} {steps : Nat}
    (h : WriteCode w C K D J e sig p n m k x Q)
    (next : ∀ y, Q y → WriteCode w C K D J e sig p n m steps y R) :
    WriteCode w C K D J e sig p n m (k+steps) x R :=
  TrapCodeU.bind h next

theorem WriteCode.asX (h : WriteCode w C K D J e sig p n m k x Q) :
    TrapCodeX D J w e sig (WriteStep w C K D J e sig p n m) k x Q := by
  induction h with
  | done q => exact .done q
  | step origin pub skip rx _ kc ip g _ ih =>
    exact .step origin pub skip rx kc ip g ih

theorem WriteCode.asU (P : View → Prop) (h : WriteCode w C K D J e sig p n m k x Q) :
    TrapCodeU P D J w e sig (WriteStep w C K D J e sig p n m) k x Q := by
  induction h with
  | done q => exact .done q
  | step origin pub skip rx outside kc ip g _ ih =>
    exact .step origin pub skip rx ⟨outside.1,fun hit => (outside.2 hit).elim⟩ kc ip g ih

theorem WriteCode.loop {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {j v}, j < limit → I j v → WriteCode w C K D J e sig p n m cost v (I (j+1)))
    (left : Nat) (count : i + left = limit) (h : I i x) :
    WriteCode w C K D J e sig p n m (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact WriteCode.sequence (body (by omega) h) fun _ next => ih (by omega) next

end Kernel.Proofs.Direct.SlotModel.SysTransition
