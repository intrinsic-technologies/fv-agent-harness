import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.TrapMxcsrTransport
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame KStack SCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ATrackT (C : Prop) (K : Addr → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackT C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → Tame pc op →
      (∀ sample, ATrackT C K D J n ((op.eval x sample).apply x) Q) → ATrackT C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → Tame pc op →
      (∀ sample, ATrackT C K D J n ((op.eval x sample).apply x) Q) → ATrackT C K D J (n+1) x Q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop} {n k : Nat} {x z : View}
  {pc : Addr} {Q R : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.mono (h : ATrackT C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackT C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s priv eq g log st t _ ih =>
    exact .memory s priv eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.bind (h : ATrackT C K D J n x Q) (next : ∀ y, Q y → ATrackT C K D J k y R) :
    ATrackT C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s priv eq g log st t fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.weaken (h : ATrackT C K D J n x Q) (f : ∀ y, Q y → R y) : ATrackT C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackT C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackT C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.atPc (eq : x.pc = pc) (p : ATrackT C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackT C K D J n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem ATrackT.ofStack (h : SCert n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackT C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe tame _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) tame ih

def TameCheck (C : Prop) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => AnnotCheck C K w e sig k a c o ∧ Kernel.Proofs.Registry.PC.skip a ∧
    Trap.MxKeeps k a c o

theorem Witness.tame {i : Nat} {a c : PlatformState} {o : StepObs} {op : Form}
    (step : Witness D J w e sig i a c o x pc op) (t : Tame pc op) :
    Kernel.Proofs.Registry.PC.skip a ∧ Trap.MxKeeps i a c o :=
  ⟨fun hr => t.1 ((step.same.pc.trans step.ip).symm.trans hr), step.trapWitness.mxKeeps t.2⟩

theorem TameCheck.pause {i : Nat} {a c : PlatformState} {o : StepObs}
    (p : KernelPauseStep w e sig i a c o) (st : StoresAvoid K e sig i a)
    (skip : Kernel.Proofs.Registry.PC.skip a) : TameCheck C K w e sig i a c o :=
  ⟨AnnotCheck.pause p st,skip,.ofEq p.slot.mxcsr⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
