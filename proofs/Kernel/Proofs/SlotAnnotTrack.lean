import Kernel.Proofs.HighCertAnnotTrack
import Kernel.Proofs.SlotPrivateCode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace HighCert

inductive ATrack (C : Prop) (K : Addr → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrack C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ATrack C K D J n ((op.eval x sample).apply x) Q) → ATrack C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ATrack C K D J n ((op.eval x sample).apply x) Q) → ATrack C K D J (n+1) x Q

end HighCert

slot_rule HighCert.ATrack.ptrack
slot_rule HighCert.ATrack.ofAvoid
slot_rule HighCert.ATrack.mono
slot_rule HighCert.ATrack.bind
slot_rule HighCert.ATrack.weaken
slot_rule HighCert.ATrack.iterate
slot_rule HighCert.ATrack.atPc

namespace HighCert

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x z : View}
  {Q : View → Prop}

def StoresAvoid (K : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (a : PlatformState) : Prop :=
  ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ K p

def AnnotCheck (C : Prop) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => PrivateCheck C w e sig k a c o ∧ StoresAvoid K e sig k a

theorem AnnotCheck.pause {k : Nat} {a c : PlatformState} {o : StepObs}
    (p : KernelPauseStep w e sig k a c o) (st : StoresAvoid K e sig k a) :
    AnnotCheck C K w e sig k a c o :=
  ⟨PrivateCheck.pause p,st⟩

end HighCert
end Kernel.Proofs.Direct.SlotModel
