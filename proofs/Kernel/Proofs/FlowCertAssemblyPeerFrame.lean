import Kernel.Proofs.FlowCertAssemblyPidGuards
import Kernel.Proofs.AssemblySliceLoopFx

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (PidVisit heldOther heldIret slotNum)
open SlotModel.Schedule (HeldBytes ParkedBytes Parked LoggedVisit ChangeBytes successor)
open ProcessRun (fieldAddr field_nat field_load lm)
variable {j n t : Nat} {v : Fin 16} {ip entry sp : Addr}

structure PeerFrame (v : Fin 16) (m n : Ram) : Prop where
  held : Frame (HeldBytes v) m n
  image : Frame (FxState.Save.region v) m n
  control : ∀ off : Nat, off = 728 ∨ off = 736 →
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64

theorem PeerFrame.trans {a c d : Ram} (h : PeerFrame v a c) (f : PeerFrame v c d) :
    PeerFrame v a d :=
  ⟨h.held.trans f.held,h.image.trans f.image,
    fun off word => (f.control off word).trans (h.control off word)⟩

theorem PeerFrame.state {a c : Ram} (h : PeerFrame v a c) :
    memLoad c (fieldAddr v 688) 32 = memLoad a (fieldAddr v 688) 32 :=
  (h.held.mono (Q := ParkedBytes v) fun _ hp => HeldBytes.ofParked hp).load
    (n := 32) (ParkedBytes.state v)

variable [Kernel.Proofs.NetworkConfig]

theorem userControlWord (src : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y)
    (v : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad y.cpu.external (fieldAddr v off) 64 =
      memLoad x.cpu.external (fieldAddr v off) 64 := by
  have area := ProcessRun.field_workspace v (off := off) (n := 8) (by omega)
  apply (UserRun.UserEdge.protect path src.cpu).2.1.load
  refine ⟨area.1,area.2.1,?_⟩
  intro a lo hi
  left
  change 0x200000 ≤ a.toNat ∧ a.toNat < 0x1200000
  rw [field_nat v (by omega : off ≤ 912)] at lo hi
  omega

theorem userImage (src : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) (v : Fin 16) :
    Frame (FxState.Save.region v) x.cpu.external y.cpu.external := by
  apply (UserRun.UserEdge.protect path src.cpu).2.1.mono
  intro a ha
  left
  have := FxState.Save.region_bounds v ha
  change 0x200000 ≤ a.toNat ∧ a.toNat < 0x1200000
  omega

theorem PeerFrame.user (src : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y)
    (ne : v ≠ i) : PeerFrame v x.cpu.external y.cpu.external :=
  ⟨(SlotModel.SysTransition.peerPreserved ne src.cpu path).held,userImage src path v,
    userControlWord src path v⟩

theorem PeerFrame.pick (src : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j (traceWith e sig b j))
    (p : PidVisit w e sig b j n i ip t y) (ne : v ≠ i) :
    PeerFrame v x.cpu.external y.cpu.external := by
  have h := PeerFrame.user src path ne
  exact ⟨src.pickHeld path p ne,h.image.trans (p.queued.fx v),
    fun off word => (p.queued.controlWord v off word).trans (h.control off word)⟩

theorem visitHeld (out : LoggedVisit w e sig i entry sp k x l y) (ne : successor i ≠ v) :
    Frame (HeldBytes v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,change,_,_,_,_,_,_,_,restore,pop,_,_,ret,_⟩ := out
  have through := (change.preserved v).held.trans (heldOther restore ne)
  exact (through.trans (heldIret pop v)).trans (ret.entered.frame.mono fun _ hp => hp.input)

theorem PeerFrame.visit (out : LoggedVisit w e sig i entry sp k x l y)
    (other : v ≠ i) (ne : successor i ≠ v) :
    PeerFrame v x.cpu.external y.cpu.external := by
  refine ⟨visitHeld out ne,?_,out.controlWord v⟩
  obtain ⟨_,_,_,_,_,change,_,fresh⟩ := out
  have pre : Frame (FxState.Save.region v) x.cpu.external _ :=
    change.frame.mono fun _ hp => ChangeBytes.context other (.inr (.inl hp))
  exact pre.trans ((fresh.savedImageFrame v).mono fun _ hp => .inr hp)

end Kernel.Proofs.Direct.Assembly.Slice
