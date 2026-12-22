import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.FamilyVectorIOStack
import Kernel.Proofs.FamilyVectorIOCopyTrack
import Kernel.Proofs.SysTransitionReadTrapPlan
import Kernel.Proofs.SlotStackPublicCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j : Nat} {b : PlatformState} {Q : View → Prop}

abbrev SegCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (start : PlatformState) : Check :=
  SysTransition.CodeCheck (fun _ => False) J w e sig
    (SysTransition.WithRows (SysTransition.TameKcR C (SysTransition.NonRow SysTransition.ParkKeep) e sig)
      w e sig j start)

omit [Kernel.Proofs.NetworkConfig] in
theorem dropWorkspaceP {K D : Addr → Prop} {y : View}
    (h : HighCert.ATrackTP w C K D (fun a v => Workspace a ∨ J a v) n y Q) :
    HighCert.ATrackTP w C K D J n y Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tame _ ih => exact .issue site ip g st tame ih
  | memory site pub priv ip g jr st tame _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (jr s p v mem nw).resolve_left nw)
      st tame ih

variable {i : Fin 16} {t ret : Addr} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPublic (hw : valid w) (h : Caller t ret x) (env : Env i t x)
    (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False) J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C J y a priv pp
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspaceP
  refine run (copyRequest h env a) ?_ ?_ priv pp SysTransition.park_kstack ?_ (copyAvoids env small)
    (fun _ _ => low.offKey hw)
  · intro _ _
    rw [dst]
    exact low.buffers (fun _ => False) false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))
  · intro p hp
    have := hp.bounds
    omega

def Above (s : Addr) (q : Addr) : Prop := s.toNat + 64 ≤ q.toNat ∧ q.toNat < 0x1240000

omit [Kernel.Proofs.NetworkConfig] in
theorem openField_low (j : Fin 128) :
    (Transport.openFileAddr KernelLinkMap.pinned j.val + 16).toNat < 0x1000000 := by
  revert j
  decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem headAddr_low (p : Fin 16) : (PrepCopy.Pipe.headAddr p).toNat < 0x1000000 := by
  revert p
  decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem Above.stable {s q : Addr} (st : SysRead.Stack s) (hq : Above s q) : SysRead.stable s q := by
  have := st.lo
  have := hq.1
  unfold SysRead.stable Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Above.outside {s q : Addr} (st : SysRead.Stack s) (hq : Above s q) :
    SysRead.outside s i q := by
  refine ⟨hq.stable st,fun c => ?_⟩
  have b := (c6iMetalLayout_slotBounds i).1
  have := hq.2
  unfold PhysRange.contains at c
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem effectAbove {s ret : Addr} (st : SysRead.Stack s) (eff : SysRead.ReadEffect i s ret x y) :
    Frame (Above s) x.ram y.ram := by
  cases eff with
  | stopped r => exact r.frame.mono fun _ hq => hq.stable st
  | @regular j _ _ _ r =>
    refine r.frame.mono fun q hq => ⟨hq.outside st,fun win => ?_⟩
    have := openField_low j
    have := hq.1
    have := st.lo
    unfold Window at win
    omega
  | @pipe j p _ _ _ _ r =>
    refine r.frame.mono fun q hq => ⟨hq.outside st,fun win => ?_⟩
    have := headAddr_low p
    have := hq.1
    have := st.lo
    unfold Window at win
    omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
