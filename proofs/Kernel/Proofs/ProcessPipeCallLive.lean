import Kernel.Proofs.ProcessRings
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : TraceStates} {k u r t : Nat} {i : Slot} {p : Rings.Pipe}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {o : StepObs}
  {a c : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem liveAt (first : FirstUser s k) (boot : Transport.bootPipe link s t p.val) :
    Rings.live s k p (t-k) := by
  obtain ⟨_,j,le,enter,used⟩ := boot
  have eq : j = k := by
    rcases Nat.lt_trichotomy j k with lt | same | gt
    · exact (first.2 _ lt enter.1).elim
    · exact same
    exact (enter.2 _ gt first.1).elim
  subst j
  have addr : Rings.base p = Transport.pipeAddr link p.val := by
    unfold Rings.base Transport.pipeAddr
    rw [Nat.mul_comm]
  suffices ∀ d, k+d ≤ t → Rings.live s k p d from this _ (by omega)
  intro d bound
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨ih (by omega),?_⟩
    unfold Rings.allocated
    rw [addr,used _ (by omega) bound]
    rfl

theorem keepNonRow (hw : valid w) (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o)
    (avoid : StoresAvoid (NonRow ParkKeep) e sig t a) :
    Frame (NonRow ParkKeep) a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) fun _ hp => hp.1.nic hw)

omit [Kernel.Proofs.NetworkConfig] in
private theorem usedByte (p : Rings.Pipe) (d : Nat) (lt : d < 4) :
    NonRow ParkKeep (Transport.pipeAddr link p.val + BitVec.ofNat 64 d) := by
  refine ⟨.inr (.inr (.inr (.inr ⟨p,.inl ?_⟩))),?_⟩
  · unfold Window
    rw [pipe_byte p lt,pipe_nat]
    omega
  rintro ⟨q,h⟩
  unfold BootRow Window at h
  rw [pipe_byte p lt] at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keepUsed (fr : Frame (NonRow ParkKeep) a.cpu.external c.cpu.external) (p : Rings.Pipe) :
    ramReadU32 c.cpu.external (Transport.pipeAddr link p.val) =
      ramReadU32 a.cpu.external (Transport.pipeAddr link p.val) := by
  refine ProcessRings.readU32_frame fr ?_ (usedByte p 1 (by decide))
    (usedByte p 2 (by decide)) (usedByte p 3 (by decide))
  have eq : Transport.pipeAddr link p.val + BitVec.ofNat 64 0 = Transport.pipeAddr link p.val :=
    BitVec.add_zero _
  have byte := usedByte p 0 (by decide)
  rw [eq] at byte
  exact byte

omit [Kernel.Proofs.NetworkConfig] in
theorem keepPid (fr : Frame (NonRow ParkKeep) (s u).cpu.external (s t).cpu.external) :
    pid s t i = pid s u i := by
  apply ProcessRun.role_eq (off := 692) _ i (by decide) (by decide)
  refine fr.mono fun q h => ⟨.inr (.inr (.inr (.inl h))),?_⟩
  intro row
  obtain ⟨slot,inside⟩ := h
  have := slot.isLt
  have := row.bounds
  unfold Window at inside
  omega

def Keeps (s : TraceStates) (u r : Nat) : Prop :=
  ∀ t, u ≤ t → t < r → Frame (NonRow ParkKeep) (s t).cpu.external (s (t+1)).cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Keeps.frame (h : Keeps s u r) (lo : u ≤ t) (hi : t ≤ r) :
    Frame (NonRow ParkKeep) (s u).cpu.external (s t).cpu.external := by
  induction t with
  | zero => rw [Nat.le_zero.mp lo]; exact .refl _
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · exact (ih (by omega) (by omega)).trans (h t (by omega) hi)
    rw [eq]
    exact .refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem Keeps.boot (h : Keeps s u r) (boot : Transport.bootPipe link s u p.val)
    (lo : u ≤ r) : Transport.bootPipe link s r p.val := by
  obtain ⟨lt,k,le,first,used⟩ := boot
  refine ⟨lt,k,by omega,first,?_⟩
  intro t lower upper
  rcases Nat.le_total t u with before | after
  · exact used t lower before
  exact (keepUsed (h.frame after upper) p).trans (used u le (Nat.le_refl _))

end Kernel.Proofs.Direct.ProcessPipeCall
