import Kernel.Proofs.FamilyForkTameSingle
import Kernel.Proofs.AssemblyPidHistory
import Kernel.Proofs.PrepMsrKillFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf)
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkKT)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ChildN KSet KAlloc KPublish)
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {t n : Nat} {a d : PlatformState} {o : StepObs} {K U : Addr → Prop}
  {x y : View} {pid : BitVec 32} {Q : View → Prop}

def forkKept (c : Fin 16) (q : Addr) :=
  ForkKT q ∧ ¬ ChildN c q ∧ ¬ ForkTame.stateWord c q ∧ ¬ Window 0x20d1f4 4 q

def StatesHeld (a d : PlatformState) := ∀ i, FieldEq a d i lm.procStateOff ∧
  (Transport.live lm a i → FieldEq a d i 696)

omit [Kernel.Proofs.NetworkConfig] in
theorem StatesHeld.frame (fr : Frame RoleBytes a.cpu.external d.cpu.external) :
    StatesHeld a d :=
  fun i => ⟨role_eq fr i (by decide) (by decide),fun _ => role_eq fr i (by decide) (by decide)⟩

inductive PidEffect (c : Fin 16) (initial : Nat) (a d : PlatformState) : Prop
  | kept : Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external →
      StatesHeld a d → PidEffect c initial a d
  | increment : StatesHeld a d → field a c lm.procStateOff = 0 →
      pidCounter a = initial → pidCounter a < 0x7fffffff →
      pidCounter d = pidCounter a + 1 → d.cpu.GPR[0] = BitVec.ofNat 64 initial →
      PidEffect c initial a d
  | publish : Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external →
      ProcStore a d c 688 1#32 → field a c lm.procStateOff = 0 →
      field d c lm.procStateOff = 1 → Child d c → pidOf d c = initial →
      pidCounter d = initial + 1 → PidEffect c initial a d

def ChildOrder (p c : Fin 16) (initial : Nat) (a d : PlatformState) : Prop :=
  Kill.stateWord d.cpu.external c ≠ 0 →
    (Kill.stateWord d.cpu.external c = Kill.stateWord a.cpu.external c ∧
      Kill.pidWord d.cpu.external c = Kill.pidWord a.cpu.external c ∧
      Kill.parentWord d.cpu.external c = Kill.parentWord a.cpu.external c) ∨
    (Kill.stateWord d.cpu.external c = 1 ∧ (Kill.pidWord d.cpu.external c).toNat = initial ∧
      Kill.parentWord d.cpu.external c = Kill.pidWord d.cpu.external p ∧ pidCounter d = initial + 1)

def FinishLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) (initial : Nat) : Check := fun t a d o =>
  ForkLog (forkKept c) w e sig p c t a d o ∧ RoleStep a d ∧ PidEffect c initial a d ∧
    ChildOrder p c initial a d

theorem ForkLog.mono (h : ForkLog K w e sig p c t a d o) (sub : ∀ q, U q → K q) :
    ForkLog U w e sig p c t a d o :=
  ⟨⟨h.1.1,⟨h.1.2.1.1,fun q v mem u => h.1.2.1.2 q v mem (sub q u)⟩,h.1.2.2⟩,h.2⟩

theorem ForkLog.secure (h : ForkLog K w e sig p c t a d o) :
    HighCert.KernelSecure (fun _ => False) (journal c) w e sig t a d o :=
  ⟨h.1.1,h.1.2.1.1.1⟩

theorem ForkLog.frame (h : ForkLog K w e sig p c t a d o) (hw : valid w)
    (sub : ∀ q, U q → K q) (park : ∀ q, U q → SysTransition.ParkKeep q) :
    Frame U a.cpu.external d.cpu.external := by
  have avoid : SysTransition.StoresAvoid U e sig t a :=
    fun q v mem u => h.1.2.1.2 q v mem (sub q u)
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.1.1.replays avoid
  exact fr.trans (device_frame_on h.1.1.edge ret h.1.1.trace.dma
    (SysTransition.trace_bar h.1.1.trace) fun q u => (park q u).nic hw)

theorem ForkLog.pidFrame (h : ForkLog K w e sig p c t a d o) (hw : valid w)
    (sub : ∀ q, Window 0x20d1f4 4 q → K q) :
    Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external :=
  SysTransition.pidKeep h.secure hw fun q v mem u => h.1.2.1.2 q v mem (sub q u)

theorem ForkLog.roles (h : ForkLog K w e sig p c t a d o) (hw : valid w)
    (sub : ∀ q, RoleBytes q → K q) : Frame RoleBytes a.cpu.external d.cpu.external :=
  h.frame hw sub fun _ u => .inr (.inr (.inr (.inl u)))

theorem finishOrdinary (hw : valid w) (initial : Nat) (h : CopyLog w e sig p c t a d o) :
    FinishLog w e sig p c initial t a d o := by
  have fr := ForkLog.roles h hw fun _ u => .inl (.inl (.inl u))
  exact ⟨ForkLog.mono h fun _ k => k.1,RoleStep.frame fr,
    .kept (ForkLog.pidFrame h hw fun _ u => .inl (.inr (.inl u))) (.frame fr),
    fun _ => .inl (Kill.role_words fr c)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem setupCounter {q : Addr} (h : Window 0x20d1f4 4 q) : KSet c q := by
  refine ⟨.inl (.inr (.inl h)),?_⟩
  rintro (bad | bad | bad) <;> unfold Window at * <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem setupField (i : Fin 16) {off : Nat} (lo : 688 ≤ off) (hi : off ≤ 712)
    (apart : i ≠ c ∨ off = 688) :
    Inside (fun q => RoleBytes q ∧ KSet c q) (fieldAddr i off) 4 := by
  have area := role_inside i lo hi
  refine ⟨area.1,area.2.1,?_⟩
  intro q low high
  have role := area.2.2 q low high
  refine ⟨role,.inl (.inl (.inl role)),?_⟩
  rw [field_nat i (by omega)] at low high
  rintro (bad | bad | bad) <;> (try unfold Window at bad) <;> omega

theorem setupRoles (h : ForkLog (KSet c) w e sig p c t a d o) (hw : valid w)
    (free : field a c lm.procStateOff = 0) :
    RoleStep a d ∧ StatesHeld a d ∧ field d c lm.procStateOff = 0 := by
  have fr : Frame (fun q => RoleBytes q ∧ KSet c q) a.cpu.external d.cpu.external :=
    h.frame hw (fun _ u => u.2) fun _ u => .inr (.inr (.inr (.inl u.1)))
  have eq (i : Fin 16) (off : Nat) (lo : 688 ≤ off) (hi : off ≤ 712)
      (apart : i ≠ c ∨ off = 688) : FieldEq a d i off :=
    UInt32.toBitVec_inj.mp ((field_load d i (by omega)).symm.trans
      ((fr.load (setupField i lo hi apart)).trans (field_load a i (by omega))))
  have held : StatesHeld a d := by
    intro i
    refine ⟨eq i 688 (by decide) (by decide) (.inr rfl),fun alive => ?_⟩
    have ne : i ≠ c := fun same => free_not_live free (same ▸ alive)
    exact eq i 696 (by decide) (by decide) (.inl ne)
  have after := Eq.trans (held c).1 free
  refine ⟨?_,held,after⟩
  intro i now
  have ne : i ≠ c := fun same => free_not_live after (same ▸ now)
  exact .inl ⟨live_before (held i).1 now,same_fields fun k lo hi => eq i k (by omega) hi (.inl ne)⟩

theorem finishSetup (hw : valid w) (initial : Nat) (h : ForkLog (KSet c) w e sig p c t a d o)
    (free : field a c lm.procStateOff = 0) :
    FinishLog w e sig p c initial t a d o ∧ field d c lm.procStateOff = 0 ∧
      Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external := by
  obtain ⟨role,held,after⟩ := setupRoles h hw free
  have fr := h.pidFrame hw fun _ u => setupCounter u
  have vacant : Kill.stateWord d.cpu.external c = 0 :=
    (field_load d c (off := 688) (by decide)).trans (congrArg UInt32.toBitVec after)
  exact ⟨⟨h.mono (fun _ k => ⟨k.1,k.2.1⟩),role,.kept fr held,
    fun used => (used vacant).elim⟩,after,fr⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
