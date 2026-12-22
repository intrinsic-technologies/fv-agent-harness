import Harness.Proofs.SchedBase
import Harness.Proofs.IrqCoreFlow
import Harness.Proofs.IrqCorePlatform
import Harness.Proofs.RoleAuthority
import Harness.Proofs.ReadJoin

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Release

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Statement
open Low Low.Channel
open Low.Sched (M)
open Device

variable {r : KernelRun} {k n j : Nat} {i : Fin 16}

structure UserTick (r : KernelRun) (k : Nat) (i : Fin 16) : Prop where
  ring : (r.state k).cpu.CPL = 3
  active : large.layout.activeSlotOfCR3 (r.state k).cpu.CR3 = some i
  covered : r.Covered (k+1)

theorem UserTick.quiet (u : UserTick r k i) (o : ScheduledKernel r) : NoIssue r k := by
  obtain ⟨_,m,retired,cpu,_⟩ := (o.booted.confinement.confinement.ring3Step
    _ _ r.signals _ r.boot k i u.covered u.ring u.active).2.1
  change memory r.env (before r k) = some m at retired
  change Kernel.Spec.World.AgreeOn (NicMemory large r.world) m (before r k).cpu.external at cpu
  rw [raised_ram] at cpu
  constructor
  intro σ monitor action sync env empty zero
  refine Device.quiet sync env ?_ empty ?_
  · intro mem read x hit
    cases Option.some.inj (retired.symm.trans read)
    exact (cpu x (Device.fits o.booted sync.device hit)).symm
  · rw [prints_eq (scheduled o.booted r k u.covered),
      (o.booted.step r k u.covered).uart k (Nat.le_refl _) u.ring]
    exact zero

theorem UserTick.stays (u : UserTick r k i) (o : ScheduledKernel r) : Pipes.Stays r k := by
  intro x low
  have out : ∀ b : Word, 0x220000 ≤ b.toNat → ∀ size, ¬ (PhysRange.mk b size).contains x :=
    fun _ lo _ hit => (Nat.not_le_of_gt low) (Nat.le_trans lo hit.1)
  have slot : ¬ (large.layout.slotRange i).contains x :=
    out _ ((by decide +kernel : ∀ s : Fin 16, 0x220000 ≤ (large.layout.slotRange s).base.toNat) i) _
  have trap : ¬ TrapFrameBytes large.layout x :=
    fun h => h.elim (out (kernelStackTop large.layout - 48#64) (by decide) _)
      (out (debugStackTop large.layout - 48#64) (by decide) _)
  have nic : ¬ NicMemory large r.world x :=
    fun h => h.elim (out large.layout.nicDma.base (by decide) _)
      (out r.world.nicMmioBase (by rw [Boot.geometry r.boot.1]; decide) _)
  rcases (o.booted.confinement.confinement.ring3Step _ _ r.signals _ r.boot k i
      u.covered u.ring u.active).2.2.2 with ⟨_,steady⟩ | ⟨_,_,enter⟩
  · exact steady x slot nic
  · exact enter x slot trap (fun h => outside_ist2 (by omega : x.toNat < 0x1200000) h.2.2) nic

theorem UserTick.waits (u : UserTick r (k+n) i) (o : ScheduledKernel r)
    (frames : Pipes.Frames r k n) : Pipes.Waits r k n (n+1) :=
  (Pipes.Waits.refl frames).add (.of_all frames (u.stays o).all) (u.quiet o)

theorem policyFrame {m m' : Ram} (frame : ∀ x : Word, x.toNat < 0x220000 → m'[x]? = m[x]?) :
    SameFds m m' ∧ SameAuthority m m' := by
  have load (x : Word) (bits : Nat) (bd : x.toNat + bits/8 ≤ 0x220000) :
      memLoad m' x bits = memLoad m x bits := by
    apply Sched.loadEq
    intro t lt
    exact frame _ (by rw [Pipes.small_add (by omega)]; omega)
  constructor
  · intro s fd
    have := fdAddr_val s fd
    have := fdFlagsAddr_val s fd
    exact ⟨congrArg BitVec.toNat (load (fdAddr s fd) 16 (by omega)),load (fdFlagsAddr s fd) 8 (by omega)⟩
  · intro s
    have field (off : Nat) (le : off ≤ 712) :
        memLoad m' (Roles.procAddr s + BitVec.ofNat 64 off) 32 =
          memLoad m (Roles.procAddr s + BitVec.ofNat 64 off) 32 := by
      have := procOffset s off (by omega)
      exact load _ _ (by omega)
    exact ⟨field 704 (by decide),field 708 (by decide),field 712 (by decide)⟩

theorem UserTick.preserves (u : UserTick r k i) (o : ScheduledKernel r)
    (initial : GlobalConfinement (M r k)) : GlobalConfinement (M r (k+1)) := by
  obtain ⟨fd,auth⟩ := policyFrame (m := M r k) (m' := M r (k+1)) (u.stays o)
  exact ⟨fd.preserve initial.1,auth.preserve initial.2⟩

theorem handlerStays (o : ScheduledKernel r) (tick : HandlerTick r k) : Pipes.Stays r k :=
  fun x low => tick.frame o x (.inl (by omega)) (outside_ist2 (by omega))

theorem handlerPreserves (o : ScheduledKernel r) (tick : HandlerTick r k)
    (initial : GlobalConfinement (M r k)) : GlobalConfinement (M r (k+1)) := by
  obtain ⟨fd,auth⟩ := policyFrame (m := M r k) (m' := M r (k+1)) (handlerStays o tick)
  exact ⟨fd.preserve initial.1,auth.preserve initial.2⟩

theorem burstPreserves (burst : NmiBurst r k j) (initial : GlobalConfinement (M r k)) :
    GlobalConfinement (M r j) := by
  have frame : ∀ x : Word, x.toNat < 0x220000 → (M r j)[x]? = (M r k)[x]? :=
    fun x low => burst.ram x (.inl (by omega)) (outside_ist2 (by omega))
  obtain ⟨fd,auth⟩ := policyFrame (m := M r k) (m' := M r j) frame
  exact ⟨fd.preserve initial.1,auth.preserve initial.2⟩

theorem handlerPrefix (o : ScheduledKernel r) (le : k ≤ j)
    (path : ∀ i, k ≤ i → i < j → HandlerTick r i)
    (c : GlobalConfinement (M r k)) : GlobalConfinement (M r j) := by
  induction le with
  | refl => exact c
  | @step i le ih =>
    exact handlerPreserves o (path i le (Nat.lt_succ_self _))
      (ih fun t lo hi => path t lo (Nat.lt_succ_of_lt hi))

theorem floodSafety (o : ScheduledKernel r)
    (flood : ∀ n, r.Covered (k+2*n+1) ∧ Delivered r (k+2*n))
    (c : GlobalConfinement (M r k)) (j : Nat) (le : k ≤ j) :
    GlobalConfinement (M r j) ∧ NoIssue r j ∧ Pipes.Stays r j := by
  have tick (t : Nat) (lo : k ≤ t) : HandlerTick r t := by
    obtain ⟨covered,delivery⟩ := flood ((t-k)/2)
    have pair := o.nmiPair covered delivery
    rcases (show t = k+2*((t-k)/2) ∨ t = k+2*((t-k)/2)+1 by omega) with eq | eq
    · rw [eq]; exact pair.first
    · rw [eq]; exact pair.second
  exact ⟨handlerPrefix o le (fun t lo _ => tick t lo) c,(tick j le).noIssue o,handlerStays o (tick j le)⟩

structure ScheduledSafety (r : KernelRun) : Prop where
  boundary : BoundarySafety r.env r.signals r.initial
  masked : ∀ k, r.Covered k → interruptFlag (r.state k).cpu = 0#1
  irq : ∀ k, r.Covered k → NoUrgentEvent (r.state k).cpu →
    ∀ v : Fin 256, ∀ {d obs}, Platform.step r.env (r.state k) = .next d obs →
      Platform.step r.env (raiseSignal (some (.interrupt v)) (r.state k)) =
        .next (raiseSignal (some (.interrupt v)) d) obs
  ring0 : ∀ k, r.Covered k → (r.state k).cpu.CPL = 0 →
    Ring0StepSafe r.env (before r k) ∧
    Platform.step r.env (before r k) = .next (r.state (k+1)) (r.obs k)
  user : ∀ k i, UserTick r k i → NoIssue r k ∧ Pipes.Stays r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k+1)))
  nmi : ∀ k, r.Covered (k+1) → Delivered r k → NmiPair r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k+2)))
  handler : ∀ k, HandlerTick r k → NoIssue r k ∧ Pipes.Stays r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k+1)))
  burst : ∀ k j, NmiBurst r k j → GlobalConfinement (M r k) → GlobalConfinement (M r j)
  flood : ∀ k, (∀ n, r.Covered (k+2*n+1) ∧ Delivered r (k+2*n)) →
    GlobalConfinement (M r k) → ∀ j ≥ k, GlobalConfinement (M r j) ∧ NoIssue r j ∧ Pipes.Stays r j
  network : ∀ k, r.Covered (k+1) → NetworkStep r k

theorem scheduledSafety (o : ScheduledKernel r) : ScheduledSafety r := by
  obtain ⟨initial,boot,safe⟩ :=
    o.booted.confinement.confinement.safety.1 r.world r.env r.boot.1 r.boot.2.1
  have same := Option.some.inj (boot.symm.trans r.boot.2.2)
  subst initial
  refine ⟨(safe r.signals).1,fun _ => o.masked,?_,?_,?_,?_,?_,fun _ _ => burstPreserves,
    fun _ => floodSafety o,o.booted.step r⟩
  · intro k covered ready v d obs step
    exact o.maskedIrq covered ready v step
  · intro k covered ring
    exact ⟨(safe r.signals).2 k covered ring,o.retire covered ring⟩
  · intro k i u
    exact ⟨u.quiet o,u.stays o,u.preserves o⟩
  · intro k cov del
    have pair := o.nmiPair cov del
    exact ⟨pair,burstPreserves (.cons pair (.nil _))⟩
  · intro k tick
    exact ⟨tick.noIssue o,handlerStays o tick,handlerPreserves o tick⟩

theorem scheduledSafety_all (kernel : Kernel) (r : KernelRun) (sig : SignalSchedule) :
    ScheduledSafety { r with signals := sig } :=
  scheduledSafety ⟨kernel⟩

end JobChannel.HTTPS.Agent.Release
