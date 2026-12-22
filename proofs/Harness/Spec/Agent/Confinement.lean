import Harness.Spec.Agent.PipesTape
import Kernel.Spec.Machine.Model

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.Low
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device

structure ScheduledKernel (r : KernelRun) : Prop where
  booted : Kernel

def FiniteNmiBursts (r : KernelRun) : Prop :=
  ∃ N : Nat, ∀ j ≥ N, r.signals j ≠ some .nmi

def Ist2Frame (x : Word) : Prop := 0x1208fd8 ≤ x.toNat ∧ x.toNat < 0x1209000

abbrev Delivered (r : KernelRun) (k : Nat) := NmiDeliveredAt r.env r.signals r.initial k

structure NmiPair (r : KernelRun) (k : Nat) : Prop where
  delivered : Delivered r k
  covered : r.Covered (k + 2)
  silent : CpuNicQuiet (r.obs k)
  uart : (r.obs k).uartWrites = []
  reads : CpuNoMmioReads r.world r.env (before r k)
  stores : ((storesAt r.env (before r k)).map Prod.fst).Perm
    (nmiFrameAddresses awsInterruptProfile)
  sp : regRsp (r.state (k + 1)).cpu = 0x1208fd8
  pc : (r.state (k + 1)).cpu.RIP = 0x207290
  saved : NmiSavedFrameAt awsInterruptProfile (r.state k).cpu (r.state (k + 1)).cpu.external
  empty : storesAt r.env (before r (k + 1)) = []
  retSilent : CpuNicQuiet (r.obs (k + 1))
  retUart : (r.obs (k + 1)).uartWrites = []
  retReads : CpuNoMmioReads r.world r.env (before r (k + 1))
  clear : (r.state (k + 2)).cpu.Event_Blocked.NMI_BLOCKED = false
  resume : ResumesAs (r.state k).cpu (r.state (k + 2)).cpu
  outside : ∀ x : Word, ¬ Ist2Frame x → ¬ NicAsyncDmaMemory large r.world x →
    (r.state (k + 2)).cpu.external[x]? = (r.state k).cpu.external[x]?

inductive NmiBurst (r : KernelRun) : Nat → Nat → Prop
  | nil (k : Nat) : NmiBurst r k k
  | cons {k l : Nat} (pair : NmiPair r k) (rest : NmiBurst r (k + 2) l) : NmiBurst r k l

structure HandlerTick (r : KernelRun) (j : Nat) : Prop where
  covered : r.Covered (j + 1)
  stores : ∀ a b, (a, b) ∈ storesAt r.env (before r j) → Ist2Frame a
  uart : (r.obs j).uartWrites = []
  quiet : CpuNicQuiet (r.obs j)
  reads : CpuNoMmioReads r.world r.env (before r j)

def NoUrgentEvent (s : RamState) :=
  s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event

end JobChannel.HTTPS.Agent.Low

namespace Harness.Spec.Confinement
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.Low JobChannel.HTTPS.Agent.Device
open JobChannel.HTTPS.Agent.Low.Sched (M)
open Kernel.Spec.Machine

def fdAddr (slot : Fin 16) (fd : Fin 32) : Word :=
  Roles.procAddr slot + num (0x308 + 4 * fd.val)

def fdFlagsAddr (slot : Fin 16) (fd : Fin 32) : Word :=
  Roles.procAddr slot + num (0x30a + 4 * fd.val)

def fdOfile (m : Ram) (slot : Fin 16) (fd : Fin 32) : Nat :=
  (memLoad m (fdAddr slot fd) 16).toNat

def fdFlags (m : Ram) (slot : Fin 16) (fd : Fin 32) : BitVec 8 :=
  memLoad m (fdFlagsAddr slot fd) 8

def ConfinedFds (m : Ram) : Prop :=
  ∀ (slot : Fin 16) (j : Fin 32) (d : JobChannel.Harness.Pipe) (wr : Bool),
    fdOfile m slot j = (Pipes.object d wr).val + 1 →
    slot = Pipes.actor d wr ∧ (fdFlags m slot j &&& 2#8) ≠ 0#8

def canNet (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 704) 32
def canFs (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 708) 32
def canFork (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 712) 32

def NetAuthorityConfined (m : Ram) : Prop := ∀ s : Fin 16, s ≠ 0 → canNet m s = 0
def FsForkAuthorityConfined (m : Ram) : Prop :=
  canFs m 0 = 0 ∧ canFork m 0 = 0 ∧ canFs m 2 = 0 ∧ canFork m 2 = 0

def AuthorityConfined (m : Ram) : Prop := NetAuthorityConfined m ∧ FsForkAuthorityConfined m
def GlobalConfinement (m : Ram) : Prop := ConfinedFds m ∧ AuthorityConfined m

def PermanentNmis (r : KernelRun) (k : Nat) : Prop :=
  ∀ n, r.Covered (k + 2 * n + 1) ∧ Delivered r (k + 2 * n)

def NoNmiFlood (r : KernelRun) : Prop := ∀ k, ¬ PermanentNmis r k

structure UserTick (r : KernelRun) (k : Nat) (i : Fin 16) : Prop where
  ring : (r.state k).cpu.CPL = 3
  active : large.layout.activeSlotOfCR3 (r.state k).cpu.CR3 = some i
  covered : r.Covered (k + 1)

structure ScheduledSafety (r : KernelRun) : Prop where
  boundary : BoundarySafety r.env r.signals r.initial
  masked : ∀ k, r.Covered k → interruptFlag (r.state k).cpu = 0#1
  irq : ∀ k, r.Covered k → NoUrgentEvent (r.state k).cpu →
    ∀ v : Fin 256, ∀ {d obs}, Platform.step r.env (r.state k) = .next d obs →
      Platform.step r.env (raiseSignal (some (.interrupt v)) (r.state k)) =
        .next (raiseSignal (some (.interrupt v)) d) obs
  ring0 : ∀ k, r.Covered k → (r.state k).cpu.CPL = 0 →
    Ring0StepSafe r.env (before r k) ∧
    Platform.step r.env (before r k) = .next (r.state (k + 1)) (r.obs k)
  user : ∀ k i, UserTick r k i → NoIssue r k ∧ Pipes.Stays r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k + 1)))
  nmi : ∀ k, r.Covered (k + 1) → Delivered r k → NmiPair r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k + 2)))
  handler : ∀ k, HandlerTick r k → NoIssue r k ∧ Pipes.Stays r k ∧
    (GlobalConfinement (M r k) → GlobalConfinement (M r (k + 1)))
  burst : ∀ k j, NmiBurst r k j → GlobalConfinement (M r k) → GlobalConfinement (M r j)
  flood : ∀ k, (∀ n, r.Covered (k + 2 * n + 1) ∧ Delivered r (k + 2 * n)) →
    GlobalConfinement (M r k) → ∀ j ≥ k, GlobalConfinement (M r j) ∧ NoIssue r j ∧ Pipes.Stays r j
  network : ∀ k, r.Covered (k + 1) → NetworkStep r k

end Harness.Spec.Confinement
