import Harness.Proofs.ProcessToolsInitial
import Harness.Proofs.ProcessToolsMkdir

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Spec.Runtime Harness.Spec.Headline
open ToolsShared ToolsArgs ToolsEffects Installer
open Kernel.Spec.Guarantees.ProcessView (Attribution Call Next)
open _root_.JobChannel.Harness (literal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {who : Attribution}
    {s w t a u z : CPU} {c : Region}

theorem Path.late (route : ToolsTrace.LocalPath c s t)
    (high : 0x1000018e1 < (pcAt c.base).toNat := by decide) : Path OffGate s t := by
  induction route with
  | nil => exact .nil _
  | @cons s x y inside step _ ih =>
    have lo := Nat.lt_of_lt_of_le high inside.1
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000018e1 < ToolIO.toolArgsReturnPC.toNat) lo
    · intro eq
      rw [eq] at lo
      exact (by decide : ¬ 0x1000018e1 < ToolIO.dispatchPC.toNat) lo

def compiler : Entry := ⟨0x317f,⟨[literal "bin",literal "tinycc"]⟩,493,0x47000, 0x68320⟩

structure SetupFrame (s : CPU) : Prop where
  ret : memLoad s.external 0x103feff78 64 = pcAt 0x33
  saved : memLoad s.external 0x103feff70 64 = 0x103feffb0

theorem SetupFrame.keep (h : SetupFrame s) (d : Changed s.external t.external SetupArea) :
    SetupFrame t := by
  have off : ∀ j, 0x103feff70 ≤ j → j < 0x103feff80 → ¬ SetupArea j := by
    unfold SetupArea StackBelow
    intros
    omega
  constructor
  · rw [d.load 0x103feff78 64 (by decide) (by
      change ∀ j, 0x103feff78 ≤ j → j < 0x103feff80 → ¬ SetupArea j
      exact fun j lo hi => off j (by omega) hi),h.ret]
  · rw [d.load 0x103feff70 64 (by decide) (by
      change ∀ j, 0x103feff70 ≤ j → j < 0x103feff78 → ¬ SetupArea j
      exact fun j lo hi => off j lo (by omega)),h.saved]

structure StartupTrap (w t a u : CPU) : Prop where
  caller : SetupFrame w
  slash : Scanning w 0 compiler 0x181b 9 1
  name : ParentCall w t
  trap : ParentTrap t a u

theorem StartupTrap.mem (h : StartupTrap w t a u) : Loaded u.external :=
  h.trap.diff.live (h.name.diff.live h.slash.mem)

structure BeforeMkdir (r : KernelRun) (k j : Nat) (s w t a u : CPU) : Prop where
  active : Active r j 1 s
  fresh : NoCalls r j
  quiet : Pipes.taken r k (j-k) .command = []
  path : Path OffGate s u
  setup : StartupTrap w t a u

end JobChannel.HTTPS.Agent.ProcessTools
