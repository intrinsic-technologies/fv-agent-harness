import Kernel.Proofs.ConsoleRunWrite
import Kernel.Proofs.EntryRestoreRepWitness
import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.RegistrySlots
import Kernel.Proofs.ScheduleRunIret

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Gdt
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Direct Direct.EntryRestore.Rep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {o : StepObs} {k i : Nat} {m n : Ram} {p pc : Addr}
  {x y z : View} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {op : Form}
  {j : Wipe} {cmd : Console.Op} {s : Fin 16} {ip sp fl ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed (hw : valid w) (hp : Descriptors.Area p) : nicFixed w p :=
  slot_fixed hw (.inl (.inr hp))

theorem loader_issue (h : HighCert.Witness D J w e sig k b c o x pc op) :
    Frame Descriptors.Area b.cpu.external c.cpu.external := by
  obtain ⟨_,issued,svc⟩ := h.bus
  have store := issued.frame
  rw [(raised_fields (sig k) b).2.2.2.2.1] at store
  exact (store.mono fun _ => HighCert.Target.descriptors).trans
    (svc.frame.mono fun _ hp => (fixed h.ready.cpu.world hp).1.2)

theorem uart (h : Console.Serviced cmd w e (raiseSignal (sig k) b) c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external := by
  have write := h.frame
  rw [(raised_fields (sig k) b).2.2.2.2.1] at write
  apply write.mono
  intro q hq
  refine ⟨(fixed h.ready.cpu.world hq).1,?_⟩
  unfold Descriptors.Area at hq
  change ¬ (0xea600000 ≤ q.toNat ∧ q.toNat < 0xea601000)
  omega

theorem wipe (h : Wipe.Witness w e sig j i k b c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external := by
  have hw := h.ready.cpu.world
  exact (h.frame.mono fun _ hp hit => (Wipe.separated hit hw).2.2.2.2.1 hp).trans
    (h.svc.frame.mono fun _ hp => (fixed hw hp).1.2)

open Direct.Schedule.UserReturn in
theorem iret (ready : SlotModel.Ready w e a) (state : traceWith e sig b k = a)
    (step : BusStep e (raiseSignal (sig k) a) (leave (input e (raiseSignal (sig k) a)) ip sp fl)) :
    Frame Descriptors.Area a.cpu.external (traceWith e sig b (k+1)).cpu.external := by
  subst a
  have next := (next_trace (b₀ := b) (k := k) (sig := sig) step.retire).1
  have r := ready.raise (sig k)
  rw [next,← (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1]
  exact device_frame_on step.retire step.ram r.dma r.bar fun _ hp => hp.off_nic r.world

end Kernel.Proofs.Registry.Gdt
