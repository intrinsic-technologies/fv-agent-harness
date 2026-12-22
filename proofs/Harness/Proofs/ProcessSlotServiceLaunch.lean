import Harness.Proofs.ProcessSlotServiceGuest
import Harness.Proofs.ProcessToolsClear
import Kernel.Proofs.ProcessLaunchBoot
import Kernel.Proofs.ProcessLaunchService
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
open X86.Machine JobChannel.Startup
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Spec.Elf
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessLaunch (FirstWindows FirstLoaded serviceFirst firstWindows firstLoaded)
open _root_.Harness.Proofs.ProcessSlotTransport (WindowMapped)

variable {r : KernelRun} {k : Nat}

private theorem serviceBoot (r : KernelRun) : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]
  exact r.boot

theorem mappedOfWindow {m : Ram} (win : InitialWindow m 0 ServiceElf.image) :
    WindowMapped pages 0 m := by
  intro v hv
  have bound : v - Window.startVA < 2^26 := by
    have hi := hv.2.1
    unfold Window.extent at hi
    omega
  have addr := (win.resident (v - Window.startVA) bound (present hv.2.2)).1
  rw [show USER_VA_BASE + (v - Window.startVA) = v from Nat.add_sub_of_le hv.1] at addr
  exact addr

theorem serviceAtFirst (elf : r.world.elfService = ServiceElf.image)
    (first : FirstUser r.state k)
    (win : InitialWindow (r.state k).cpu.external 0 (ProcessView.image r.world 0))
    (ld : Loaded (r.state k).cpu.external 0 (ProcessView.image r.world 0)) :
    ServiceAtFirst r k := by
  have boot := serviceBoot r
  obtain ⟨visit,fresh,fetch,_⟩ := serviceFirst (sig := r.signals) boot first
  have root := Kernel.Proofs.Direct.ProcessBoundary.root boot
    (FirstUser.covered (env := r.env) (sig := r.signals) (b := r.initial) first) visit.1
  have eq : ProcessView.image r.world 0 = ServiceElf.image := elf
  rw [eq] at win ld
  rw [elf,headers.2.1] at fresh
  have h : Begin r k :=
    ⟨text win ld,loads win ld,backed win,fresh.rip,fresh.gpr 4 (by decide)⟩
  exact ⟨visit,root,ProcessTools.fresh_clear fresh fetch,mappedOfWindow win,h,
    _,h.guest elf fresh⟩

theorem serviceOfImages (windows : FirstWindows) (loaded : FirstLoaded) : ServiceStartup := by
  intro r k elf first
  have boot := serviceBoot r
  exact serviceAtFirst elf first (windows (sig := r.signals) boot first 0 (by decide))
    (loaded (sig := r.signals) boot first 0 (by decide))

theorem serviceStartup : ServiceStartup :=
  serviceOfImages firstWindows firstLoaded

end JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
