import Harness.Spec.Controller.Slot
import Harness.Proofs.SpecSupport.Controller.Walk
import Harness.Proofs.MachineBridge
import Harness.Proofs.BootSessionIntegrity
import Harness.Proofs.MultiTurnReplay

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

namespace Harness.Proofs.SpecBridge.Controller

open X86 X86.Machine X86.Helpers X86.UserProcess
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine
open JobChannel
open JobChannel.Startup
open JobChannel.HTTPS (Authenticated ProviderLog)
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.Pipes (Tape Transfer Frames Changes Preserves record slot sent taken)

section Primitives

theorem program_eq (img : ByteArray) :
    Harness.Spec.Controller.program img = JobChannel.Broker.Linked.Binary.Slot3.program img := rfl

theorem constants_eq (img : ByteArray) (ed : JobChannel.Controller.Edition) :
    Harness.Spec.Controller.constants img ed = JobChannel.Controller.Slot2.constants img ed := by
  cases ed <;> rfl

theorem scatter_eq (m : Ram) (xs : List Address) (bs : Bytes) :
    Harness.Spec.Controller.scatter m xs bs = Window.scatter m xs bs := by
  induction xs generalizing m bs with
  | nil => cases bs <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons c cs => exact ih (m.insert x c) cs

theorem place_eq (a : Window.Home) (m : Ram) (v : Address) (b : Bytes) :
    Harness.Spec.Controller.place a m v b = Virtual.place a m v b :=
  scatter_eq m (Window.cells (Window.base a v.toNat) b.length) b

theorem initialAddr_eq :
    Harness.Spec.Controller.initialAddr = JobChannel.Controller.initialAddr := rfl

theorem seenAddr_eq :
    Harness.Spec.Controller.seenAddr = JobChannel.Controller.seenAddr := rfl

theorem stackPage_eq :
    Harness.Spec.Controller.stackPage = JobChannel.Broker.Linked.Binary.Slot3.stackPage := rfl

theorem blank_eq :
    Harness.Spec.Controller.blank = JobChannel.Controller.Slot2.blank := rfl

theorem pageData_eq :
    Harness.Spec.Controller.pageData = JobChannel.Controller.Slot2.pageData := rfl

theorem slotRegs_eq :
    Harness.Spec.Controller.slotRegs = JobChannel.Broker.Linked.Binary.Slot3.regs := rfl

theorem virtualInitial_eq (a : Window.Home) (live : Window.Present) (m : Ram)
    (regs : Vector Address 16) (ip : Address) :
    Harness.Spec.Controller.virtualInitial a live m regs ip = Virtual.initial a live m regs ip :=
  rfl

theorem prepared_eq (a : Window.Home) (img : ByteArray) (ed : JobChannel.Controller.Edition)
    (seed : Ram) :
    Harness.Spec.Controller.prepared a img ed seed =
      JobChannel.Controller.Slot2.prepared a img ed seed := by
  unfold Harness.Spec.Controller.prepared JobChannel.Controller.Slot2.prepared
  rw [place_eq, place_eq, place_eq, place_eq, program_eq, initialAddr_eq, constants_eq,
      seenAddr_eq, blank_eq, stackPage_eq, pageData_eq]

theorem coreStart_eq (r : KernelRun) (k : Nat) (ed : JobChannel.Controller.Edition) :
    Harness.Spec.Controller.coreStart r k ed = Core.start r k ed := by
  unfold Harness.Spec.Controller.coreStart Core.start JobChannel.Controller.Slot2.start
  rw [virtualInitial_eq, prepared_eq, slotRegs_eq]
  rfl

theorem slotQuery_eq :
    Harness.Spec.Controller.slotQuery = Harness.Proofs.KernelSupport.PagingFixture.query := by
  funext _ _ leaf _
  unfold Harness.Spec.Controller.slotQuery Harness.Proofs.KernelSupport.PagingFixture.query
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · split <;> first | rfl | contradiction | simp_all

theorem slotProcessor_eq :
    Harness.Spec.Controller.slotProcessor = Harness.Proofs.KernelSupport.PagingFixture.processor := by
  unfold Harness.Spec.Controller.slotProcessor Harness.Proofs.KernelSupport.PagingFixture.processor
  have h : ∀ q1 q2 : Cpuid.Query, q1 = q2 →
      ∀ (h1 : (Processor.initialize q1 Harness.Spec.Controller.slotSeed .Core 64).toOption.isSome = true)
        (h2 : (Processor.initialize q2 Harness.Proofs.KernelSupport.PagingFixture.seed .Core 64).toOption.isSome = true),
        (Processor.initialize q1 Harness.Spec.Controller.slotSeed .Core 64).toOption.get h1 =
        (Processor.initialize q2 Harness.Proofs.KernelSupport.PagingFixture.seed .Core 64).toOption.get h2 := by
    rintro q _ rfl h1 h2
    rfl
  exact h _ _ slotQuery_eq _ _

theorem slotPlatform_eq :
    Harness.Spec.Controller.slotPlatform = Harness.Proofs.KernelSupport.PagingFixture.platform := by
  unfold Harness.Spec.Controller.slotPlatform Harness.Proofs.KernelSupport.PagingFixture.platform
  rw [slotProcessor_eq]

theorem slotProfile_eq :
    Harness.Spec.Controller.slotProfile = JobChannel.Broker.Linked.Binary.Slot3.profile :=
  slotPlatform_eq

theorem windowImage_iff (a : Window.Home) (live : Window.Present) (ram : Ram) :
    Harness.Spec.Controller.WindowImage a live ram ↔ Window.Image a live ram :=
  ⟨fun h => ⟨h.pml, h.pdpt, h.pd, h.pt⟩, fun h => ⟨h.pml, h.pdpt, h.pd, h.pt⟩⟩

theorem windowSparse_iff (a : Window.Home) (live : Window.Present) (ram : Ram) :
    Harness.Spec.Controller.WindowSparse a live ram ↔ Window.Sparse a live ram :=
  ⟨fun h => ⟨(windowImage_iff a live ram).mp h.toWindowImage, h.hole⟩,
   fun h => ⟨(windowImage_iff a live ram).mpr h.toImage, h.hole⟩⟩

end Primitives

section BindingsBridges

open scoped JobChannel.Startup.Virtual

variable [b : Bindings]

theorem ringThreeControls_iff (a : AddressSpace) (s : RamState) :
    Harness.Spec.Controller.RingThreeControls a s ↔ RingThree.Controls a s :=
  ⟨fun h => ⟨(MachineBridge.cpuReady_iff s).mp h.cpu, h.running,
      (MachineBridge.decoderFeatures_iff s).mp h.decoder,
      h.user, h.root, h.cr0, h.cr4, h.pks, h.lme, h.maxPA, h.smrr⟩,
   fun h => ⟨(MachineBridge.cpuReady_iff s).mpr h.cpu, h.running,
      (MachineBridge.decoderFeatures_iff s).mpr h.decoder,
      h.user, h.root, h.cr0, h.cr4, h.pks, h.lme, h.maxPA, h.smrr⟩⟩

theorem windowReady_iff (a : Window.Home) (live : Window.Present) (s : RamState) :
    Harness.Spec.Controller.WindowReady a live s ↔ Window.Ready a live s :=
  ⟨fun h => ⟨(windowImage_iff a live s.external).mp h.image, h.cap,
      (ringThreeControls_iff (Window.view a live) s).mp h.ctl, h.wb⟩,
   fun h => ⟨(windowImage_iff a live s.external).mpr h.image, h.cap,
      (ringThreeControls_iff (Window.view a live) s).mpr h.ctl, h.wb⟩⟩

theorem fetchConditions_iff (a : AddressSpace) (s : RamState) :
    Harness.Spec.Controller.FetchConditions a s ↔
      Harness.Proofs.KernelSupport.LifterPaging.FetchConditions a s :=
  ⟨fun h => ⟨h.codeFlag, h.dataFlag, h.lam, h.lass, h.typed⟩,
   fun h => ⟨h.codeFlag, h.dataFlag, h.lam, h.lass, h.typed⟩⟩

theorem slotOk_iff {a : Window.Home} {live : Window.Present} (s : Virtual.Cpu a live) :
    Harness.Spec.Controller.SlotOk s ↔ Virtual.Ok s :=
  ⟨fun h => ⟨(windowReady_iff a live (hardware s)).mp h.window,
      (fetchConditions_iff (Window.view a live) (hardware s)).mp h.fetchOk,
      h.lam, h.lass, h.segments, h.stack, h.rpl,
      (windowSparse_iff a live s.external.ram).mp h.holes⟩,
   fun h => ⟨(windowReady_iff a live (hardware s)).mpr h.window,
      (fetchConditions_iff (Window.view a live) (hardware s)).mpr h.fetchOk,
      h.lam, h.lass, h.segments, h.stack, h.rpl,
      (windowSparse_iff a live s.external.ram).mpr h.holes⟩⟩

theorem slotReadyToStep_iff {a : Window.Home} {live : Window.Present} (s : Virtual.Cpu a live) :
    Harness.Spec.Controller.SlotReadyToStep s ↔ X86Proofs.ReadyToStep s :=
  ⟨fun h => ⟨(MachineBridge.cpuReady_iff s).mp h.cpu, h.ready,
      (MachineBridge.decoderFeatures_iff s).mp h.features, (slotOk_iff s).mp h.model⟩,
   fun h => ⟨(MachineBridge.cpuReady_iff s).mpr h.cpu, h.ready,
      (MachineBridge.decoderFeatures_iff s).mpr h.features, (slotOk_iff s).mpr h.model⟩⟩

theorem slotChange_iff {a : Window.Home} {live : Window.Present}
    (s t : Virtual.Cpu a live) (lo hi : Nat) :
    Harness.Spec.Controller.SlotChange s t lo hi ↔
      JobChannel.Broker.Linked.Binary.Change s t lo hi :=
  ⟨fun h => ⟨fun {_ _ _} u => h.rights u, h.other⟩,
   fun h => ⟨fun u => h.rights (ty := .Memory_Read) u, h.other⟩⟩

end BindingsBridges

section Slot2

open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem steps_slot_iff {a : Window.Home} {live : Window.Present}
    (s t : Virtual.Cpu a live) (n : Nat) :
    @Kernel.Spec.Machine.Steps (Virtual.Slot a live) _ Harness.Spec.Controller.slotProfile
        (@Virtual.walk a live Harness.Spec.Controller.slotProfile)
        (@Virtual.delivery a live Harness.Spec.Controller.slotProfile) s t n ↔
      JobChannel.Gate.Steps s t n := by
  have h : ∀ b : Bindings, b = JobChannel.Broker.Linked.Binary.Slot3.profile →
      (@Kernel.Spec.Machine.Steps (Virtual.Slot a live) _ b
          (@Virtual.walk a live b) (@Virtual.delivery a live b) s t n ↔
        JobChannel.Gate.Steps s t n) := by
    rintro _ rfl
    exact MachineBridge.steps_iff s t n
  exact h _ slotProfile_eq

end Slot2

end Harness.Proofs.SpecBridge.Controller
